import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s16002 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 93462515286058) (lf 57349) (lf 57349)) (lf 134152566751396) (lf 136905372803273) (lf 3162467)) (node (lf 7453250302387237781643) (lf 1441185969646010416) (lf 132507192074449) (lf 16107724912)) (node (lf 12282175639) (lf 62127843434569) (lf 1153058410315284712) (lf 13825835086)) (node (lf 89462576903014139050622984) (lf 1663131) (lf 3440925) (lf 136353669906516))) (node (node (node (lf 2483134469) (lf 140751447654448) (lf 2483134469) (lf 2483134469)) (lf 1107989974220062870) (lf 16040943819) (lf 3449251)) (node (lf 96216999387271) (lf 6912794631) (lf 64329148440629) (lf 13422952520)) (node (lf 172045) (lf 1990867) (lf 17114816747) (lf 136351119769646)) (node (lf 1062944631225090188) (lf 1925349) (lf 3162419) (lf 5570527288))) (node (node (node (lf 10134560903) (lf 1153049061109858372) (lf 10134560903) (lf 10134560903)) (lf 4094124085) (lf 139104127590605) (lf 3506559)) (node (lf 114358941221000) (lf 13893214411) (lf 139104933028053) (lf 1245242)) (node (lf 10773348927598900822020) (lf 974919) (lf 141304358985967) (lf 12214288438)) (node (lf 91276186993368266130636814) (lf 16443547813) (lf 3408193) (lf 1153019370671587342))) (node (node (lf 92918464454789) (lf 8523341871) (lf 140203773485231) (lf 12080144436)) (node (lf 117110136283283) (lf 8707854109071898083468) (lf 16712130803) (lf 109962437656616)) (node (lf 819750800968704134) (lf 16711885013) (lf 141304291885296) (lf 16912449594)) (node (lf 92487031301390908245950482) (lf 66527500754985) (lf 3440975) (lf 801731996492890150)))) (node (node (node (node (lf 1138821) (lf 140749434142768) (lf 1138821) (lf 1138821)) (lf 1499191) (lf 9150666052579048063176) (lf 3178861)) (node (lf 112711552835723) (lf 1613893) (lf 141303419314385) (lf 16913031292)) (node (lf 12282159239) (lf 132505178595529) (lf 1153058410180968664) (lf 16912842876)) (node (lf 92919873962120) (lf 8389369941) (lf 3178789) (lf 138554572243056))) (node (node (node (lf 10000343173) (lf 855781789896507442) (lf 10000343173) (lf 10000343173)) (lf 8120639543) (lf 68727060930637) (lf 3375485)) (node (lf 11745222795) (lf 8486430125394151096454) (lf 66528306044981) (lf 16107307120)) (node (lf 12819062927) (lf 102762974726248130400632900) (lf 114852565098911132447113276) (lf 100067638165556)) (node (lf 1433647) (lf 1892547) (lf 3522869) (lf 1153011673687425032))) (node (node (lf 13355835527) (lf 68723570860085) (lf 1957999) (lf 1179715)) (node (lf 10134659219) (lf 59928551710733) (lf 136905641074869) (lf 13691453516)) (node (lf 1026919682631073957) (lf 1777863) (lf 140204578824383) (lf 113261912113206)) (node (lf 131403384938639) (lf 16040927463) (lf 3522881) (lf 855765297221992468))) (node (node (lf 110511187435657) (lf 69823216672815) (lf 9372026984762366017742) (lf 13087719478)) (node (lf 117110136283269) (lf 100949364644900102929465358) (lf 17114783987) (lf 131952670539816)) (node (lf 1035927981531652230) (lf 16711884953) (lf 3252619) (lf 136352864600136)) (node (lf 133602810945683) (lf 62129453998121) (lf 3375445) (lf 936839987327270950)))) (node (node (node (node (lf 1204359) (lf 17180327984) (lf 1204359) (lf 1204359)) (lf 93696104730989123407757334) (lf 9150666052578913616040) (lf 3482023)) (node (lf 774698310208405636) (lf 117111478853765) (lf 1153054011597586640) (lf 1409168)) (node (lf 118757524684948) (lf 132505178579089) (lf 8523833459) (lf 9150404811357684154414)) (node (lf 32438747488267) (lf 1024093) (lf 3162411) (lf 139654889193596))) (node (node (node (lf 11074117765) (lf 1153051258925187122) (lf 11074117765) (lf 11074117765)) (lf 8120639529) (lf 132507057873069) (lf 3473789)) (node (lf 13892968591) (lf 128106595147913) (lf 64328208916533) (lf 11275534376)) (node (lf 12751945870) (lf 8117540287063797563540) (lf 1153060609606910172) (lf 109963242962996)) (node (lf 61026184060971) (lf 1089999768121016514) (lf 3473719) (lf 140746615619592))) (node (node (lf 1122313) (lf 1024061) (lf 69826438291535) (lf 1597592)) (node (lf 7748434236364146507923) (lf 100344237589254090412032012) (lf 9298276040563618382004) (lf 16644243576)) (node (lf 30239724199943) (lf 1630359) (lf 1153061709118554302) (lf 138550679928886)) (node (lf 7583703081) (lf 16040911047) (lf 3424585) (lf 1098959680723976212))) (node (node (lf 5033517067) (lf 17114325167) (lf 62129856946281) (lf 13423370312)) (node (lf 954862087049461892) (lf 1071971074416656582) (lf 13872496543863466164312) (lf 11678351406)) (node (lf 31339370061863) (lf 1007643) (lf 3514795) (lf 136353133035596)) (node (lf 133053122240658) (lf 136904835915977) (lf 3490133) (lf 7010564480006927826982)))) (node (node (node (node (lf 1597587) (lf 134148203708464) (lf 1597587) (lf 1597587)) (lf 855784546461073558) (lf 7449960491) (lf 3252619)) (node (lf 43433863536647) (lf 8412670170696942895236) (lf 9224480056519836713138) (lf 12080775220)) (node (lf 1269787) (lf 696403) (lf 17114833147) (lf 112161863598126)) (node (lf 128654538801323) (lf 778319) (lf 3359023) (lf 6375800880))) (node (node (node (lf 13221798021) (lf 140753058463800) (lf 13221798021) (lf 13221798021)) (lf 94902964506261946789871642) (lf 132507057823917) (lf 3383707)) (node (lf 114908697043081) (lf 8560262142083443769480) (lf 136905641320629) (lf 12080840756)) (node (lf 352291) (lf 729111) (lf 14093884496544902398014) (lf 131953475846196)) (node (lf 34637770743847) (lf 7852564517) (lf 3440955) (lf 855760899175579660))) (node (node (lf 84122371432583) (lf 4228341807) (lf 140203907735759) (lf 1597612)) (node (lf 5704687637) (lf 8117504253868195217548) (lf 8121147507) (lf 95668786282536)) (node (lf 100616656707719) (lf 5973385289) (lf 141304359002353) (lf 13825065018)) (node (lf 32439150206995) (lf 9076870068535266164902) (lf 3457357) (lf 140748494602276))) (node (node (lf 13624254603) (lf 516145) (lf 13577312604388730732592) (lf 14227767363)) (node (lf 3691175943) (lf 1071970524325265550) (lf 13872496543862660726840) (lf 1116992774689718326)) (node (lf 57727649128485) (lf 1810587) (lf 3391763) (lf 136353267253326)) (node (lf 93091568025198314593337364) (lf 132506789388457) (lf 3391835) (lf 1062940778772758566))))) (node (node (node (node (node (lf 90117) (lf 801734196187250730) (lf 90117) (lf 90117)) (lf 134152566751380) (lf 136905372803241) (lf 3228003)) (node (lf 1155085) (lf 1614019) (lf 141303419363537) (lf 16643981347)) (node (lf 1237139) (lf 62127843418185) (lf 1153058410315284696) (lf 14228488276)) (node (lf 89464347826477860678582308) (lf 2056347) (lf 3473693) (lf 138552693194836))) (node (node (node (lf 4630618117) (lf 140753058463792) (lf 4630618117) (lf 4630618117)) (lf 3825655861) (lf 16040943787) (lf 3473785)) (node (lf 113809185431687) (lf 13893181639) (lf 68727597867093) (lf 13691387980)) (node (lf 499733) (lf 1728659) (lf 2072701) (lf 138550143057966)) (node (lf 129753983303820) (lf 1990885) (lf 3375413) (lf 116011630624824))) (node (node (node (lf 11208302727) (lf 1153052362060709992) (lf 11208302727) (lf 11208302727)) (lf 499771) (lf 139104127590573) (lf 3539327)) (node (lf 3422724115) (lf 15772262603) (lf 139104933028021) (lf 136349643374650)) (node (lf 99517413531813) (lf 974871) (lf 141304358985919) (lf 1116992771199549494)) (node (lf 91277957943850287122137102) (lf 15369543845) (lf 3440961) (lf 1071934784022183950))) (node (node (lf 92919001325701) (lf 34638576148527) (lf 140203773452495) (lf 13087703092)) (node (lf 99516071190661) (lf 61028197556239) (lf 17114800375) (lf 112161460944936)) (node (lf 1035927981531660455) (lf 14564368537) (lf 141304291852528) (lf 17046683706)) (node (lf 92487031319405306755432466) (lf 66528037642341) (lf 3457359) (lf 91263223595046)))) (node (node (node (node (lf 1204357) (lf 4026990640) (lf 1204357) (lf 1204357)) (lf 93694038668630720082395158) (lf 8855486620552901755048) (lf 3375473)) (node (lf 95117487743109) (lf 46734412161093) (lf 1153054011731837160) (lf 17047249022)) (node (lf 84122774184073) (lf 114912858284177) (lf 2056315) (lf 17047060606)) (node (lf 127554691580068) (lf 761941) (lf 3309861) (lf 139654083887216))) (node (node (node (lf 11074084997) (lf 1071954575231516722) (lf 11074084997) (lf 11074084997)) (lf 66524279136297) (lf 13429788193594314408036) (lf 3391869)) (node (lf 13892706443) (lf 57729259970569) (lf 66528305913909) (lf 16644178040)) (node (lf 12819030159) (lf 102762089264516544363790356) (lf 9445872513900345131228) (lf 12080070708)) (node (lf 26941189349415) (lf 1990891) (lf 3359031) (lf 74770817613832))) (node (node (lf 11208417415) (lf 8389107771) (lf 69826572574799) (lf 1597584)) (node (lf 12013707411) (lf 44535388872717) (lf 139104664461525) (lf 13825671246)) (node (lf 1026919682362613892) (lf 2023641) (lf 140204310388927) (lf 116560447045686)) (node (lf 1071952929991475342) (lf 16577798375) (lf 3547567) (lf 1062930883168043028))) (node (node (lf 110512261177481) (lf 12819292335) (lf 9372026984762366017710) (lf 475171)) (node (lf 810731505810817156) (lf 100949364644900102929432590) (lf 17114783975) (lf 136350717116456)) (node (lf 1384489) (lf 1007709) (lf 3293443) (lf 138551887888456)) (node (lf 100067639189650) (lf 66527500509225) (lf 3391829) (lf 1044926379994775590)))) (node (node (node (node (lf 1597575) (lf 104457765879856) (lf 1597575) (lf 1597575)) (lf 105015642841255) (lf 7449976939) (lf 3506545)) (node (lf 918813498284261508) (lf 8412670172896167502018) (lf 7852679219) (lf 136350985748600)) (node (lf 972861642219094152) (lf 132505178546321) (lf 8523833403) (lf 11677417518)) (node (lf 58827831894059) (lf 14832804045) (lf 3195179) (lf 78070896099342))) (node (node (node (lf 13221601413) (lf 1153052358436831282) (lf 13221601413) (lf 13221601413)) (lf 11511308765289750364200) (lf 139104127639757) (lf 3506557)) (node (lf 7600842263877932630150) (lf 128106595131529) (lf 112434528969722038816768052) (lf 1409176)) (node (lf 12751913102) (lf 9003002018649834406036) (lf 1139548161054703836) (lf 112162266251316)) (node (lf 26941189316623) (lf 7315726437) (lf 3178809) (lf 855760899175481356))) (node (node (lf 40134925950983) (lf 8389107765) (lf 69826438094895) (lf 13087604776)) (node (lf 1220629) (lf 100344827939109294114947084) (lf 9298262528114529304756) (lf 16912679036)) (node (lf 56628540203047) (lf 2023575) (lf 1153061708850118846) (lf 139650191573046)) (node (lf 1369155862660497448) (lf 16040911015) (lf 3457353) (lf 1153029266679037972))) (node (node (lf 9597722763) (lf 139650796011694) (lf 62129856946225) (lf 13691805772)) (node (lf 954862087250813060) (lf 936862535504150670) (lf 13872496543863466164280) (lf 12081004596)) (node (lf 57727649128487) (lf 104576584825608356753915930) (lf 3358983) (lf 138552156323916)) (node (lf 1482805) (lf 136904835915945) (lf 3539285) (lf 91263492096038)))) (node (node (node (node (lf 873778601320824964) (lf 17180360752) (lf 873778601320824964) (lf 873778601320824964)) (lf 1107989974220161190) (lf 7181262891) (lf 3375481)) (node (lf 9731956875) (lf 1630279) (lf 2007157) (lf 100065222279222)) (node (lf 483355) (lf 679955) (lf 16980599027) (lf 113261375242286)) (node (lf 128654538793098) (lf 1040479) (lf 3457327) (lf 14160461872))) (node (node (node (lf 7231862348606289805445) (lf 140750239547452) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 94905178124558541550665770) (lf 139104396091597) (lf 3408255)) (node (lf 79724123619464) (lf 8560262142083443753096) (lf 139104664576213) (lf 1116991673835913268)) (node (lf 417827) (lf 680007) (lf 14093884496544365527102) (lf 136351522422836)) (node (lf 61026049810471) (lf 16443580645) (lf 3506491) (lf 78069084061710))) (node (node (lf 92918464454791) (lf 8523341883) (lf 140203907735727) (lf 136352529481848)) (node (lf 10182981059645083369476) (lf 8707800064226900869260) (lf 8523817079) (lf 98967321215016)) (node (lf 127005875314855) (lf 8120901717) (lf 141304358969585) (lf 14227767354)) (node (lf 63225878454323) (lf 1908841) (lf 3490125) (lf 140748494667812))) (node (node (lf 11476787339) (lf 499769) (lf 132507192107241) (lf 14228676692)) (node (lf 10268893331) (lf 1712209) (lf 13872496542763149099064) (lf 1409082)) (node (lf 31338833158153) (lf 2056403) (lf 3293461) (lf 138552290541646)) (node (lf 93091568025198314593222676) (lf 136904835899593) (lf 3490139) (lf 140748628885542))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 140748897353770) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1098977826827436180) (lf 132506789159081) (lf 3309923)) (node (lf 1207006482449645572) (lf 1630403) (lf 141303419347177) (lf 16643981379)) (node (lf 1237127) (lf 132505178595533) (lf 1121531563521933528) (lf 16107536496)) (node (lf 89464347826477860678582280) (lf 1126020867216195738) (lf 3490077) (lf 139652204838996))) (node (node (node (lf 2483200005) (lf 97860561862706) (lf 2483200005) (lf 2483200005)) (lf 66524279136309) (lf 9224444023324234301610) (lf 3187075)) (node (lf 11745239183) (lf 13490512007) (lf 68727597867061) (lf 13825605710)) (node (lf 499725) (lf 1744981) (lf 14020088513050675216444) (lf 139649654702126)) (node (lf 1062944631225090188) (lf 1876163) (lf 3391797) (lf 17181597756))) (node (node (lf 13355786375) (lf 8389107771) (lf 130307497500845) (lf 13087473808)) (node (lf 3422740499) (lf 13758980235) (lf 136905641205973) (lf 138548666662970)) (node (lf 95119098552453) (lf 103367511432038938879508502) (lf 141304358953151) (lf 109963377180726)) (node (lf 131403384971431) (lf 9003074085041038983332) (lf 3473729) (lf 81367618945044))) (node (node (lf 110511187370117) (lf 69823216705591) (lf 140203773452463) (lf 12214255651)) (node (lf 117108257235077) (lf 100949364644900102929465414) (lf 16712130791) (lf 113260972589096)) (node (lf 1035923583082487942) (lf 16711885001) (lf 141304157634800) (lf 116561655005256)) (node (lf 100617462112403) (lf 66528037642313) (lf 3490127) (lf 91263492030502)))) (node (node (node (node (lf 1597573) (lf 104457765847088) (lf 1597573) (lf 1597573)) (lf 93696104730989123407855654) (lf 9150634525732254580904) (lf 3408241)) (node (lf 112709673787525) (lf 117111747322053) (lf 1085498367919587536) (lf 1245328)) (node (lf 84122707067016) (lf 132505178595473) (lf 8523849851) (lf 98967723868206)) (node (lf 127554691563656) (lf 8389369933) (lf 3424553) (lf 138555109113976))) (node (node (node (lf 13221568645) (lf 140749434224690) (lf 13221568645) (lf 13221568645)) (lf 3825639465) (lf 13429734148749317144652) (lf 3416479)) (node (lf 11745222791) (lf 99135754527527676485877828) (lf 68727329300565) (lf 16912613500)) (node (lf 10335993998) (lf 102762974726248130400632852) (lf 1153060609606975724) (lf 1116991671687921716)) (node (lf 34637904994347) (lf 1925315) (lf 3408183) (lf 140746615554056))) (node (node (lf 13356032135) (lf 499765) (lf 69826572574767) (lf 1245219)) (node (lf 12013723795) (lf 59928551661581) (lf 139104664330421) (lf 14228324436)) (node (lf 1368103) (lf 1777815) (lf 1153061709118619886) (lf 131953610063926)) (node (lf 3288719401) (lf 15638257863) (lf 3375433) (lf 1071938082557001748))) (node (node (lf 110512261243017) (lf 140200551833775) (lf 8855513644349823500462) (lf 548922)) (node (lf 954846693886673028) (lf 100949364644899552838074382) (lf 17114783927) (lf 138549740404776)) (node (lf 26940786663461) (lf 761883) (lf 3318163) (lf 139651399532616)) (node (lf 133053122248883) (lf 136905372803303) (lf 3424597) (lf 140748628820006)))) (node (node (node (node (lf 1204363) (lf 107756703416368) (lf 1204363) (lf 1204363)) (lf 105015642742935) (lf 7315742795) (lf 3178869)) (node (lf 918828891447050372) (lf 7822338331541218279556) (lf 16443662515) (lf 95667175768110)) (node (lf 118757524684936) (lf 1080978823360118984) (lf 8255332411) (lf 1116988373153038382)) (node (lf 10994736874783047434250) (lf 16980353237) (lf 3244331) (lf 1071934784022405134))) (node (node (node (lf 11074183301) (lf 104457765879864) (lf 11074183301) (lf 11074183301)) (lf 33539064487979) (lf 139104127639725) (lf 3539325)) (node (lf 79724190736521) (lf 8560226109437932765320) (lf 139104933028083) (lf 11678187566)) (node (lf 104463940632718) (lf 9002984002601856041108) (lf 1153060609204256988) (lf 113261777895476)) (node (lf 61026184060967) (lf 7852597349) (lf 3359035) (lf 1071933684510490636))) (node (node (lf 1188989886728839174) (lf 1564735) (lf 140203907735787) (lf 1409059)) (node (lf 3556941829) (lf 100344827939109294114897932) (lf 9298276040562678857908) (lf 17046896766)) (node (lf 100617059377319) (lf 1108004269683425430) (lf 1148555360443678910) (lf 13422362682)) (node (lf 1466419) (lf 16577781927) (lf 3391821) (lf 1153012775078117412))) (node (node (lf 10403029131) (lf 516157) (lf 13577312605488510795824) (lf 13826023502)) (node (lf 1237015) (lf 1071971074416656526) (lf 13872496543863466033208) (lf 1116991675178090548)) (node (lf 31339370061861) (lf 1810635) (lf 3293449) (lf 139651667968076)) (node (lf 64325255864371) (lf 128108608430249) (lf 3424599) (lf 855775192826708006)))) (node (node (node (node (lf 2483101701) (lf 1044939574134423600) (lf 2483101701) (lf 2483101701)) (lf 1107989974220161174) (lf 16040960235) (lf 3408249)) (node (lf 96216999387275) (lf 5302198343) (lf 66528306159701) (lf 12214992950)) (node (lf 1269907) (lf 1745107) (lf 16980599019) (lf 116559910174766)) (node (lf 95119165653132) (lf 106994141370981130044981282) (lf 3178801) (lf 116012436029488))) (node (node (node (lf 79187223900077411688054791) (lf 140753461166140) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 94905178124558541550665754) (lf 139104396091565) (lf 3441023)) (node (lf 114358941237388) (lf 1663051) (lf 134706483601589) (lf 12215058486)) (node (lf 1351717) (lf 679959) (lf 14093884494345342271550) (lf 138550545711156)) (node (lf 61026049810447) (lf 15638241477) (lf 3522875) (lf 78069352497166))) (node (node (lf 92919001325703) (lf 4228309039) (lf 132507191861423) (lf 13087653934)) (node (lf 99516071190675) (lf 8707854109071898132620) (lf 8121147447) (lf 100066832859176)) (node (lf 100617059360903) (lf 8120901705) (lf 141304224751857) (lf 16107044922)) (node (lf 32439284424723) (lf 66528037642343) (lf 3359055) (lf 765703199339659302))) (node (node (lf 13624270987) (lf 499761) (lf 141303419363565) (lf 16107044899)) (node (lf 1253527) (lf 44535523156041) (lf 136905641238745) (lf 13423181896)) (node (lf 31339370061833) (lf 1728667) (lf 3375389) (lf 139651802185806)) (node (lf 134702322573461) (lf 136904835899561) (lf 3318163) (lf 855775192826740774))))) (node (node (node (node (node (lf 1106053) (lf 97860561813552) (lf 1106053) (lf 1106053)) (lf 134152566636692) (lf 136904835670185) (lf 3342691)) (node (lf 95117487743115) (lf 1663171) (lf 141303419347153) (lf 16644595832)) (node (lf 1499287) (lf 114912858316945) (lf 1153058410315186392) (lf 16644407416)) (node (lf 128104447402121) (lf 6241820749) (lf 3522845) (lf 136355548954736))) (node (node (node (lf 9463472261) (lf 855781789896474674) (lf 9463472261) (lf 9463472261)) (lf 3825655849) (lf 1941613) (lf 3219847)) (node (lf 13892722831) (lf 13893165191) (lf 66528306045013) (lf 14228258900)) (node (lf 10478164998019837231116) (lf 64327403610133) (lf 14020088513050138345532) (lf 819754092120686644)) (node (lf 129753983254668) (lf 1925351) (lf 3506485) (lf 6125057697579801018376))) (node (node (lf 11208351879) (lf 4094124085) (lf 139104127393965) (lf 1179683)) (node (lf 82814444134824463330082835) (lf 13893197963) (lf 136905641205941) (lf 13423018056)) (node (lf 99517413499013) (lf 1777875) (lf 141304358887615) (lf 112162400469046)) (node (lf 131403384971407) (lf 7449944167) (lf 3506497) (lf 81367887380500))) (node (node (lf 92919001391241) (lf 69823216705583) (lf 140203773255855) (lf 12214362166)) (node (lf 117110136316053) (lf 100948774286038799349235726) (lf 16712130743) (lf 116559507521576)) (node (lf 1035927981128999046) (lf 14564270233) (lf 3227907) (lf 131954818023496)) (node (lf 133602945179827) (lf 66528037642281) (lf 3539279) (lf 855775192826642470)))) (node (node (node (node (lf 1138823) (lf 130849266139184) (lf 1138823) (lf 1138823)) (lf 93696104730989123407855638) (lf 9150666052579047833768) (lf 3457393)) (node (lf 112711552868493) (lf 112713432342661) (lf 1153054011731804368) (lf 11275468840)) (node (lf 972861642219094152) (lf 114912724066449) (lf 8389615675) (lf 100067235512366)) (node (lf 1400875) (lf 761933) (lf 3457321) (lf 139654620758136))) (node (node (node (lf 10000375941) (lf 1153029268692303922) (lf 10000375941) (lf 10000375941)) (lf 8120639541) (lf 139104396091627) (lf 3441021)) (node (lf 13892706439) (lf 99135754527527676485877768) (lf 68727329169461) (lf 17046831230)) (node (lf 12751945878) (lf 9003002018649834406084) (lf 1153060609606975708) (lf 1135006070465839156)) (node (lf 26941189349391) (lf 1990851) (lf 3424567) (lf 1153019370268934152))) (node (node (lf 7305658333200028598407) (lf 8389107765) (lf 62129856700463) (lf 1245251)) (node (lf 12013756563) (lf 100344827939109294114947140) (lf 9298276040563618513076) (lf 16107372656)) (node (lf 30239724216359) (lf 2023623) (lf 1153061709118619838) (lf 136351656640566)) (node (lf 7583703087) (lf 15638257831) (lf 3408201) (lf 140747420860436))) (node (node (lf 7379454317793297612932) (lf 17114325175) (lf 1974385) (lf 1597498)) (node (lf 954862087250813074) (lf 131405532684431) (lf 2039929) (lf 139649252048936)) (node (lf 31338833174565) (lf 1007691) (lf 3350935) (lf 116561923440716)) (node (lf 133052988022930) (lf 132506789404841) (lf 3473749) (lf 801731997163995174)))) (node (node (node (node (lf 1597579) (lf 130849266171952) (lf 1597579) (lf 1597579)) (lf 135802505322663) (lf 7315742763) (lf 3309941)) (node (lf 1171471) (lf 8412634141899923931268) (lf 16577880243) (lf 11678122030)) (node (lf 118757524668552) (lf 1080978823360086160) (lf 8255266875) (lf 109962840309806)) (node (lf 95669055742090) (lf 16980353229) (lf 3326251) (lf 5570494512))) (node (node (node (lf 13221666949) (lf 17180360760) (lf 13221666949) (lf 13221666949)) (lf 67623924949035) (lf 139104396091621) (lf 3359103)) (node (lf 114908697059465) (lf 8560262138234951729288) (lf 136905641320661) (lf 98966247522356)) (node (lf 303139) (lf 974937) (lf 2089087) (lf 116560312827956)) (node (lf 61026184060943) (lf 7852630117) (lf 3391803) (lf 140746883989516))) (node (node (lf 1188989886728839172) (lf 4228341815) (lf 140203907735783) (lf 1409091)) (node (lf 5704425477) (lf 8707854109071898132676) (lf 2023543) (lf 11544100904)) (node (lf 96218610196615) (lf 1777753) (lf 141304359002361) (lf 13690830906)) (node (lf 32439284441139) (lf 15503777959) (lf 3440973) (lf 90163980402724))) (node (node (lf 11476770955) (lf 516153) (lf 13577312605488242360368) (lf 14227767331)) (node (lf 3691175955) (lf 1071971074416623758) (lf 113643491687329514818043960) (lf 12215222326)) (node (lf 26940786647049) (lf 2056413) (lf 3244301) (lf 116562057658446)) (node (lf 93089501971846011145191444) (lf 136905372803301) (lf 3359067) (lf 936839987327336486)))) (node (node (node (node (lf 4630585349) (lf 1071971067906097200) (lf 4630585349) (lf 4630585349)) (lf 1107986125593821334) (lf 16846282987) (lf 3424633)) (node (lf 9731956871) (lf 5302181895) (lf 68727329415253) (lf 1179706)) (node (lf 1269899) (lf 1728707) (lf 17114816755) (lf 131953073193006)) (node (lf 129753983303844) (lf 1892581) (lf 3211569) (lf 140749434413106))) (node (node (node (lf 9597689991) (lf 140753863868476) (lf 9597689991) (lf 9597689991)) (lf 94905178124558541550600218) (lf 132507057627309) (lf 3473791)) (node (lf 114358941237384) (lf 5302231115) (lf 139104933028069) (lf 1116992773347541046)) (node (lf 10773132748219717271556) (lf 778263) (lf 115457101795695841518534718) (lf 139650057355316)) (node (lf 61026049777679) (lf 16443547845) (lf 3375425) (lf 801718803024461838))) (node (node (lf 84122371432581) (lf 8523341879) (lf 140203773485263) (lf 12080021539)) (node (lf 117108257235091) (lf 8707854107422429315212) (lf 8523800631) (lf 11274764328)) (node (lf 127005875364007) (lf 14564368585) (lf 141304291885304) (lf 16643981370)) (node (lf 63225878470707) (lf 66527500755017) (lf 3408207) (lf 7010528451209908797478))) (node (node (lf 11476885643) (lf 466993) (lf 132507192107217) (lf 16107044931)) (node (lf 10268893319) (lf 62127843434573) (lf 9445854497302812360920) (lf 13691617356)) (node (lf 57727649128457) (lf 2056395) (lf 3391773) (lf 131955623329876)) (node (lf 99517749035156) (lf 128108474212521) (lf 3514795) (lf 140748628918310))))))
set_option maxRecDepth 524288 in
private def p16002 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18de2e686fb0dae1c2c12d85130736090c08d870503a203f414085bf0c7216d431b823d10e614e429d81d50dee135c22688b10de1196e36b879d0462089c11686f90dea040432d8111022a1a4c42cc0dd119a047c477479d8df6090c2e686d70e16144c12d839b0e0e1c1426d81d10a721bfe43282808a37147428d83b08b9b173437f83690d65174631085d08e031574483842a8dff173437f86b30cb2248237fc6b30b9a1bec2ae86910e161964289825b1246196448b87010e1603f436b86f1039a114c37f84e7109a141c281888d00b20fb40fe88dc8dff1bc4385839b04e61bdc09984df029e025c476853e8b9b1e7442c86d70f3a24a435985590a320d2c2a6845908920d5c1b186fd0e0e1c0c38083eb07320a7449686ff05fa0afc14582e50b9a0ab2494c7f710b30d9c35945878b96161a3fbc9290df91e76359879d01fa234434847eb81fa01a4087479d8dfa24ac2ac85190dae1a44383865901fa142448a823107d61c0449686ff10b20bf437881cd0f3a13ac3fb87ea925b156428c88848fef1bdc32c86d7062221643788163029e1f8a3f5c6f70cb21b5c48d87f70de11e762ac87010a32142437b86d70a9a227422b86f102c6053c3f5879d05fa221437f47eb89021faa495c6fd0dae24a637d87070e160fac1ae8231124f136c289825b124b13e430d8639073618dc29c492392360c4442c47e989ce130c281479d8f3a1fa41d5835490e7144c1cd826509be14e22dbc8730b6d24862ae836909c612d4281491f89ce141a48ec51304ca22e242cc0fd014a04b408e811f119a043c42c80ba923703f40528919817e04b402c805f023a0aea48bc0fd014e04b408e811f119a2132115c22b09ba13e2199c3630665142613785088fef058c0a787f6922b1164053854d069e0bda2e6c5dd0b99244e18c832a9223029c096490f853a0aba2cdc6110b36070a486c5571217138c281456b85160ab2266c0050bfa15aa199c4cd066524260348313017d241e23d8376920b0c64069832c92070d4408749018bfe17c22eec6390bb923fe1cd84db089a11dc29e88870c1523f627f88ab10d523ee2d585be91f30ce419b821091ef0c641ad80d909560e2c196432f863a0cba307c6110c1d23d627283ed09fd23ce2ab84e30a9d1f9e0e6814f0fcd0cce18e8395066523be07e812d022a044404d88ee91e3157444248ef81ba2332476c1c30c7e23ae308859a91d30c7419948e789ea086e10d862a91cb233c27a48e381d2038400d48e185820e1246fc45b0ac923760b2821e843718b430e421984320d4c10d45858b0a17fc31948db8a1e129446cc2490a49235e08088d586c60442469c379111d23460348852919f214430e48cd80be016400d48cb895613d2464c4db10ed231e10788c5847a230e2d688c18c5a16da2d5c6390b5522fe27484eb076117262e585c8917b18fc2f1c6110bc522ee21d831105b9211626e82251089078e1c8831909461494091832c818b083410880c503c522e60eb81168667039c19948b786ba0f9427c42f7861a0bda45ac4e70a0522ce1fb83b1085e147429548b184d608722d7c6210b5d21964328636915f116417848ad8a42147c1d848ab8642147c24c48a9837a205a453c31d07260cca452c31d06650cbe146832e9147020c05d48a1863a0cba44fc0cb03d52276138845b0aa521ae1fb886a88cb118423283b09137073c40d48958972131c1d844b58ab6138c25a84bf0a32225244cc50f048a149244bc1d7105122562a6889388aa115c1d8489186d20442447c107025d22361b488689117047c04d812c91130d942008506910f18e431b4885872e10ec298488384a22182440c39b09be097c29c487f89be097c43b487d8c5a18aa317c62f10f20cb243dc5eb0c5a173a43cc6210bd921de1cd850d10c214e443ac62b10e718b431d487186d221be07e811090db0f242a6486b89c60fb41d8852108aa1532434c1010221219e25a84bf076115fe316857e90cb18e42df4863820213b410e48618a1a149242fc4c910bb0d8428143d7823e04ba1eac3d707aa0d52284c4ed0a9d0eae1eb8508819f0eac06781ee90b7010c0b24859805e0252313c3cf008e05a2304c3c908d507f606581fd0c05181e273847186ca101c28243c788e20f1a2d0c2a5003514d61af83548a5b0eec2054509809a059a280c49503d910ae280834b0a11104e31285a0878f104c1e3842b073a1824312860086ef14b41bb85348b6701341aa4597808e05922b7c07b084510b60b08163001e0e9c0cd43d18c1210b2177c597073a15bc3034049850a012417783d10551164e08482208af7189c2c943c38b4218942d94039850600e41e182988adb15b42bd45918c4a1642170c36302290b6e170837505b5180e24a81ee8ad315a4301839c8ba710b42c886250c11104630f86210b85103e30885d2873f10441cf840e90af212c09a82bb823e006a15ac2bb06920ad2210c5450ac5107e210841f070921561b3811290a70d9c08a48518c5a17aa040c11f0101213e2f686210b01179615f82d08ae315c42f244238846066a426c3690229045e08d82470479043608b834d0219212e081811d026921261dd8408886710cc22083b08887090c37d4435886a110c1d848478446095c422c1d7041d1aee0eb824103f101e635f82230d7501d603a80790709) (q (ReplayFast.packedGroup 6 0x10640d881d305ae04e2039c4530a7501be01380b500e50106020810b00dd0ef61cb851a85670acc1de802d05310ece1d983c687fb144c49f41a786c6017c072810e833306640cd8077034d081e1fe850482ff0f9c1f286e082f3053c13487f482e705e40b9817f0f4d01be014806e83e3081c06581f092cf001c00880ec92cb1a1c1f286708b531a0433883010ce907ee25588f701b217cc2d481fa92c71cec3af81d70e9d005600a80f0805f00bc078463980c20302039c073012510be298842f0a5d03ae45088a5006e03aa30cc313080a0ae2163c351020a0bcc163801a806700bc01983308a7f114c14e82bf0c7214fa04dc12f013510be28c842f0c31026e04d82bb825e04cc0988105057522fe45f8552813b0274050801a92c3018402d801a92bf143c292495d80e602ca4adc06b017d173e14e85eb055a173c2da81210bc9028e15380a305e504be08e8103025d091e18980c081a3047406841f991ee036412381d703f116de48e85b710e5256615f82e892af10f429847d181b21f42315c1050c550496181812492ab029409944f786b613dc19649538a1e10a4293495186e618ca2cfc32d03f3167c0fc494f857e0dca2bdc4a50af5253621e81a691ff0f9447f494b887a067a1e6c35b0d990f2e1e683cb06a925261ac86c691cf075c34e48c38516244a2d3c4db09ba1d4a194c28b0651167e48085a68af7239c46d420f83ae099426f891d1186083a16bc57b0b3d03ce036810110a503be1cb843b05ad002e079800b01dd251e25184f48fef138c2a787f70aa525161e78168859f0d641674943889a14f24a0c50d04a50f261e483bb076124fe13388f491b3136c27a43ff87ea0ffc1d844638a1e2362203c4070a0d05de0bb881088bf118c22f83b0919f03642f540ab823e02ac09645ef812e04b2278c2a906a90ca61c385e50bde0ca2178c8cf09e10abe2e88345055e03d41784293877e0a4a49ec23d0b7a18d22edc519072a0d8c45284cb0bb61532178c05102290a8e15182f0886f222c195442f886e10ba49dc2bf0acd24e621d8311092124de14e8610926b0da420185069267019c0c6481d880610aa056c55d103902a605480ad003517d61f5822a87a30e741e845ed89c617d2205c5ed081524c6033810c925f155c28c892d89c61532495c0670229240e1a489028c4b137c312492986a6045215bc289056d248e07e811492430a2424d88a0923f09bc097491785120b42472c8e50659241e276826f0aa9146e28d8384920b126c48248f5889a14ea479c34309e923b61358154886710cc16182d690f721ec194488389b614e2435c29d05cd1aee01682948d2701ac1b28407061518e645e82e4859f0a2c48982cf0bdf17642f7462d8b562112175c2eb117a14ea309c271115517ae1c3828b0bd6244a2b8c5710c2518ae081801a8c4b143429c457387020be2294c49b084e14a226ac8cf0651134626a83a309a1034608180d0899b13342b94621872222620aac1550441164e0ac85928c3f14642a6461989961532308c2bf05c918161ed818c86df0dbc2934601914200dc14b45ff85820bca2fec44d04d214f210cc155043117ee27385048bf300a401683308bef0424022c04506a9175e29185d68beb156c315432b86c60caa2e5c3690d2507862ad886a832b088c35d41418722220a09dc13b03c104e609c8194826f04dc0a042e787320b9a196c31906590ca618c83288a730e6c29c453b873614ea29fc39b0a7d0bb61cc82ec85d70e6417542e587320b92174c39905d104fe09b813e8b7b172c2de45a98b9616a21b9c5ff06e5001630c80048bb318442ec458f8c22163a1a2c62106891636310858c8bab188430f435f8c5a0d7a063c62d018d16d631685d48b4b18b42d245678c72159a01ec6390079166631c85b48af318e42cc45758bfa15d21cec6250c020e722b9c60507390dce2fd83728acf17dc1b9435f8bf20dca1a2c5f50689031e2bc80c6807b15cc01e40058ace0012197c35f07260cba46ec0fd025d14f61cd853c91670da448f47eb86ce1faa149c28305250a66141829889330c8424c40d186460342198c31d06610cd618e8334852b0a0c14a429785060a5a154c285055122c6080884c91571464479486d89d222aa42cc0fb021d2076281842b11ea138445947f78a42147c22b886b112a10aa185c2a306160ae23cec3650aba18be20084fe8be309bc46945ed89d621b2265c4cb0976224a217c42f117d176e1a981108baf14dc28685610a4a100424d85048657044408a80df1199094e257825285ab01a407e8852824b0d6418c839108520a2c2ed832b0be217b42ff86210c66175c293812505a9176e1c881230242149c16a86330bfe176a129c3190722094c31746f98202044a317c52501b218ba349c4e30c57140c28384b910d517ae43d82ac89ef233c27b409b8136027c00d41e389b614341ad84a309ea187431685eb0c56078a32dc0e711ad17362e686b28c6f104414045cd8b9a18dc32d85570dae1bec121870503a2206a32dc6d70cb608c4383465b8df6090c2e686370dae1a4438280fd03a2196c14085c30c42187c46887070dae1c141f3839f0dfa0d7411586f704de207232dc25504b204cc05286f08c6f1acc36b863706d20d9c3fb46378dae196c31b8227045a1bdc37981010cb2213444688590d21) (ReplayFast.packedGroup 6 0xdb607e812c8493143c252824f045e075c26e824906da260c2bd8629067218b2124c4dd047a231c49085b881ff12bc124404581fe0112119c4db119504ee11983c3027527a6273821c80532234458802901e121d643a85fc84cb144c13289e783ae21ec43949e58936109c10180d3024e020c0d149e38a1e092c08d823c91eb143447a48658c7618f432188c10b5e172411c886504150dde21e855d06ed24f628488ff8706247a176c35f0bc60cec176486583560a02292c1cf11fd124e026816488c7143c49e85248493143c0eb824908c510ce432887284cf099c21943f187e2155206dc43f05b5030e06180da8277124c09d49e1820e273c1c181349233029c186891893bf03f408a897713bb02dc4edc11d0259276607f809f0259239e34f88e70d3103360f5889f019a043a3e8c4af0fa1275e1c783910ee501ee03d819a8b7b16f42f34043831a062c021816893ab053c36d498986c603944c4491981fa24624d9c5190ab21422474c36311d1138627284e10762219c4d949d386d2140a4e8c3d509e114ae1ca85190a55250e1308942939f13b42aa49cd86a204b245ec53d117a0bb24e5c0fd026523be477811d12ed2726271855b126925ae19b887687e30fec1f888ac919f157444440a180d60282461c2ff12d50ae618982b88fef0d6446142af86ba0aba2edc5590bb5162e033858a8a7f0bf429f42c782060b1a269c55b0fed133e1ac88ce871b0e3426742c38586109224ac4c1065d0efe24a84d285330acc0168299077e1412242c5050912121416d49c7880210aa4e2c28705060b7a4e1c50d0a4d242e2ad890a8baf22241b285d693830d8445349bf912a081a4d9c3f7085512a625484cc8df3017437c42c1860e0b0417a427d888e14ca0abc15704f922be18688ae91770e5c45d409d813a02ea178c2f10659072e22481ca93530e7c41c44bb90da224a219c51312490ffe1f3822a85cb0c0417243f5810604fa04ac519135101d603a8094856b01ac4d9428d872e0c3c035832f051a12ec15a83f508660ffa2a8c5510a9d09e613c8189019600d407849bd84521af24ddc4d5017526d631b88b692530d2c494492589b62492297c56304ed04fe05d80c1012e0bec173401d83a20f9c4da400180020074297813e93670c3c4d949b9824e020c12342b9869e0d2c20282b88bff0c1c2ff4917857e245a4a3c35b128d17d61ae85f4936f0c4406048df80c6038c086405980b2135405e48998946226225ec31105b509b6276826d11bd126625e84988b130dcc2dd41378b1204da49bc2fd126d26d631b845c9367023c06048f3867223ca4d8c313092126be0e6880c92430ce449049ad8e1a25fc36d49ab846208a436e49a98ab2245242ac10100da21522b5c3030ad524862ea88f28b430a142d044fb8baa174427d89210559269e0a281a089eb137411484f4934b0afc27949a38e0a073c37849a193421c7c0e886d8934307340e786e891bf153c46f8554933f0f94181847692af14642ac8956857301ac15c499d857e17742b3899b867618421d0c3a10872066c0d043c180620f02231c93d08c5121e0d08487018126661d283a90811265e0c48627031911ae1d48285075a0a1c23548e586b62392123c069048d07c60f88200932b032c0f74979854e0d5229ac16102c6012c1ea42a5854a14d2424c18d03120f3c424463192f218c24c9c34b069a08724c5c34d0696262c10f455389da154a4c8c35b06ba1d921e0c3c10295263e18682f4931b0a9c17c431587d60e1c14583149317056400d42d18b6a0b42218c599047d0c2621883b085470c2415149898bf2043a4c3c21b08b926160e78259089e0a0423b860f0b89260e12784a50a492606227896b0ae211d24b5c44f12b10fbe1f783f9115921660a1818890830a1418f835489ab021c045801a875f0d8c06f8858862b0d6c26a427f854e0c5213ec0ff009d028605082a512d509ee14583eb108109e608083af022909de13b827b04fe206a13bc81104fa20da13ac27504f609dc13f881284eb09d4406827d106909d613c82751015232e1ad88ca90f718ec460823c89e70c641c3835e80af0d741c6828b094621ec156405581ce24c2000c0550002015a22ec4f3066e13ea151c45d0545135626a84fa92570404495497f84da13b4080815492fb041c135813292b70c4c4ad4953870204b2461c387118517f61c689528bd70d642f545cb8ab6172a18dc4df0bf9031e18d80c691031434440491f820e247a4bdc51304b6220a4bcc60f08f1154627584e9115a224c2a84535863a14d24bbc0fd022a222c4664965863e0a141b484e306a9133e122895286ef130c1bb43af8696087a198c283075e0e941b183311142039c267446b88d60be2077c9650d01024600680170122025418880ee833306640cf497189da25c2182c30501df0a0c14380ee92eb0c344ba443b85060a1c1cb843b05bd25d61438285115d25ce1b4831f050a139c4b8c10106a925be083822092db050c0c6492d89860da448643718286080211dc55b125908e611d8371047125ae0ab804e8b17194c4664575880615820b3c18702cd14be2ba858a878f14bc1e3853282cf0f3c021816692d3105c09c493f87a6058a3d3c04702c1146e02181608833063c0d043c7887a158a16bc3d30b2d08361b48506841708341a1820a8217))) (q (ReplayFast.packedGroup 6 0x8b42a0c1cd050114c642787f68a3f0e5c16e40938a620e5c04943cd879a1b4225ec51f0a42224c45f424f84c6053c462407b930e188203cc51900f21cf41c184bd00f6150c46e407b80f2094447f807b0e1a1cac394827104ae20ea03dc4bd11fe01e4128838311ba03f41278541035214841c18543107a04b403d88050362206a25ec0790d71093e12c825d0e4d06ee1ea804a83371b740eb86de80f312f42b7819b0a3e0e0c48f81ed049e1484285858900f223742a482710e421d7c3a78963044622e441581bb13e901e603c88250d86075c35f4589849e08bc13a8543106d066e25e819b0706247c127837b0e821b0434f822311ba0da44fe82710a6a1b7c389857b829e1fca0cdc4bd049e147c1c1891f03da066c44b88dd0d79066e28f8383123e07b41278543105a09c42a485430706247c127852106f6075c47386bd0e1e27f41b480fd0a6a222c0cd857a8b0b233408745738722046c2c286208adf095413a45418a92150441d44fb833a1c221e5c3cb055113ce0cf8708897b12f428c8760897b147c1c1891f03da146412684bd03ae1d4225ec383123e14643a885210a32142c1118257117220a42dc854904e216bc415820b0e4606ee0df81bb0f7e01ec401446b8b3216fa214c6ff0c490f26214863107190916111824503ae2092190c50f0236162411f400f801e108a18fc321063e0f22234c157003507be190832303dd02e605c81a088cf0e4c16e444b84a221da20fc697039e1aa210dc3910435055e02e8156881f11ac009440d92ea004a182c30500250eb61ae84fa84f309e400542f186b60bc200ec23100390ea61cc899c870f0bfc4c042cf870e0b3a1d2c06b0c31012e0b4804b0b650db607e81a701350b5e0e482d6819f033c20f434f86ce019408741c7838e15ba198c26111e907d623381f485cf119c07e8271016207d409a834f0ae50b8624d84a313ee1a9a009c0130cdd0ab622982610a790a0e128887e84f7112c29e422b8712093c508421b84a2270a077c3db1249024604888988027004c32582d50ca1024610d89468027004c1158091133219d412180ef0b521a0413d864b0ca213cc07e86690452261432e827112a909ee1d683a90d0219d434584690ac6112c421422b81221a1a06dc50f07320afc4a84057814a0db2009c6710506004c339864b0cb2005e188808f01b5004e04886750c961a1c1ae83a9074a004c206865304620fac02b89370892005c493868a802f1a1c32983eb05fa0d7414e801713d619ec33485f50c46103c48780510ca20d8c49140578d0e0fac17e835d053a17842f185d50ba218fc11582ad12f619a4145868b0be226cc32883310cf5005e1f5828304f6015c2ac868880271a1c17e82bf053a0eb400b83a90026090c08d865100ce03f417085e50bbe18ec49b82e712f6112404b868b13d604cc138819b0cba05a425e45e58afe16d42f242e18ca203f403382bf053a020c090813f0bbe21443fb82e10cf517961c782fd024e1794069828b021e0d8c33d44bd85fa0afc14e8937097a0b9a279c3ad0752277423689ea897b06fc0db81bd0fb910ee13789e0841f281433440918cea283c506865112ca1a2c28989730cd21a041b480fd1082135c1cc811b012219cc15f838f0876198c48e82230b76083c19e83728877235433d84f30c7614e2048c11b0486144c14185b70cc62354448867b01a60e2c0488689110218ec2bf887d024e149c0418427097a192a048c377012210ea508c4af10fd283e12d868b12ca1942506c65112ca25cc345866910e6190c2e482431416194c4fe864a9417089c0e882809413096c503496581fa2592503c513089614ea44ec4e30ab622724fbc36313ed2816273810710811f7e1bd835486131c9412c8762837310e418441ad8fbe06e40d687e291ab039c46a487181ce21c2294c42b0a52122a501c32b0e3928061f5892493ff05d43f64945831225140c649fd81fa21324f3c24113cd27ee31f85e3126d14fe26d85130a7d1496130852493ef039c19a49cb84e2267e05289ca8ae30a7417e81cf089e267c2b8861092a325442fe426989be09a429f48ed820e139c476455384de154a35dc0370d7604324e8c5b313a121e60a782270fc520362dc88790fed10c60c7843087db13941f685068feb16ac4234225872a0d8426080ac83f312ac11281f88fbf20340d587f4846b053c13187df046a1ff214ac14f13ed00de01b82948fe304bc0f587f0918b2314105416382c624fc275861e93f3058c3d381610752001c15d49f784c61fc24fac5b90b5e082a44bc257112d10be1ca8519085d27ce25b8892909b019c42649f18152215a4f7c8df003527b630e845c880f0d9427384069307260c3fb4419884e10624f5c91f0706241a4eec0a512f914b62738369116614b428143f5853a0afc1fa85e485d7114c17548fd89c623f20c0c14f0301260e2f485dd126d00ce052809b006617e405d492189922702238c4e308e1232e47188a491930da447745858b0a049a42ec06302250b6607e888b13ba2332147c38106f20c3c147808d05b118b626d853c8af720f440281bb0ffd07d613880b10aaa0dfc1c182f906a204d209dc1f5027515d625588e4894b0e2425188c8877f21742ba85048777139c1b488b30a060eec1df406d80da214a231c0fb01ba22421e1c25708c5) (q (ReplayFast.packedGroup 6 0x25c2024c4e301fa09bc110896506d2056c02489070a4226fc456404986d22594031826f10c6079c27180fd0442012426381fd08be21543cd89d080930da430380490f3625c2020c26f10c6079c27180fd044225941b482e702ba057c14f89070082131c456429f89c611840e48465112a04d4282837d07f62742020c4e30aaa1f7c1bd850500820f2a06dc24304a21d8204cc1d10d1d02361b4868111dd0216011808d0132036c042428f86fa04b20b0c1d7032a167c2d18339066e1fd206dc07901b612fc4fe836909c6141c16a840a81b7138c4e940858046021404c8369014627f433989a102c2036a129c625043d023604280230aae023404c86730aae036c051836913fa058607e89230222146c44f87e51016201c05b822d0335036e051838b0e461c3c38983b90e1a075c08d83c2816f2754394409980460da44b288ee811b021401189fd134102164e5802280a7090c12686b68083138c1b283f10a09008e011868c807b24dc363402388121b3c01186d30aae184c35a81cf0d82090c40d40238d7a1b0412b80410d6a073c359803d0d92008c04781210f661edc2a387b5089e1b2c05382c0807b143c12b824302360e2c18c838d01b618d436581250b921b1c50586930d61008e35e86c104ae010435a86b3039e143c121811b0c9e19341c586c9011e023405b86b1044e053c1278a0b03ba16fc2e085ab0b3215fc428887d11f208fc09389130a4e06441448023084e021416d8577060e0c3c00286cb0d8e03e414f809900a600f205bc08f0d6a0c9415a89490d8e094c35c8143016e1b2c05384bc816f113c180816112ce251403080ed0206047409680b71042151c40f41618f9e151c3e6408d8d6a1af436082570ca2026c003808d0d6205843f3408d800e0514030894480831af436082570486046c32884e307160c6413881f50d96036c36480410242026c04687b88083029412b8651026604c404d828f011a02ec03080410d6207443e4441d814e17fa204c6c104de22ac369850f0ca2138c08384090d92247c44589dd13d604cc04d8423014e0234147894907ca1acc129846d0d7210740a381a0881309bc455810707160c6436986cf0d82094408d80db0d96029c09943e587a608821e7c24304a21b121dcc70d095e1c8a051c24d014502be05580af00350dbe21c83f909210bfe19e821081ef03dc3bf4213857e0bfc1c7844d0736046c1fe85130aa103de3c082130d4d035616f820b0472145428b80f701f223cc06a8153032212a2109c21306de1c74366874b039e097411484dd0eb6090c14085c30baa22dc16a876486d7053c47c83fe85bf090c08d825d03ae211c45c81f7032a082c11c80f701f20dac28a85170772054c0c8812700421332109c6a706de1b34080871d0eb6090c109876f05aa1d9433a85710a4a1ddc3c280a704de04ca109c75b04b2073c33d82130dce08c414085bf110e0ff43c282df00721c0a109c75b04b219ec49580f306ae1d941f2804f0e6e08bc133878504de20d2027c92b069224c403381011116237c06e809b1316006c109809f009d0dbe36686a713ba1d2c26e822901fa272c4cf878504aa1d6c4bd82430c7a190c2ea85c9116e282c3b2806d0dcd0ba623a860b0c1a177443e836f05d1010e20181430085092e08d824b13c608fc0ea818f023618844f2852683e321640a1896d079e07c41d184088ceb0c0c3b245518c7618fc1af85e313350bb61cd82bf08a601cc31d82ed0c7d12f618380bc88d712f42a8424184ae09040eb828108d608f2339c26f01fa0b7c099852d814e004a158c26b01fa0da427388ed0c5e22cc110821d03fa0f3c089852d05621e941aa44d392e6232201cc4470a32241c13780fd072e023c44589cb138a247c211809b070200e216fc26f0136247c02f838311621594284403985be0a3c01c4305860a134a159c12f015204ca00bc43f0622005c04782b30345123621f80fd0622005c047848c8b270eec2d9448d91a200e4159c0c1017a0acc0e3848c807300e40d0451d8622005c047893905660302269c55d07da1474478444580f208ea1d5c3111235018e13784ed0b2603f409a885706fa018c071890312e10c2e07e83d713dd0bde031818885eb023c22281a085e7156c269854e858f01a4185421780ce248a10ac215042e27420cec19d0dad028e12882430e5d009e053816d061a028c05f8027017905f60b68961017d05de49f83ab05ed00ae01581a082eb11640b8c0a7061a0bd417b83811399028e053801b058e254c051416782ce1b5a0b7c013014e05b614382f282cf05c40ba816702de20440b687fa82df05bc4ff41718fb61f640be81710f52059c3ea417582ee1ec40ba87ac82ef05ec0bb42f3850a0bcc009453f8e3a1e043c2875b0ede1ddc29f876489c30e644d242f3861a0bca1f6c36907da219c27089d2857702a415d467181a6049a318c0a7131d01fe03f812c8c13107423d8608802b002400a462f86d222d2312c3cf10b604044588853073d18662768107044217964f582d7026500961dc8025099909f61cb827c829700d44ca83a30295153e27180790a9d0f461db83d08b7321cc1258874866b16dc36d4297852e0cd2185c3670615125e0f68501092e274a2d9c9d1043d16a612682430e59066e0cd86da8883110416f458986ca138c2ad862e8adf) (ReplayFast.packedGroup 6 0x278c0a081d50936087c28281870c49052e14780448293096c08d850d04a2230443e823f0832086a092c90503fd044e1aa83d5092500c601880150226049435686a904a21584317849b0d5e0504314888706620ac434b41258226005401886ad04a20e2c357869f0d3a03f4286811b04b621cc448863b01a615fc460887d024e08fc10d8083031e109c0d18690822700c434640ff8866282a07dc3691246017c04d89df123609ca049c0fd06d2139c269888d00520b5419180cb0b6500c60498015064a158407f803101b61a243b0812511921d442db873c806303fc00a85610126094419280fb0236096c01c812502261a04018412581fa27f415884e71166134c1dd82528227044c33488c90e51044e12d89fd0a1a220431d86431182172411e8a0b0ca623240cd40fb93fa19bc36f88c901f61caa07fc0150f2200542b0809304a21a2c46489fd0e7e1bbc07dc22d106d024e00a8561079e1b4c36786d50d82096c01c86b901261af427389dd0d6a0cc40e7844d0c7618fc43e860f028217f424d86c90856140c1ed834906ca11dc20e86c706021b2a049c25b0236143444085b90c76190c36488c110fa172411f821b1416063c21386b30d62023c0a181a0811309ac447403984a20e2c257896b128100c6464873880471c3c11588c90e19008607e888b025a047446680ba802b022408989cb0126093406c80310a46008c03c801507161a1434187210ebe00e43c3855913662454442874f00421de43b88223039a0afc0b087070dd6128421e80c70ed20a7417e82cf0bd60ecc4c140c7880a26c201cc0150226272c390875f04b2024c12680d901fa00c40118079064a073c010826f120e04cc2248097014e1de438380390ee2230c4c185e70ed21724079856f0dd5008600a875f04b2046c3418685049a0364011838b0e9e258c1118281048205842df85c10a2e145425885ab0b3215fc2d2820b05be08e409381f702a605441a181910042031c26640938046005439d40318112008c03c8015012603ec1368113020210341928023002a134403c826f11161424483812f090601fc23e85a9119a026c0608031005e022c27987d10de903ee00a8113139603ec011838b0ebe1d3c39d878d023603fa049c0150aca0c9401184d10b5220fc39d84af0f19022600a86aa804700543558023022604041378089026617940538013009d008e00a81130d56272c09a87210ebe090c08d814b0f1a04943a780fd0e0e0524375814f0046058c3ff40238e9e272c390814f10261f942a3842d0f4e008a03bc43d0286252c4a6819900ee024c1d3800702d20bda0b2c0970381057e1c581270fee020c12387688297005408986ab139604d43af850f023604943a7868704a203f4192870702921bac11382810b82052c00b8771123213843bc414b8dd6148c2b2878705aa1da41cf83e9107105261c58067028624c4036818d0312034c3b486270176020c04781270a621dc209ac707064a1a1c39081cf039a1e1c37586ab002e019c0a182d512321dc40c6810d0ed21de41ed80d3053a0bf42f540fb81f61d0c12e8714824b1d3c12b875e822b038c42e4113802a1b4207dc25904ae1c42044c4ed04de25ba020c271008204bc00982ba808309c40fa80b106a604ca011c7bd1152200200ac0150082008a03fc423038e01fa008c01103d5010602080790476115422c855b09c60c940078889041a274c009836902020fb418f8592801f156c27180790476115c22a845b08b2272407e820d08f60fdc44489d306d20c7c04483550226003c1544011802203ec2784113833e0f040d140898292059a020c9650b95008e00a855b0046153c137802300820052031c7350e62260c399404187160104031849b0d721af4360808580ca03640b040658d72088c35e406380f208ec22d83250016156c40e86b90d6a1ac401a80d9039a1f12020c0790476116400980a3096a1c02011c015009a008c02083ce809b156c137855305e611640094023802a008c00a804189860ddc2ad881d0b9900d635882270d79008e011889d09c61b4c35a86bd0d8217b408d850f06920d3402084c7097213f4449823b006a0e0c456812d0f4e0f62020c55b085620740f086b110da089c0ea824e806b08ec1bf850b09c6156c201850706920e2c18c86c10d1a046c457848f0a521b2c1888629073224ec3644023881a191200ac0850d520214011804100c6107c03c836909c603f4032826f139e218c11088ab009a05ac0518079139e0c94409808901b21f1c00a81fd019603c40178423103200d425784fa811326b412c872a80cb0da41c586990d3e1a7406c824d0446058424d84af121a1ab2031c3250c2609c405180630d3204bc34f869d03d6225a031c4e300f209c42aa82e712ca03f41b4897f10c6088404c879b101605740e281c913a2215c425806502261eac017814b033a05ec3eb4049844e088c36d4041810a008c496836909c603f44b280411122045434e86ad0d3e036c071850f0092107c34b869100c6146c43c868e80c703f444880e306d20454231838b064a01b402e86a10532006c09280ab023e1a8c18b86a5025a02242278301012e0b6c21382e8809309c4159404181fa24b41b484e304de036c1108041083e0124026890708760dec1ea8596809b09bc07e83d305ae059409a804d06fa)))) (q (q (ReplayFast.packedGroup 6 0xde41c183c6803304941004015802a0014121875e802b001435580050d0e006400a8325020e1b444ee804f11a204d4375876900421c1c00b87710d76022202fc0730a761de4224817080431da42b18787073e0fa44114019800a1aac368800d0e9e097c343801507161d7c08d851310e618ec321857f0b92006437580ff044e1e1c140813512320eac3bc84e10ee1006603388df1262026c06980dd04e6049c041809c801b001400a878e800b003400a800500320082024c0490dba08b4394403f84c2097c387402384be096c3a040198032008c01f855d01fa0da4192805f011a0c14273862f119e24d424d829307161a640e286a30d421a3c06c8359051608b42cf87a301470754076408d82f6125c13988e70d3a1a64111882680bf0064011803f0aba03f41b481e109ce09ac31788cf043a088430181ef13a202c44254019807e0c9400c4023807e02340e4401981fa0da4088892300be03c400c8022811b05a401fc55d06d21fa401f8369098603f4231889101c605243258161015900860028015011a0c9401086890d5a008e04980fa80430c9401081c9005200e433186990126008a010c0fd06d20c9405180af04b600e433180210d3102be34f872b13ba08ac3a040a38d160704357408d800a061c0468005033a144c08d80cb0052036c07e8369001a00541c5832508c6224449180d301c600fc27384d312e61a5c04286a500e618ec2bf887d09c2049c0a085d70d46020c24d82990145021607e80ab015e052c00d403f81fa224407183691246118c139813307ae00fc04280a70c96006a042c0850165032e0468005001a032c0c3c68911921ab2065c0cb0a1a036c0d4839b01fa11bc1c58319033a046c12d84631122034c0a4869d10e60a0c31d84ad0afe230443e835f024e08fc10d841500e225a416485d282930da449180fd014a222c0b688cc8197061c071888c8147139c1b484850c5d023600a80050d162324357404389ca010a011c0a313fa00e401186db039a1b6c39e8729044e10a2042c0131191002e3a986ef029e1c92002c00d002a001436a839b0aba1b04289808d010a032c26186b901b21a340058401080e173421e89b080170c9400586c90d8e0a4c14587d28197139c36486c10486046c2ae838b064a0c6440e879d0d621b1c34689dd0d6a0734065800b0d7203642e687f7087a17a42f987cb0ace161c06bc2c9024d0216360824307161af404286bd011a1b2436a86c104b6144c2ae80cb0d72271c06c88b9101a1b1a065c3770d6502362ae83250d1a147435940858936130c04286b881130a2c40a40318e1a1cd42298062800b005400286d50da61ae4360825b007100160068015000a1b5434686bd0d821b4c4ee850f04b61ad4029863b0afe00c2029c53b00e611240b886ca8063096c287838b118221f412586b28053098412d8712800b0e2c18c82090d1a0f3c36986c10daa194428682831102046c12d839b09be18ec31e835f0afe230443e89e3047e086c0ee800504e6026c359814701160522002c071082e1b4c256849f0d82046c326864f079e0e2c18c81a9014a00a409380d7064e00142ca8138800b00142b480f905420d12014c083059202f418886c8801b00a400a800d00621a04192805301261aa2029c08d0e7209343c5874d04461d7408d851303ae093c35489fd0dd100c600686ce80530034044871e801b00c40298089002a071c0e4844d04c2073c07e8325001a139c4b980930052223434f811d01960ff4096821f0c7e025c0a6859a801b0c94139812f001a078634c869d0b6e1a7a0e4c1c7064a1a2c0e480930d5d07263b1873f06d209cc3a981d711ba04bc357837d03d627f429a82950ddd071e392865d064a1c3438985b70e1e1a5c049c0fd06d225dc049811d1221044e13081cf0636012437f403180a6022401880150716118c1b48199098603f444880d3022609840e7844d038e1a7c08d82430a260ff431d857f1182049c11f80830d22063c13a8817034609cc30485fa838f03f42698273026614b446441138cba232434b40ed8226087a029c089064a03b400580530d6a1ae40e780d90f8d03b60448031002a0c9426186d50d6a09840e7844d0d82046c121851307fa18ec31f8643118223ac2e4823d050207543598371006a080c10084e7020e087c0a3814d01da070c08e85ee8383277407d4089802a02240e0808d0f161aa43ae873913ba16dc3a6408d811a1aa20e0c0890d9d061e07e84e712e6061a0b4c6af0d160da4192802f81fa0086052812d11160474466810f005e0082044c169002a070419281c70d3e1a6435785b70d3a00a408e8088838f0c9407e89dd014a04b408e800c838b090c126872a801b03f41b480fb0222003407841c182d20704121819d833a1a7a0e0c16906d20054231819903821a7c32580fd1246096c44880e3056602a4135812d0d3a047c07f801b00ba1a3a0e0c9dd08c60da407e899f1246222c12a858b033a03fc33488c8833b19bc46441998d5e1a2c4bb418784d6087411081e502bb05744f8417b84be096c34d416982d2090c3604169806200540b489dd0d1905a636086d50d7a046c12b85130b6e21cc35c863b0c86130c46085c9047a282c0ea86b102cf0dc435940818176020403089610c56276a0b0c379015204b20a9c8b10202139c12d88c110fa) (q (ReplayFast.packedGroup 6 0x13d2059c38b01b215d2058c1cf1286098437f40af92f6096c43d409187120242051c26f0c3102661cb84408127078c002408d87122262001c4ef0005021622b845508b2004c1d8407d85fa0fd203cc26310c901ce014830880df1fbc3df81bf1055017e12b824880b706dc024405384ae097434a404d87b627b2022c0fd11a900e6080826b056500460688044800b000c3558039000a000c0088780805701bc0154049857e0442022c0fd1116161201cc0030da100be2ac842e80231a1c007c0fd086d000e01c800500060da407e800f063a00bc00880490c961a5c130869f0236144c026869d09ce22344588355044a039406f804505361ab4042801b07221a9408f8073025a18ec04b895d00fa21f417682eb04361a8c17d842708cd0136289811b04c221c44f386988093004429b802f01fa222c0d3808d04e604bc099809f02de006a008c871063a0da402986af0c96138c0268445026a012422c84570021014e01780fd06d2222c0d3808d0132010c4b280498ab6017c47e404384e61a2c1b6402f90e200bc02186990c961a7c2db869d111a02c44be404380ae04740a4402f90e2071444e80fd06d21abc345873f0ec60db448d89fd13ba02941d5811b04aa0bec189830d05b201243a987750eda1df408780bb03ae0e3c14e80d30106049c2be85ab0b32177410582390c2205340c781ca801f0da433d86a7012623244fe874b0e6e1b9c017871d04ba053c007875b04e6075c4fc87f0800700e400286cd0ca2000c02d86b500f21b541308361063a1a34291825107221434029863b118221f4430849b00861af42738107015e1b0408d80a30479010e03c86d5008603ec36040438d6a01e436a826104a2143434680530c8617241048035072218ec43e886109360d8402186b2806b00d42a086b081130c44189830d0d921b1c13486ca80f30d84328890b00bf156c2718125099212dc44984448007194400286cd0072000c02dc2250da5000e01c889d0daa1b04289824302361a344ee80230d7a02940d4864d0c9e00141c88881019616dc31d863f0afe230443e85e3047e08f410d841703be0edc25986150c2e16441ce856d00b602f404181270186000c4b4405b86220c4c18686c90d8e1b2c22889368073001401c805b063a0da407e805f00f2139c4b9888d11620d5407280df0bee0a6c04280ff12ee006c352869700521aa434f811f1412144c096863b0426025c0a986a305d61ab424a83010d4101e602f853701fa21c418e836903c221340d3888b009207140118079041e1d343a086dd0136144c0e882730502015c2df811d110e006c29c8a0709ae25e43a4407980be21c40f0802301fa069c426888b00f21a041954079838a03f4445811300f21c4c02b80a5070204740324079802a0cd2032c4df0dbe19bc00d8a0b0b7e221c13d853d0eb211244c6405f863a0da402f84e712e6223445880e501be17dc0cc801b023e247a02fc0fd00be019434584370d5d0196438808900f2019204cc87106d207b428080cd113e0e8c03489c1052d01e607e888b12ca0caa032c0490d3a1aa434c869f0d5a026408d850f0481017e07e887113fa1abc34e86991122022444f869f048a1ab202dc77f0d4e27f404986e70e96016c3c280150eb5016e33d88c90e6e09344fe86e703a201243a580fd13961d6c38e811b04ae075c0a7824f0416143c2d8878311d6155c49781630892070c04b812d023a07ac3f040398d9e1a343668651063a0d8401c84e7020e277436086b50236090c12c81cf00b61b5428983fd089a18ec31f88c111d608f411f81d5031e1acc076821f021205340e18097025a0e0408e84d50101016e083888b13ba139c18e826f13d617c409983e5013e029c059846d019e27a201cc6cf0d7a00e436a805f0d72016c35886c1002b097c00a405f8b6e1b0202dc0390daa1af436084c904be046c121851310e618ec460823d03aa059a01cc6bd06c20c7401c80350d620224369825100b61ad429a857a80b709c4360804b84ae20d201cc4e30d7a0d84328868d0d9e04ec35a81cf04ba00e403286b900f2022412686d307220a042df85c10bba21f402d804b0d920e34360405b8da6126c4af86c080970e4c18e80eb065e229c08e80c90d8e0e144708355057a1b2c14d805e80731a34328836102761ad40e784e30992217c2ab850508e21b4c1ed86c700721b2418183c90d8100e632884c909c60d84103850507e622b4346813b063a2484070804b0d66050c0c4805b12c2047c01c413b814a09c40988379006504260848159043d04d6271855b088a16244f9812586c213141fb84fe822f109416183750c022292088c2fd10d503fe07e84e704d6057411040fb8b6e1ae2065c391050502ce1b084c9119502c606f80e5015102be2738361077d024e33d80930d9902b622989fb00e5027647d88f8811b25cc19540438806010c282408986c21304486405f889e0b9201cc393063a0e1416288e2802b090c07f400d873224ea002c0050d561b4400a873b001a1d7c12d80390f1a144c08d80d9073616a41c583190b6e1d3c4ee872101121e1c02f863b0afe21441af8127057a020c45d815f0ee10226002800d002a1cec3af85b70e9e1aac368825b0a2603642d4838b07fa073c31d8643118221442e481170ade0a040ec86eb027624ac1ab832c8043) (ReplayFast.packedGroup 6 0x16fc2e085c30b5616642bf85a510a2175403086690e520cac47b874a80c3096400284dd00c20dac45b86e0810f001402d840d0ab2058c40887fb039a02dc36e81f906561b9a024c00500b6071402481cd1015012637686db00be1b72020c07f000a016c0e2869d0d321a4400281f90d4e0104325869700a6021420f82810b7e17042e185ab0b3215fc2d285d5009102162ac843d0bb614ac069849b0996065424585a5009901fe021869e80e70ecc167404381fa222c3a0800509ba1cac337805b001702cc195875a800f001434587530ec601cc35782730486010c04d812f0f0a001c0fc873f0616002c4fc87fc80f70db43a5406b8e1a0cac0fc871c80c319fc33e803b0e71016e11782290e51012634f86470c9200ea020c69f00be1ab201ec39111b500d634b81cd0d1d00260a880ec80031acc00180010a6e0024237852e80130014000868d0d9e1b04121811b0a2625ec12d863b0c8623042e4823f031e00244ee86b501961ac401a86d3087a00f40a1819e807b00d4369800500021b04121825b12f6190c2e4868d0012277435a80cb0d62041c08d85130c76230411f818f0c7e178c36784db0d7208bc05982810d9a06c40d7803d014e1b2c02086c9071e0bb2020c43d0ca20a3404783110d8e147c14e82bd117900f64458651025a0e0408e808102fa009c04782fb0d9625643644035800a0004360824304b625ec32185c90d1a00244ee86b501961ac4083888b0a26046c31d88c1047a075443e857f0ca2136c1c8844b11b6023424d86b90d9a050c080820480131b04121811b0002096c289800512f618ec460823f031e190c2e4863d0baa1904367868d0ca20e6c4de86bd01f600240528035087a252c0d18143028e023c04386b10d9218ac3d085f5071e04b41b986c707020afc15186ca806b0004019c5370006157c13b40098d7a1b0412d85130ca214dc35a8273006a022404d808b0c710006002800300121b5434686510d82090c000827113ba029402086bd026604c40458257069a0de405d803300c20f3406486b08003194434686d5001211bc00186b5039e00f400089eb020e09bc49e807f013604cc2b2808b028e025c05381a50d96109c22383870d91000601e81f30d821ad412c8009039e090c3468005137a1af414084dd0b7e170c2d585d506d622dc35886c7028601ac3eb80010f5500f636086b504b200240e782430c9a193c36a80050d7208bc14085bf0b82170c2d585990afe16942ea803b0d7a09bc409403b800a08bc12c824309ba075c42280d51171002600486d50d9e00ae2ac827680131a3436786510daa002449e85f113ba09bc08389eb123e026c03f8133090611f41c0808b05ba00ac06040098d821b4c1e78005137a1af407584dd01221b340048271008202940458133026202ec1a683790bf1002600289bd0d821af426e80910d9a095c287811b0722194435a80f902d6050c07f8281007a04bc04d8009011603a4030803b018202ec1d0810b05220c3404b846b0d921b1c3658049090604242ef403d800a26f436086bd04ae1ad41c8811b0a1e03e40a180ff0502194401e837f0a8615241f786310916123c3658427087e0bec18985270d921b1c31482bf0bba0ea40db886a807b0e44360811b0a1e00144de86bd04ae03e426e80910d9a194401e834b09d613a42a2854b057206e424586c707b60fe41ae807b09f20ec424d861b0862045a01ec3910d82046c2878005137a1af412b80f90286137404886cd0ca2016c224854708b21b2c01e834d06a20414081812b074a135405e89bb0d8e0c4423f80b90d92063c49b85bd047d00f622c86cb0732050c360850f02360e44328807f111602d42ef803d093207a40ea896113c6231c0858110807b116436584570892194404281b905ea031c01e86c8816b1164365850f0722194446085b510fa278c310852703aa126c21384bb03420dbc17a83f901060bec36489170789016e00289bd0d7a095c35a83910236143c07c814301fe0a040b584dd0ca215340b886cb00b603d408281030256135408480bd0bbe16b417d831104221b240d981b512b1016e00289bd0d7a095c35a83910236143c07c814301fe0a0426e80910d9a222c02d80e10722046c2878005137a1af412b80f90d6a194405a41118b760cf44a786c880b7222c0b886cb02d6046c1c8865112c204242ef810b0d920afc08884d5054a1b1c02d893682230e641c8813f090e0cec0c783208217023c4db41098732143c32888c110fa08fc293818f032206bc08584270342023c26a86c9013e0afc3ca835e816b050c26e850f016a18742d6810903aa231c1058339029a13e41ed818a82130814068849b12c2181422e410181a60384471812712c2027c45140b582d6143c460887d047e149c0c78191035e042c21381a10f8602d44cb40ff8a1e046c1c886510b7e17042cc85dd0afe21f44f1823f0a4e07540c784270342020c0478087024e1b2406980d109aa258404f80bf12b60c3436386cb009206f449b40f98d6a1af43588035029e07342e387e30f321e5c49f87a702ee0dcc40787bb05c61b2a076c0f9042103ae36986c10d7a017c35c40e587160e3c3b740cf92f618f42ea835b09b613e405888d907c60f7424e82ef0271016602c80be8127024c35340cb84621502064c3ff0822282a061c2290c6e))) (q (q (ReplayFast.packedGroup 6 0x233417d80bb0106023c3ba800f0f0a0d6c04887910a5e1a2c21e8919121214cc3be876d09360ca2003c001000e0024006826f04e9003607e80050d161d8c357804f0486222c033873f065608bc3c281fb11ee12ac09e8851009a0632004c0070146001c07e800500061c2c35786ef046200243c5856307ce23444d440098dde1abc34580fd000a24643be80090cb6005c46887850eea0394012876c80131a2c35789190efa1d8c08d82430dde001439f80090f0a12341c588f701b21dd42f980250b0e26e43b640098d16003a003c0fd000a001c013801f04860024006806700da004400e86f10dee1c144d186fd04b2137411489b4803b000c0a1884903e1004649880dd042e0d1c033892911be03f4445840d0036276404f8379070602ec05f831100ea050c0c6848909021532006c009003e090c0138003001a268400885cd0aca206a008c9a1000a26ac07e888b0236090c001804501ee0d6c1c580110e1e1b743a6825907ce0074140849b094617042e185c50ea215fc42885d50ba2183c28c84f904fa0d043a3856b0e8a1fac069812712260b341658478802326844d5825709ba0d6c14085c10b8621442ea84f907b600ac374801102fd00ae1ad80c90bea1d9c008c3670fd601a406980e301ba244c2d082b6801b0014004802702ea003437b86dd0e9201143a5848d07161d1c01282d50e890036004840d000a26ac00f811b0486009c26e800d0de2173438486d70a1e0244127870303aa0d8c0738010801b00140ba89ab0236090c022848d01ca003436c871d0e321c6c01282d50e2d00961ad83eb05160bf42e7400d89ba05d400681cd0dce024401586ec801b095c14085bf0b82170c2ea800d0ab2206a006c5ab0af2095c00686ed0f061dcc3bd814f0bea1384105876b046e0594484400d8b56095c26e850f01221b9c3b78777029e0bfc0064009803e090c01380fd000a1a74029869109ba08a4004806d11aa1a8435380910d5a009420f89b50d51009628c855900ed0026002869d04521a5c121868f029e002435480c9013a282a004c6970d3a1a3c0a78035000a08a426e824301fa11bc00486a701221ab42ac81630fe500260a780050452137432486470236090c1b1833301ce1ab408783910a1e0144065824f0b7e17042e181dd03be16ac2cc857f10fa16340048211047e257c293818503020cfc19e819103260f841af802501ae0f4200fc02701fa001400186fb0e821a7c26e8229003e01540a18067126201b43ad8997031a034c1c5812d07b613dc1bc849b09461d844ab81f0803f1c4c3a0825d000a08a426e866b004e07cc36f81cd029e00bc3ae83e7008a1d6c1ad838b01920ffc091861b0c3a188c17885ab10a2163c253849d018a244c0c281830826007c09b402f808a1d6c38987410dbe053c0e6825d005e15640b187ec805f00141ad80db0ec2128c061402781fa0104445807f000a016c001804900ce009c387865d0de21c3402f81f903ae1c8c38e8363034e02141d7836d019a1c7c00d809f00b202ec047803709d613a4210854b086a202441984731061009e02080fd00fe222c02480670236001402d81c504b2009c01786f70cd21ca401d874d039e0a042e0857f10a223dc3a58363034e0ebc437801b01a6027c05d8083011e049c1c7874680771bdc33386650a46019c00280950ab210f40858749018e1d1c15f874500760bf414e874b016603642678983059e13641d9402f80fe096402080fd11160124033811b000a016c0e284dd005e01843798739039e0a042df85c10b8617742bf85d5116e1cc43f582b501a61ccc1c78127010602ec04b80a711861cd2030c25900ce001402d81c5000607e40eb80f706c6033403186550cae268c030828080c703f41b1806b00ce018a035c285050e004c42080a705f2152c0994063875e03f40d3836311160db400d809f017602fc04780370842152c40487c1036e20ca01bc31d054a09fc1aa402f80fe010407e888b0092009c2918067012a156401786f30e6a10f408580c70e661cc41c782bf05fa00ec39b828b006e0d2c30f844900c624dc09082d10bbd00de39b87350e620a7439982fd057e0e6432f8661000a137408d81c510de00dc06981df00c601cc2f5403b881a003a017c40d000a07e401d802f0e0500ee0eb800503f2156404a840d09ba019c08d805b038a10f408580c7010a1ddc33c86770eca1dbc1cc82fd053a00dc1a5861f089224dc2ef85e10afe169446085d50b5e00ea01bc0e5000a21bc06680d3006e1e7c3d7882f10620aac16682af0b02049a030c5bf0b82170c2d585990afe16942ea803a804f096403380fd1116046c002805b038a018437b86690ea21ca41c8850f11b618a431986350b3224042e4823f11ee0a040d7874b039e069c1d7874d0036009c085809f0e921d1c3c9800c80c3019c0e2800300d61594030889b0e710186002805f0d120182035c00509ba019c07e888b0236016c0e2840d00c21cf448c80910e6a1cdc1b181a7075e21bc00d80d313b2027c1bc80bb12b6020c398857309362284144806b011e1bca035c9d70e66049c2be85830bba176403e406181fa222c0e2800500be07e40eb8783063a0d8c1b681a7075e033400d882d013e151c2a281bb00dd012600280490e1e1974035404991a2001402d81c504b2012404389a10502) (ReplayFast.packedGroup 6 0x24006400b800609ac00281c5001608bc11886db04320754395811b0a2602ba005c003000a136c4ee826b01fa001434c897d025e234c32580b3015226243534003800a136c29b80fd000600644458057014a04740058243038a036c22180210e8219bc199849b0452005c466875b0dbe02ec1c5808f11ca1d5c06983150fd61d52005c019000a002c0078015045226ac3348016801f267c12a80050cb2005c00785cd0e061294384401580ae047408c899f04aa029407e888b000a00543348741002e2334007851312f61b7405d874b0c76023c1ad8747124a13841ed83eb0e920b1c3a2401580ae0de44cf8255014a001429b80030036144c4bd863d0baa007c00a83330042126c46c835b1322242407b401f933e095410b814306ae03bc4994015800a25ec31e85d5003e1bb400a85f50f1224243b5401f800a136c001839103c621dc24d88e901ee1b9c48485f50ec9006e02b811d0702267c12a80a501fa222c29b866f002e233400786df01761d6c045808f094a01943ab87610eba2424010875509360c52005c01900ae047408c80a501fa222c00284db00b600bc00586690e521d0446680b312f602ec3a5863b0106023c1b1857f0e8e21bc1c7867080170064052899f04aa015c1bc8119000a00bc019852300b6047407e800b00ce02ec041808f003625ec2db863b0cc61ccc2bf89bb071e049c0ab80d31205006e03380bf05f602ec0478083000a136c337866b0cda1cac3ab89bb01660e3c05081570eb61d541a4829b12060a9c0698759024e0afc2be85810b06177444383ad0bb224dc44182d30a220eca005c00500b603f444584db05aa002c4bd85b70c7a1b6c39885d50be9002e002866f00161caa00cc01904861a7a00cc005003208a434e401983c2008c0d480050736191c32586490d3a1a7c08d851312f618ec31e8643118217542e4823d047e0a040ea81df00321ab419986a706320d6c1c5835f124a236420d8071076a033c09c85950b2215a42ce83e103a50066002897b0c7621f407e80930c420d8c073849b05c2043c06888e9005a0582009c005000e14dc000801f004a0074014801905aa196c4c88013009e006c38987170db2144c1f582311249004e00980a702da103a00dc0050a6e000c00d84430b9a1b5c2af8231106d006e00282d5132203f444585370006009c11886530dbe162c373824312f604341c584a50c76034c07186ed10a2006c1964027800a03f444584db0a6e000c013824301b619bc3ad88cd0716043409180e311ca006e00d849b00422762013c2d501fa222c26d80b1006a18ec32188510b92032c2c586e70dc21ba4086810b01a61fdc3714019800e000400f80250052001407e86970d221a7c121811b0a2625ec31d8643118221442e4823d0196075434781430cb601b4353899107160062012c01f000a14dc07e803f04e6009432e86f10e1e1c4c34b836d0452090c289897b11161c743218133025e026c466835b0b92237c0a3892505021b643d38172804b14dc139803f003e001407e8025111604cc097809f014e004c4f789ab0f4e009c37b86fb0886065c36b897b046a01e2013c53704e603f409987a7000a26ac01f802704861d040bc86de804f03f409980a70026237408c812f1116136c05880350c76190c2e480cb0dbe162c37286e906da144c08586e709c21b8a012c00501fa192c34e869f0452090c08d851312f618ec32188c10b9204cc097823f01961a3c18580470359007e00284db01fa007c32e870d0d2e08bc012401f804e0714014800509b600ac00f86f30df608bc059897b0e06190c1b185c91256032c36b401f81fa222c0e280290736001400f822f04620b54331872b0e621b6c195811b0a2625ec1ae8067125624c439b863b0c820d1c069827906320e2c252857f118221440ad8373024e1cf411f823d12261fdc15e8083031e07541448733010202644c981290779007e0e28029000a136c29b80fd016200d431e85d5003e019c49580f312620d5c1b180d309f20f6c0c6814501e2047409680a7006e08cc018848d0e7100de001853f091a03da00fc0050052071426d80b1006a190c2e480cb01fa222c36d8653003d00d626d897b0c5a0ab43ae844902e21d62015c1c5000a136c07e86910d32191c32586490d3e08bc059811b0a2625ec05886a70c7618f432186a9063a0d8c460887d0baa172411f823d007a032c140819303b61ab434781ab072a10f407989891246235c350805d01be0d7400d826711b202ac1eb83df0d4a085405683d10ff1009e0e280290a6e09cc0f088dd0232009c387870d04ca1c4a013c1c511ba0464017812f03d6009c015402f8dee1bcc13286fa804f0714002805b09b602c407e8133014e004c04f88dd023204bc44580030a6e009c021851312f618ec460823f031e00bc39c801b09aa10f44d3402f81fa04cc0538013000a136c2db80b300f500ae002805b104e26bc0cd40278abe20ea012c0b31116280a00fc32b01661b9a00ec0dd03ca0342008c34b0021005e02b811d014a03f4445821711be0d242344011822a003637c89f08013038c01c40078002001c004800d12fe028a006c00104e2272c002869f0d3a090c114804a8013001c00489dd0d5d002600080070ec61a2c38580fd000a000c2d3875304521abc4458057014a0de41c1811d00b2)) (q (ReplayFast.packedGroup 1 0x740064009800609ac005801d13ba03f43258009001e00440aa400f8016001400189dd01fa00244348039069e1a7c34783570d42144c12d8a00801b) (ReplayFast.packedGroup 0 0x1400380010026000c4ee800b001208c4347864b01fa09ac0aa834b022a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16002 : (runProg 6 (evenMask 217) (s16002,get4 s16002 0) p16002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 54] [40] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h32 h64 h78 h79 h81 h88 h92 h93 h94 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u12 := (R u32 (R u16 (R u14 Z789 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z791 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z793 14) 16) 32)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16002 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7569 u88 88) u94 94),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1355 u92 92) u94 94),Z2671,Z3765⟩,⟨Z244,(R (R u32 Z1647 32) u64 64),Z2872,(R (R Z4696 u48 48) u112 112)⟩,⟨(R u107 Z548 107),Z2055,(R Z3100 u92 92),(R (R (R Z5489 u22 22) u48 48) u112 112)⟩,⟨Z1010,(R u109 Z2326 109),Z3454,(R (R Z5854 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7677 u64 64) u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1411 u92 92),(R u113 Z2719 113),Z3861⟩,⟨Z332,(R u43 Z1804 43),Z2956,(R (R (R Z4871 u8 8) u48 48) u112 112)⟩,⟨(R u16 (R u14 Z682 14) 16),(R u109 (R u107 Z2140 107) 109),(R u109 Z3145 109),(R (R Z5578 u48 48) u112 112)⟩,⟨(R Z1144 u88 88),(R u113 Z2507 113),Z3553,(R (R Z6533 u92 92) u94 94)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7826 u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1520 32),Z2777,Z3885⟩,⟨(R (R Z405 u80 80) u88 88),(R u109 Z1918 109),Z2984,(R (R (R (R Z5007 u12 12) u48 48) u93 93) u112 112)⟩,⟨(R Z908 u22 22),(R u43 Z2222 43),Z3239,(R (R (R Z5658 u48 48) u93 93) u112 112)⟩,⟨Z1169,(R u113 Z2557 113),Z3615,(R Z7127 u64 64)⟩⟩,⟨⟨Z179,(R u32 Z1581 32),Z2828,(R (R Z4451 u48 48) u112 112)⟩,⟨Z495,Z1995,(R u107 Z3028 107),(R (R Z5385 u48 48) u112 112)⟩,⟨(R Z983 u81 81),(R u107 Z2271 107),(R (R Z3314 u96 96) u112 112),(R (R (R Z5745 u48 48) u93 93) u112 112)⟩,⟨Z1278,Z2637,Z3683,(R Z7501 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7642 u64 64) u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1360,Z2675,Z3810⟩,⟨Z283,Z1731,Z2883,(R (R Z4704 u48 48) u112 112)⟩,⟨(R u107 Z558 107),Z2081,(R Z3104 u92 92),(R (R (R Z5501 u22 22) u48 48) u112 112)⟩,⟨(R (R Z1036 u88 88) u92 92),(R u45 Z2335 45),Z3488,(R (R Z5864 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7697 u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1420 32),Z2748,Z3873⟩,⟨(R u79 Z340 79),Z1833,Z2961,(R (R (R Z4894 u8 8) u48 48) u112 112)⟩,⟨(R u79 Z764 79),Z2176,Z3183,(R (R Z5593 u48 48) u112 112)⟩,⟨Z1148,(R u113 Z2513 113),Z3570,(R Z6792 u64 64)⟩⟩,⟨⟨(R u65 Z127 65),Z1526,Z2787,(R (R (R Z4031 u8 8) u48 48) u112 112)⟩,⟨(R u65 Z434 65),Z1953,Z2988,(R (R (R Z5031 u12 12) u48 48) u112 112)⟩,⟨(R Z931 u81 81),(R u107 Z2228 107),Z3252,(R (R Z5688 u48 48) u112 112)⟩,⟨Z1193,(R u113 Z2602 113),Z3619,(R Z7230 u88 88)⟩⟩,⟨⟨Z185,Z1590,Z2834,(R (R Z4496 u48 48) u112 112)⟩,⟨Z505,Z2020,(R u107 Z3037 107),(R (R Z5408 u48 48) u112 112)⟩,⟨(R Z988 u81 81),(R u107 Z2278 107),Z3322,(R (R Z5808 u48 48) u112 112)⟩,⟨Z1290,Z2647,Z3707,(R Z7506 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1385,Z2680,Z3830⟩,⟨(R Z294 u78 78),Z1772,(R Z2892 u88 88),(R (R (R (R Z4808 u8 8) u22 22) u48 48) u112 112)⟩,⟨(R (R Z614 u80 80) u92 92),Z2091,(R u45 Z3117 45),Z5529⟩,⟨Z1056,(R u45 (R u14 Z2339 14) 45),Z3517,(R (R Z5868 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7729 u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1431 32),Z2764,Z3877⟩,⟨(R u79 Z346 79),Z1873,Z2966,(R (R (R Z4947 u12 12) u48 48) u112 112)⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z2203,(R Z3208 u94 94),(R (R Z5620 u48 48) u112 112)⟩,⟨Z1152,(R u113 (R Z2521 u81 81) 113),Z3577,(R (R Z6847 u64 64) u92 92)⟩⟩,⟨⟨Z141,(R u32 (R u14 Z1535 14) 32),Z2804,(R (R (R Z4104 u12 12) u48 48) u112 112)⟩,⟨Z455,Z1965,Z2995,(R (R (R Z5048 u12 12) u48 48) u112 112)⟩,⟨Z953,(R u107 Z2239 107),(R Z3261 u111 111),(R (R Z5700 u48 48) u112 112)⟩,⟨(R u32 Z1219 32),(R u113 Z2613 113),Z3654,(R Z7263 u94 94)⟩⟩,⟨⟨(R u1 Z213 1),(R u79 Z1618 79),Z2841,(R (R Z4604 u48 48) u112 112)⟩,⟨(R Z510 u78 78),(R Z2043 u111 111),(R Z3073 u64 64),(R (R (R Z5426 u22 22) u48 48) u112 112)⟩,⟨Z994,(R u45 Z2311 45),Z3337,(R (R Z5829 u48 48) u112 112)⟩,⟨(R (R Z1306 u81 81) u93 93),Z2662,Z3713,Z7514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7658 u88 88) u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1407 u92 92),(R u49 Z2694 49),Z3854⟩,⟨Z319,Z1781,Z2942,(R (R (R Z4833 u8 8) u48 48) u112 112)⟩,⟨Z618,(R u45 (R u43 Z2103 43) 45),(R u109 Z3134 109),(R (R Z5561 u48 48) u112 112)⟩,⟨(R (R Z1090 u81 81) u93 93),(R u45 (R u43 Z2393 43) 45),Z3536,(R (R Z6455 u88 88) u92 92)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7762 u64 64) u92 92),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1487,Z2773,Z3881⟩,⟨Z392,Z1888,Z2976,(R (R (R Z4986 u12 12) u48 48) u112 112)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2214 43),(R Z3234 u64 64),(R (R Z5643 u48 48) u112 112)⟩,⟨Z1159,(R u49 Z2531 49),Z3593,(R Z7001 u94 94)⟩⟩,⟨⟨Z172,(R u32 Z1574 32),Z2821,(R (R (R Z4352 u22 22) u48 48) u112 112)⟩,⟨(R u14 Z478 14),Z1991,(R u43 Z3002 43),(R (R Z5335 u48 48) u112 112)⟩,⟨Z970,(R u43 Z2244 43),Z3292,(R (R (R Z5733 u48 48) u93 93) u112 112)⟩,⟨Z1260,Z2626,Z3675,(R (R Z7433 u64 64) u88 88)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 (R u16 Z1633 16) 32),(R Z2866 u64 64),(R (R Z4675 u48 48) u112 112)⟩,⟨(R u43 Z532 43),(R Z2048 u111 111),(R Z3077 u64 64),(R Z5451 u22 22)⟩,⟨Z1002,(R u109 Z2317 109),Z3403,(R (R Z5844 u48 48) u112 112)⟩,⟨Z1330,Z2667,Z3735,(R Z7527 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7579 u94 94),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1356 u92 92) u94 94),Z2672,Z3769⟩,⟨Z247,(R u113 (R u65 Z1714 65) 113),Z2874,(R (R Z4697 u48 48) u112 112)⟩,⟨(R u107 (R u79 Z551 79) 107),Z2061,(R Z3101 u92 92),(R (R (R Z5494 u22 22) u48 48) u112 112)⟩,⟨Z1011,(R u109 Z2327 109),Z3455,(R (R Z5855 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7681 u64 64) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u32 Z1414 32),(R u113 Z2720 113),Z3862⟩,⟨Z333,(R u107 Z1815 107),Z2958,(R (R (R Z4878 u8 8) u48 48) u112 112)⟩,⟨(R u16 (R u14 Z683 14) 16),(R u109 (R u107 Z2141 107) 109),Z3158,(R (R Z5579 u48 48) u112 112)⟩,⟨(R (R Z1145 u88 88) u94 94),(R u113 Z2508 113),Z3563,(R Z6542 u92 92)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7847 u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 (R u14 Z1522 14) 32),Z2778,Z3886⟩,⟨(R u1 Z414 1),(R u109 Z1924 109),Z2985,(R (R Z5009 u12 12) u93 93)⟩,⟨Z920,(R u43 Z2224 43),Z3241,(R Z5660 u93 93)⟩,⟨Z1173,(R u113 Z2558 113),Z3616,(R Z7134 u92 92)⟩⟩,⟨⟨Z181,Z1583,Z2830,(R (R Z4452 u48 48) u112 112)⟩,⟨Z499,Z2012,(R u107 Z3031 107),(R (R Z5392 u48 48) u112 112)⟩,⟨(R Z984 u81 81),(R u107 Z2272 107),(R (R Z3315 u96 96) u112 112),(R (R (R Z5746 u48 48) u93 93) u112 112)⟩,⟨Z1279,Z2639,Z3684,(R (R Z7502 u88 88) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7643 u88 88) u92 92) u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1381,Z2677,Z3826⟩,⟨Z285,Z1742,(R Z2888 u88 88),(R (R Z4708 u48 48) u112 112)⟩,⟨Z593,Z2082,Z3105,(R (R (R Z5502 u22 22) u48 48) u112 112)⟩,⟨(R (R Z1037 u88 88) u92 92),(R u45 (R u14 Z2336 14) 45),Z3495,(R (R Z5865 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7702 u94 94),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1422,(R Z2756 u22 22),Z3874⟩,⟨(R u79 Z341 79),Z1853,Z2962,(R (R (R Z4895 u8 8) u48 48) u112 112)⟩,⟨(R u79 Z767 79),Z2177,Z3205,(R (R (R Z5603 u48 48) u93 93) u112 112)⟩,⟨Z1149,(R u113 Z2515 113),Z3572,(R (R Z6820 u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z128 65),(R u14 Z1529 14),Z2795,(R (R (R Z4032 u8 8) u48 48) u112 112)⟩,⟨(R u65 Z440 65),Z1956,Z2989,(R (R (R Z5037 u12 12) u48 48) u112 112)⟩,⟨(R Z933 u81 81),(R u107 Z2229 107),Z3255,(R (R Z5693 u48 48) u112 112)⟩,⟨(R Z1197 u88 88),(R u113 Z2603 113),Z3620,(R Z7234 u88 88)⟩⟩,⟨⟨Z186,(R u79 Z1615 79),Z2835,(R (R (R Z4533 u48 48) u93 93) u112 112)⟩,⟨(R Z506 u78 78),Z2021,(R u107 Z3042 107),(R (R Z5409 u48 48) u112 112)⟩,⟨Z989,(R u45 Z2300 45),Z3325,(R (R Z5809 u48 48) u112 112)⟩,⟨(R (R Z1301 u81 81) u93 93),Z2648,Z3708,(R Z7507 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7652 u88 88) u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1397,(R u49 Z2682 49),Z3831⟩,⟨(R Z295 u78 78),Z1778,(R u49 Z2902 49),(R (R Z4810 u8 8) u22 22)⟩,⟨(R Z615 u92 92),Z2094,(R u45 Z3121 45),(R (R (R Z5537 u48 48) u93 93) u112 112)⟩,⟨Z1057,(R u109 Z2360 109),Z3519,(R Z6133 u94 94)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7731 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1437 u12 12),Z2768,Z3878⟩,⟨Z349,Z1879,Z2970,(R (R (R (R Z4961 u12 12) u22 22) u48 48) u112 112)⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z2204,(R Z3209 u94 94),(R (R Z5627 u48 48) u112 112)⟩,⟨Z1154,(R u49 Z2523 49),Z3581,(R Z6974 u88 88)⟩⟩,⟨⟨Z151,(R u14 Z1538 14),Z2807,(R (R Z4296 u48 48) u112 112)⟩,⟨Z459,Z1967,Z2997,(R (R (R Z5049 u12 12) u48 48) u112 112)⟩,⟨Z954,(R u107 Z2240 107),(R Z3262 u111 111),(R (R Z5701 u48 48) u112 112)⟩,⟨(R (R Z1224 u8 8) u22 22),(R u113 Z2614 113),Z3656,(R Z7277 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1620 u93 93) u96 96),Z2844,(R (R Z4632 u48 48) u112 112)⟩,⟨(R Z511 u78 78),(R Z2044 u111 111),(R Z3074 u64 64),(R (R (R Z5438 u22 22) u48 48) u112 112)⟩,⟨Z996,(R u45 Z2312 45),Z3340,(R (R Z5830 u48 48) u112 112)⟩,⟨Z1307,Z2663,Z3715,(R (R Z7522 u92 92) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (R Z7659 u64 64) u88 88) u94 94),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,(R Z1408 u92 92),(R u49 Z2700 49),Z3858⟩,⟨(R u79 Z328 79),Z1784,Z2946,(R (R Z4838 u8 8) u93 93)⟩,⟨(R u45 (R u14 Z628 14) 45),(R u45 (R u43 Z2115 43) 45),(R u109 Z3137 109),(R (R Z5567 u48 48) u112 112)⟩,⟨(R (R Z1094 u81 81) u93 93),(R u45 (R u43 Z2394 43) 45),Z3540,(R (R Z6458 u88 88) u94 94)⟩⟩,⟨⟨⟨Z87,(R (R Z7775 u64 64) u94 94),Z87,Z87⟩,Z1488,Z2774,Z3882⟩,⟨(R (R Z400 u80 80) u88 88),Z1889,Z2978,(R Z4988 u12 12)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u43 Z2216 43),(R Z3235 u64 64),(R (R Z5644 u48 48) u112 112)⟩,⟨Z1161,(R u113 Z2550 113),Z3595,(R (R Z7108 u88 88) u92 92)⟩⟩,⟨⟨Z173,(R u32 Z1576 32),Z2822,(R Z4360 u22 22)⟩,⟨(R Z483 u12 12),Z1992,(R u43 Z3005 43),(R (R Z5347 u48 48) u112 112)⟩,⟨Z971,(R u43 Z2245 43),Z3295,(R (R (R Z5738 u48 48) u93 93) u112 112)⟩,⟨Z1261,Z2628,Z3677,(R (R Z7452 u64 64) u92 92)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 (R u16 Z1637 16) 32),Z2867,(R (R Z4676 u48 48) u112 112)⟩,⟨(R u107 Z542 107),Z2049,(R Z3078 u64 64),(R (R (R (R Z5459 u22 22) u48 48) u93 93) u112 112)⟩,⟨Z1003,(R u109 Z2323 109),Z3418,(R (R Z5845 u48 48) u112 112)⟩,⟨Z1333,Z2668,Z3739,(R (R Z7530 u64 64) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7604 u64 64) u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1357 u92 92),Z2673,Z3773⟩,⟨(R (R Z270 u8 8) u22 22),(R u113 (R u65 Z1720 65) 113),Z2877,(R (R Z4699 u48 48) u112 112)⟩,⟨(R u107 (R u79 Z556 79) 107),Z2078,(R Z3102 u92 92),(R (R (R Z5499 u22 22) u48 48) u112 112)⟩,⟨Z1014,(R (R u109 Z2328 109) u111 111),Z3456,(R (R Z5856 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7688 u92 92) u94 94),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1417,Z2731,Z3866⟩,⟨(R u79 Z334 79),(R u107 Z1819 107),Z2959,(R (R (R Z4884 u8 8) u48 48) u112 112)⟩,⟨(R u16 (R u14 Z685 14) 16),Z2155,(R Z3181 u64 64),(R (R Z5580 u48 48) u112 112)⟩,⟨(R Z1146 u94 94),(R u113 Z2509 113),Z3564,(R (R Z6598 u64 64) u94 94)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1523 32),Z2779,(R (R Z3976 u8 8) u12 12)⟩,⟨(R u1 Z420 1),(R u109 Z1925 109),Z2986,(R (R Z5010 u12 12) u93 93)⟩,⟨Z921,(R u43 Z2225 43),Z3244,(R (R Z5675 u48 48) u112 112)⟩,⟨Z1187,Z2574,Z3617,(R (R Z7228 u88 88) u92 92)⟩⟩,⟨⟨Z182,Z1585,Z2831,(R (R Z4493 u48 48) u112 112)⟩,⟨Z500,Z2017,(R u107 Z3033 107),(R (R Z5398 u48 48) u112 112)⟩,⟨(R Z985 u81 81),(R u107 Z2276 107),(R (R Z3316 u96 96) u112 112),(R (R Z5802 u48 48) u112 112)⟩,⟨Z1283,Z2645,Z3686,(R (R Z7503 u88 88) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7644 u88 88) u92 92),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1382,Z2678,Z3827⟩,⟨Z286,Z1768,(R Z2889 u88 88),(R (R (R (R Z4746 u8 8) u12 12) u48 48) u112 112)⟩,⟨(R (R Z612 u80 80) u92 92),Z2085,(R u45 Z3108 45),(R (R Z5516 u48 48) u112 112)⟩,⟨(R (R Z1041 u88 88) u92 92),(R u45 Z2337 45),Z3510,(R (R Z5866 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7704 u64 64) u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1424 32),(R Z2757 u22 22),Z3875⟩,⟨(R u79 Z343 79),Z1858,Z2963,(R (R (R Z4896 u8 8) u48 48) u112 112)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2178,(R Z3206 u94 94),(R Z5605 u93 93)⟩,⟨Z1150,(R u113 Z2516 113),Z3574,(R (R Z6828 u64 64) u88 88)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 (R u14 Z1531 14) 32),Z2796,(R (R (R Z4101 u12 12) u48 48) u112 112)⟩,⟨(R u65 Z446 65),Z1962,Z2991,(R (R (R Z5042 u12 12) u48 48) u112 112)⟩,⟨Z936,(R u107 Z2230 107),(R Z3258 u111 111),(R (R Z5698 u48 48) u112 112)⟩,⟨(R u32 Z1206 32),(R u113 Z2604 113),Z3652,(R Z7235 u88 88)⟩⟩,⟨⟨Z187,Z1616,Z2836,(R (R (R Z4535 u48 48) u93 93) u112 112)⟩,⟨(R Z507 u78 78),Z2022,(R u107 Z3044 107),(R (R Z5410 u48 48) u112 112)⟩,⟨Z990,(R u45 Z2301 45),Z3326,(R (R Z5810 u48 48) u112 112)⟩,⟨(R (R Z1302 u81 81) u93 93),Z2659,Z3710,(R (R Z7511 u64 64) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7653 u88 88) u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1403,(R u49 Z2687 49),Z3842⟩,⟨(R Z298 u78 78),Z1779,(R u113 Z2928 113),(R (R Z4815 u8 8) u93 93)⟩,⟨(R (R Z616 u80 80) u92 92),(R Z2096 u112 112),(R u45 Z3124 45),(R Z5539 u93 93)⟩,⟨(R Z1065 u22 22),(R u109 Z2361 109),Z3521,Z6157⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7733 u92 92) u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1471,Z2769,Z3879⟩,⟨Z380,Z1886,Z2973,(R (R (R Z4974 u12 12) u48 48) u112 112)⟩,⟨(R (R u79 Z776 79) u111 111),Z2205,(R Z3210 u94 94),(R (R Z5633 u48 48) u112 112)⟩,⟨Z1155,(R u49 Z2524 49),Z3589,(R Z6979 u88 88)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z1572,Z2815,(R (R (R Z4349 u22 22) u48 48) u112 112)⟩,⟨(R u14 Z476 14),Z1969,Z2998,(R (R (R Z5050 u12 12) u48 48) u112 112)⟩,⟨Z967,(R (R u107 Z2241 107) u111 111),(R Z3263 u111 111),(R (R (R Z5720 u48 48) u93 93) u112 112)⟩,⟨Z1254,(R u113 Z2616 113),Z3672,(R Z7410 u64 64)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 (R u16 Z1628 16) 32),(R Z2864 u64 64),(R (R Z4656 u48 48) u112 112)⟩,⟨Z512,(R Z2046 u111 111),(R Z3075 u64 64),(R Z5440 u22 22)⟩,⟨Z1000,(R u109 Z2315 109),Z3357,(R (R Z5831 u48 48) u112 112)⟩,⟨Z1311,Z2664,Z3719,(R Z7523 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7662 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1409 u92 92),(R u113 Z2708 113),Z3859⟩,⟨Z329,(R u43 Z1789 43),Z2949,(R (R (R Z4844 u8 8) u48 48) u112 112)⟩,⟨(R u109 (R u79 Z657 79) 109),(R u109 (R u107 Z2129 107) 109),(R u109 Z3139 109),(R (R Z5572 u48 48) u112 112)⟩,⟨(R (R Z1142 u88 88) u94 94),(R u49 Z2505 49),Z3545,(R Z6470 u88 88)⟩⟩,⟨⟨⟨Z113,(R (R Z7795 u64 64) u94 94),Z113,Z113⟩,Z1489,Z2775,Z3883⟩,⟨(R (R Z403 u80 80) u88 88),Z1890,Z2982,(R (R (R Z4997 u12 12) u48 48) u112 112)⟩,⟨Z883,(R u43 Z2218 43),(R Z3236 u64 64),(R (R Z5645 u48 48) u112 112)⟩,⟨Z1164,(R u113 Z2551 113),Z3596,(R (R Z7109 u88 88) u94 94)⟩⟩,⟨⟨Z175,(R u32 Z1577 32),Z2823,(R (R Z4404 u48 48) u112 112)⟩,⟨Z488,Z1993,(R u43 Z3009 43),(R (R Z5358 u48 48) u112 112)⟩,⟨Z979,(R u43 Z2250 43),Z3301,(R (R (R Z5743 u48 48) u93 93) u112 112)⟩,⟨Z1266,Z2633,Z3680,(R Z7489 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 (R u16 Z1639 16) 32),Z2868,(R (R Z4693 u48 48) u112 112)⟩,⟨(R u107 (R u79 Z545 79) 107),Z2050,Z3092,(R (R (R Z5476 u22 22) u48 48) u112 112)⟩,⟨Z1006,(R u109 Z2324 109),Z3451,(R (R Z5846 u48 48) u112 112)⟩,⟨Z1343,Z2669,Z3756,(R Z7531 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7634 u88 88) u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1359 u92 92) u94 94),Z2674,Z3774⟩,⟨Z276,(R u113 (R u65 Z1723 65) 113),Z2880,(R (R Z4700 u48 48) u112 112)⟩,⟨(R u107 (R u79 Z557 79) 107),Z2079,(R Z3103 u92 92),(R (R (R Z5500 u22 22) u48 48) u112 112)⟩,⟨Z1025,(R u45 Z2334 45),Z3458,(R (R Z5863 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7689 u92 92),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1418 32),Z2734,Z3868⟩,⟨(R u79 Z335 79),(R u107 Z1828 107),Z2960,(R (R (R Z4889 u8 8) u48 48) u112 112)⟩,⟨(R u14 Z696 14),Z2171,(R Z3182 u64 64),(R Z5587 u93 93)⟩,⟨(R (R Z1147 u88 88) u94 94),(R u113 Z2511 113),Z3569,Z6779⟩⟩,⟨⟨(R u65 Z126 65),(R u14 Z1525 14),Z2780,(R (R (R Z4029 u8 8) u48 48) u112 112)⟩,⟨Z429,(R u109 Z1931 109),Z2987,(R (R (R Z5024 u12 12) u48 48) u112 112)⟩,⟨Z926,(R u107 Z2226 107),Z3246,(R (R Z5682 u48 48) u112 112)⟩,⟨Z1190,(R u49 Z2576 49),Z3618,(R (R Z7229 u88 88) u94 94)⟩⟩,⟨⟨Z184,Z1587,Z2833,(R (R Z4495 u48 48) u112 112)⟩,⟨Z501,Z2018,(R u107 Z3035 107),(R (R Z5403 u48 48) u112 112)⟩,⟨(R Z986 u81 81),(R u107 Z2277 107),Z3321,(R (R Z5807 u48 48) u112 112)⟩,⟨Z1284,Z2646,Z3688,(R Z7504 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7649 u88 88) u92 92),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1383,Z2679,Z3829⟩,⟨Z289,Z1770,(R Z2891 u88 88),(R (R (R Z4794 u8 8) u48 48) u112 112)⟩,⟨(R Z613 u80 80),Z2088,(R u45 Z3115 45),(R (R Z5527 u48 48) u112 112)⟩,⟨Z1042,(R u45 (R u14 Z2338 14) 45),Z3512,(R (R Z5867 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7717 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z1426 32),Z2762,Z3876⟩,⟨(R u79 Z344 79),Z1862,Z2965,(R (R (R Z4897 u8 8) u48 48) u112 112)⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),Z2202,(R Z3207 u94 94),(R Z5606 u93 93)⟩,⟨Z1151,(R u113 Z2518 113),Z3575,(R Z6838 u64 64)⟩⟩,⟨⟨Z139,(R u32 Z1532 32),Z2797,(R (R (R Z4103 u12 12) u48 48) u112 112)⟩,⟨(R u65 Z449 65),Z1964,Z2994,(R (R (R Z5047 u12 12) u48 48) u112 112)⟩,⟨Z941,(R u107 Z2238 107),(R Z3260 u111 111),(R (R Z5699 u48 48) u112 112)⟩,⟨(R u32 Z1210 32),(R u113 Z2605 113),Z3653,(R (R Z7237 u64 64) u88 88)⟩⟩,⟨⟨Z191,(R u79 Z1617 79),Z2840,(R (R (R Z4536 u48 48) u93 93) u112 112)⟩,⟨(R Z508 u78 78),Z2041,Z3052,(R (R Z5411 u48 48) u112 112)⟩,⟨Z991,(R u45 Z2309 45),Z3328,(R (R Z5823 u48 48) u112 112)⟩,⟨(R (R Z1305 u81 81) u93 93),Z2661,Z3712,(R Z7513 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7657 u88 88) u94 94),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1404,(R u49 Z2688 49),Z3848⟩,⟨Z300,Z1780,(R u113 Z2934 113),(R (R (R Z4821 u8 8) u48 48) u112 112)⟩,⟨(R (R Z617 u80 80) u92 92),(R Z2100 u112 112),(R u45 Z3125 45),(R (R Z5554 u48 48) u112 112)⟩,⟨(R (R Z1089 u81 81) u93 93),(R u109 Z2363 109),Z3525,(R (R Z6453 u88 88) u92 92)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7740 u64 64) u92 92) u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1484,Z2771,Z3880⟩,⟨Z386,Z1887,Z2975,(R (R Z4980 u12 12) u93 93)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2213 43),Z3211,(R (R Z5638 u48 48) u112 112)⟩,⟨Z1158,(R u49 Z2527 49),Z3591,(R (R Z6981 u64 64) u88 88)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),(R u32 Z1573 32),Z2818,(R (R (R Z4351 u22 22) u48 48) u112 112)⟩,⟨(R u14 Z477 14),Z1990,Z2999,(R (R (R Z5322 u22 22) u48 48) u112 112)⟩,⟨Z968,Z2242,Z3291,(R (R (R Z5727 u48 48) u93 93) u112 112)⟩,⟨Z1255,(R u113 Z2617 113),Z3674,(R (R Z7425 u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z226 65),(R u32 (R u16 Z1631 16) 32),(R Z2865 u64 64),(R (R Z4673 u48 48) u112 112)⟩,⟨(R u43 Z528 43),(R Z2047 u111 111),Z3076,(R (R (R Z5449 u22 22) u48 48) u112 112)⟩,⟨Z1001,(R u109 Z2316 109),Z3375,(R (R Z5838 u48 48) u112 112)⟩,⟨Z1328,Z2665,Z3733,(R Z7525 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7675 u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1410 u92 92),(R u113 Z2718 113),Z3860⟩,⟨(R u79 Z331 79),(R u43 Z1802 43),Z2952,(R (R (R (R Z4854 u8 8) u48 48) u93 93) u112 112)⟩,⟨(R u109 (R u79 Z659 79) 109),(R u109 (R u107 Z2139 107) 109),(R u109 Z3143 109),(R (R Z5577 u48 48) u112 112)⟩,⟨(R (R Z1143 u88 88) u94 94),(R u113 Z2506 113),Z3546,(R Z6529 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7796 u64 64) u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1490,Z2776,Z3884⟩,⟨(R (R Z404 u80 80) u88 88),(R u45 Z1892 45),Z2983,(R Z4999 u12 12)⟩,⟨(R Z904 u22 22),(R u43 Z2221 43),Z3237,(R (R Z5646 u48 48) u112 112)⟩,⟨Z1167,(R u113 Z2556 113),Z3614,(R Z7119 u94 94)⟩⟩,⟨⟨Z178,(R u32 Z1579 32),Z2827,(R (R Z4449 u48 48) u112 112)⟩,⟨Z489,Z1994,(R u43 Z3018 43),(R (R (R Z5368 u48 48) u93 93) u112 112)⟩,⟨Z980,(R u107 Z2270 107),(R (R Z3313 u96 96) u112 112),(R (R (R Z5744 u48 48) u93 93) u112 112)⟩,⟨Z1267,Z2636,Z3682,Z7493⟩⟩,⟨⟨(R u65 Z237 65),(R u32 (R u16 Z1642 16) 32),Z2869,(R (R Z4695 u48 48) u112 112)⟩,⟨(R u107 Z547 107),Z2052,Z3099,(R (R (R Z5483 u22 22) u48 48) u112 112)⟩,⟨Z1008,(R u109 Z2325 109),Z3452,(R (R Z5853 u48 48) u112 112)⟩,⟨(R (R Z1354 u92 92) u94 94),Z2670,Z3763,(R (R Z7538 u64 64) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16002 ok16002)
