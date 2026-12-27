import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s27041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 57349) (lf 57349)) (node (lf 10773348927599370608674) (lf 112162668904506) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 68723839311925) (lf 7231916388498450808846) (lf 68723839311925) (lf 68723839311925)) (lf 1876131)) (node (node (lf 110510650499207) (lf 3490135) (lf 110510650499207) (lf 110510650499207)) (node (lf 24741897609229) (lf 9371765743541136310324) (lf 24741897609229) (lf 24741897609229)) (node (lf 565315) (lf 9002803831672416895012) (lf 565315) (lf 565315)) (lf 1941613)) (node (node (lf 96217938911371) (lf 1638435) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458746027) (lf 7010393326728413020168) (lf 131404458746027) (lf 131404458746027)) (node (lf 112713566560397) (lf 8781713122063677227050) (lf 112713566560397) (lf 112713566560397)) (lf 2007157)) (node (node (lf 117110136283283) (lf 112160387203096) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464594523139899412) (lf 7674485122781442850828) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 729159) (lf 1071984262045827132) (lf 729159) (lf 729159)) (lf 140754468946156))) (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 113263388508236) (lf 12282355879) (lf 12282355879)) (node (lf 35738356146207) (lf 6567779561946705330196) (lf 35738356146207) (lf 35738356146207)) (lf 7315693637)) (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 9298113881832055013440) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172896167502018) (lf 9002866882067200196644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1135037413930598572)) (node (node (lf 26939175854093) (lf 918841538447507508) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477615) (lf 6272631650169745866760) (lf 4362477615) (lf 4362477615)) (node (lf 114912858300615) (lf 8560145030894435418160) (lf 114912858300615) (lf 114912858300615)) (lf 1135041812513849524)) (node (node (lf 10671562903) (lf 100066161770526) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544503480342) (lf 747674507984289804) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023575) (lf 9445804930211334963268) (lf 2023575) (lf 2023575)) (lf 140204310388927))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 1908901) (lf 900815593589293086) (lf 1908901) (lf 1908901)) (node (lf 106115691405487) (lf 7674647256766074994708) (lf 106115691405487) (lf 106115691405487)) (lf 7047274535)) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189349415) (lf 950356288330924052) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035271) (lf 1062940778772791334) (lf 128107132035271) (lf 128107132035271)) (lf 1076488969238724782)) (node (node (lf 44533509398537) (lf 112159850332176) (lf 44533509398537) (lf 44533509398537)) (node (lf 864788446912544912) (lf 7231916385199915925512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535523155985) (lf 9003074054247129382960) (lf 44535523155985) (lf 44535523155985)) (lf 1693423836555280472)) (node (node (lf 3959676955) (lf 113261241024556) (lf 3959676955) (lf 3959676955)) (node (lf 1581209) (lf 8781442889593360089100) (lf 1581209) (lf 1581209)) (lf 1007643) (lf 1056833))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (node (lf 129204361732267) (lf 7822257251347178405932) (lf 129204361732267) (lf 129204361732267)) (node (lf 9371810785588751548590) (lf 747687702123823140) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 15638241481)) (node (node (lf 43432789811215) (lf 13087408144) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 1153037514493132842) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214411) (lf 8707664936990316838954) (lf 13893214411) (lf 13893214411)) (lf 7315529777)) (node (node (lf 936845489248256140) (lf 6862972500923845558288) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 6863008549520194945170) (lf 8560145008904202862600) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728707) (lf 882809985133166652) (lf 1728707) (lf 1728707)) (lf 16846315707)) (node (node (lf 855771350710796430) (lf 105565196386356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138001528610987) (lf 8707908114877520871436) (lf 138001528610987) (lf 138001528610987)) (lf 17181638864) (lf 3227913)))) (node (node (node (node (lf 548871) (lf 3195173) (lf 548871) (lf 548871)) (node (lf 12148121765) (lf 139650460008506) (lf 12148121765) (lf 12148121765)) (node (lf 95509714830349899919687724) (lf 9445525677347623534606) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1892515)) (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964941) (lf 7600977391653600460852) (lf 59926403964941) (lf 59926403964941)) (node (lf 1613893) (lf 7674647265562168016932) (lf 1613893) (lf 1613893)) (lf 8389500973)) (node (node (lf 113810124955783) (lf 13691805772) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403384938639) (lf 8707493781512778776584) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 7674647272159237783600) (lf 130306155323533) (lf 130306155323533)) (lf 7852433461)) (node (node (lf 810731505810817156) (lf 139648178307096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16443154611) (lf 666609714691473420) (lf 16443154611) (lf 16443154611)) (node (lf 581655) (lf 1153051255569743932) (lf 581655) (lf 581655)) (lf 70927023726655))) (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 116562057658446) (lf 15503515783) (lf 15503515783)) (node (lf 34638576148511) (lf 9002749779680795328532) (lf 34638576148511) (lf 34638576148511)) (lf 6778560549)) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 950352988990685192) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670172895966150788) (lf 9002947946860493013028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1957999)) (node (node (lf 44531361898505) (lf 1144021520621748288) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477585) (lf 7231862342004387381256) (lf 4362477585) (lf 4362477585)) (node (lf 131405666967695) (lf 7674728336952530599984) (lf 131405666967695) (lf 131405666967695)) (lf 974963)) (node (node (lf 12282159251) (lf 112160789856286) (lf 12282159251) (lf 12282159251)) (node (lf 16577388723) (lf 7010528436916257636364) (lf 16577388723) (lf 16577388723)) (node (lf 5973385241) (lf 8781713142954398154832) (lf 5973385241) (lf 5973385241)) (lf 1153061708850118846))) (node (node (node (lf 11074117765) (lf 3277117) (lf 11074117765) (lf 11074117765)) (node (lf 15637815433) (lf 7084387480700872769566) (lf 15637815433) (lf 15637815433)) (node (lf 140200686117023) (lf 882786895388966932) (lf 140200686117023) (lf 140200686117023)) (lf 15638257863)) (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (node (lf 34637904994343) (lf 1062965521542905892) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455598217) (lf 9002947947960004640806) (lf 114912455598217) (lf 114912455598217)) (lf 8657952877)) (node (node (lf 97316511015053) (lf 139647641436176) (lf 97316511015053) (lf 97316511015053)) (node (lf 63225878454323) (lf 8781442887394336833544) (lf 63225878454323) (lf 63225878454323)) (node (lf 14027448525) (lf 855781789896507442) (lf 14027448525) (lf 14027448525)) (lf 8523849851)) (node (node (lf 12550627475) (lf 98967723868206) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399019) (lf 855760899175579660) (lf 34638710399019) (lf 34638710399019)) (lf 1728667) (lf 17249050817))) (node (node (node (lf 13355835527) (lf 3375437) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 7822230230848925761582) (lf 129205167055019) (lf 129205167055019)) (node (lf 35738356260913) (lf 7010528450110397169700) (lf 35738356260913) (lf 35738356260913)) (lf 7315742763)) (node (node (lf 81605370723237347941498886) (lf 10940039198) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 1098994319367241776) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 936842186350624810) (lf 1679437) (lf 1679437)) (lf 13577380159482921549904)) (node (node (lf 3422724115) (lf 7084387473004291375120) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 8781587002582412951560) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 1098982770468175932) (lf 64327672045589) (lf 64327672045589)) (lf 70926889492541)) (node (node (lf 4362280977) (lf 116560312827956) (lf 4362280977) (lf 4362280977)) (node (lf 1126004372998078634) (lf 6493920524759159963662) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 17181638864) (lf 3244301)))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 116561118134336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 1062927584633257998) (lf 1564735) (lf 1564735)) (lf 1990851)) (node (node (lf 13490004101) (lf 3228003) (lf 13490004101) (lf 13490004101)) (node (lf 33538393350157) (lf 1144024268729729078) (lf 33538393350157) (lf 33538393350157)) (node (lf 11953940565910645915652) (lf 882795691481989156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104127639757)) (node (node (lf 7600770206283894702214) (lf 14228676692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 6051171642093026263048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062963875027697804) (lf 936845484885508144) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 139104664576181)) (node (node (lf 954862087049461892) (lf 7084387477402337886232) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16443154597) (lf 738667308729532428) (lf 16443154597) (lf 16443154597)) (node (lf 1777863) (lf 8707908142365311565886) (lf 1777863) (lf 1777863)) (lf 115457138711701987074490430))) (node (node (node (lf 872488965) (lf 3195187) (lf 872488965) (lf 872488965)) (node (lf 15637815463) (lf 139652204838996) (lf 15637815463) (lf 15637815463)) (node (lf 69823216705567) (lf 6494019607249497178132) (lf 69823216705567) (lf 69823216705567)) (lf 16443613413)) (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 950349690724188172) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893181639) (lf 9003074047650059616292) (lf 13893181639) (lf 13893181639)) (lf 69826438094895)) (node (node (lf 1140957193) (lf 86871082516496) (lf 1140957193) (lf 1140957193)) (node (lf 97318524526737) (lf 7674593206973476683784) (lf 97318524526737) (lf 97318524526737)) (node (lf 131405532684431) (lf 8707800048277673082928) (lf 131405532684431) (lf 131405532684431)) (lf 17114783987)) (node (node (lf 1253401) (lf 139648580960286) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8781415867995595816972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 8781713156148537688168) (lf 14564368537) (lf 14564368537)) (lf 8658083965))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 1144024267119116318) (lf 32438747504683) (lf 32438747504683)) (node (lf 105015911243935) (lf 1098959680723976212) (lf 105015911243935) (lf 105015911243935)) (lf 16040911015)) (node (node (lf 774698310208405636) (lf 3408255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61027123601455) (lf 950357389318963242) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107668971721) (lf 792726996932493354) (lf 128107668971721) (lf 128107668971721)) (lf 7449944145)) (node (node (lf 114910844559503) (lf 9371657637358869921808) (lf 114910844559503) (lf 114910844559503)) (node (lf 100617462112403) (lf 8781451894593591590920) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448465) (lf 1098976173398392882) (lf 14027448465) (lf 14027448465)) (lf 8523833403)) (node (node (lf 4228112399) (lf 13423198254) (lf 4228112399) (lf 4228112399)) (node (lf 67624059232299) (lf 1062926485121630220) (lf 67624059232299) (lf 67624059232299)) (lf 137453047988378) (lf 3219847))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 7084387489496965791790) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 70922862567473) (lf 8781415881189735350308) (lf 70922862567473) (lf 70922862567473)) (lf 16846266603)) (node (node (lf 96216999387275) (lf 12215148598) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 134148203896892) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 1098971775351881770) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1990771)) (node (node (lf 12013723795) (lf 86871619387416) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299827) (lf 9003074032256896827400) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311307415701) (lf 1071964470836232252) (lf 119311307415701) (lf 119311307415701)) (lf 114852675792889672658288700)) (node (node (lf 352291) (lf 105565330604086) (lf 352291) (lf 352291)) (node (lf 9224227823600260169882) (lf 6494001589552452780046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 942183) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109418018) (lf 13826064462) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 69823350956091) (lf 8707908115977032499214) (lf 69823350956091) (lf 69823350956091)) (lf 7315726437)) (node (node (lf 13490135177) (lf 3285391) (lf 13490135177) (lf 13490135177)) (node (lf 59927477723173) (lf 9371810782835944980538) (lf 59927477723173) (lf 59927477723173)) (node (lf 125908377215173) (lf 1071946878650122276) (lf 125908377215173) (lf 125908377215173)) (lf 139104127590573)) (node (node (lf 7600842271574514024582) (lf 17047249022) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450033) (lf 7010402333927667777544) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 1098975073886765104) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104664330421)) (node (node (lf 3691192343) (lf 1144024266716463128) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 8560027917512914272268) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 9002947964452679057476) (lf 2023635) (lf 2023635)) (lf 141304358953199))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 1450149) (lf 6641611579735509680158) (lf 1450149) (lf 1450149)) (node (lf 69823216607263) (lf 7674638249566820237332) (lf 69823216607263) (lf 69823216607263)) (lf 16443547813)) (node (node (lf 42334217674763) (lf 3539321) (lf 42334217674763) (lf 42334217674763)) (node (lf 1062946280693907596) (lf 1062965519932293132) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893165191) (lf 9002776811174164250662) (lf 13893165191) (lf 13893165191)) (lf 140203773452463)) (node (node (lf 5435957261) (lf 100065222246416) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 8707628889501600137224) (lf 12953460909) (lf 12953460909)) (node (lf 1071971074416623758) (lf 8781695110963702595632) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16577781943)) (node (node (lf 10268876937) (lf 102266124582956) (lf 10268876937) (lf 10268876937)) (node (lf 1499289) (lf 7010555458514021908492) (lf 1499289) (lf 1499289)) (node (lf 761931) (lf 9445804952201567518828) (lf 761931) (lf 761931)) (lf 8658083905))) (node (node (node (lf 2617319431) (lf 3473729) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 9371729710346070769708) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200551833775) (lf 9003056024455457079316) (lf 140200551833775) (lf 140200551833775)) (lf 1908841)) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61027123585067) (lf 1044951123436044330) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262138234951729288) (lf 8707655929791062081578) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8657936489)) (node (node (lf 114910844559497) (lf 7600833256674315042832) (lf 114910844559497) (lf 114910844559497)) (node (lf 102816619585683) (lf 1062924286098374664) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027399313) (lf 9445588747533616136242) (lf 14027399313) (lf 14027399313)) (lf 16980598971)) (node (node (lf 87421510402190) (lf 138550143057966) (lf 87421510402190) (lf 87421510402190)) (node (lf 105015911276715) (lf 8560145011103226118156) (lf 105015911276715) (lf 105015911276715)) (lf 778319) (lf 3318163))) (node (node (node (lf 1188963496369373188) (lf 3375445) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538393350187) (lf 900819993112264756) (lf 33538393350187) (lf 33538393350187)) (node (lf 12953575601) (lf 7674638258362913259556) (lf 12953575601) (lf 12953575601)) (lf 16040943819)) (node (node (lf 113809185431687) (lf 12885426211) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015105904807) (lf 6051162634893771505672) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114897932) (lf 9445588743135569625130) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16443662515)) (node (node (lf 46732801155093) (lf 100065759117336) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661720085) (lf 6493893502061884063756) (lf 33538661720085) (lf 33538661720085)) (node (lf 972894631594852500) (lf 1071971067906097212) (lf 972894631594852500) (lf 972894631594852500)) (lf 141304224768237)) (node (node (lf 1400995) (lf 138550679928886) (lf 1400995) (lf 1400995)) (node (lf 33539064504365) (lf 8707628892800135020558) (lf 33539064504365) (lf 33539064504365)) (lf 1892581) (lf 3227925))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 113262180548666) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 68723839311917) (lf 7674638246268285353998) (lf 68723839311917) (lf 68723839311917)) (lf 1925351)) (node (node (lf 10268778631) (lf 3359067) (lf 10268778631) (lf 10268778631)) (node (lf 59926403964965) (lf 900825490670485556) (lf 59926403964965) (lf 59926403964965)) (node (lf 1614019) (lf 9445525689442251440164) (lf 1614019) (lf 1614019)) (lf 7315742797)) (node (node (lf 113810124955787) (lf 1638563) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384971407) (lf 7231754255613330292744) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 9445795908718429044778) (lf 130305886871693) (lf 130305886871693)) (lf 7852679253)) (node (node (lf 117108257235077) (lf 113259898847256) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363716799950764785684) (lf 8559928838321111941132) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 974937) (lf 1099005860212703292) (lf 974937) (lf 974937)) (lf 139105000128748))) (node (node (node (lf 1204363) (lf 3326251) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 116561923440716) (lf 11745419399) (lf 11745419399)) (node (lf 69823350956079) (lf 738671706776043540) (lf 69823350956079) (lf 69823350956079)) (lf 7315693605)) (node (node (lf 2885804043) (lf 3482023) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577771) (lf 9372081002112122585152) (lf 130304007577771) (lf 130304007577771)) (node (lf 7822338331541218279556) (lf 8781532974780047196196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1067481769849749676)) (node (node (lf 44531361898509) (lf 109964049014848) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719377) (lf 6493992579054663139336) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967755) (lf 8707718983484380266544) (lf 131405666967755) (lf 131405666967755)) (lf 1103514964915290292)) (node (node (lf 10268893319) (lf 102265185058846) (lf 10268893319) (lf 10268893319)) (node (lf 12819292339) (lf 6494019602851450667020) (lf 12819292339) (lf 12819292339)) (node (lf 1108004269683425430) (lf 8707908152260916215888) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1153061709118619886))) (node (node (node (lf 10000343173) (lf 3440955) (lf 10000343173) (lf 10000343173)) (node (lf 15637717129) (lf 6863008537417445982238) (lf 15637717129) (lf 15637717129)) (node (lf 106115691405471) (lf 9002812830075578630164) (lf 106115691405471) (lf 106115691405471)) (lf 7449927719)) (node (node (lf 9887797121270329483268) (lf 3416479) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34637904994347) (lf 950352990869733412) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912455614601) (lf 1071947978161750054) (lf 114912455614601) (lf 114912455614601)) (lf 1144045712696787118)) (node (node (lf 5436219409) (lf 113259361976336) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 7674638242969750470664) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 9445795912016963928112) (lf 5436465169) (lf 5436465169)) (lf 1693423836555182168)) (node (node (lf 10671579283) (lf 116559775957036) (lf 10671579283) (lf 10671579283)) (node (lf 105565331554456) (lf 9002803818478277361676) (lf 105565331554456) (lf 105565331554456)) (lf 104576584825608356753915930) (lf 17249067261))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 7527136367765052981292) (lf 102815948431499) (lf 102815948431499)) (node (lf 9371810785588751548574) (lf 6494019616045590200356) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 128108541542600)) (node (node (lf 43433863553039) (lf 774698305241579536) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 116010288382000) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 9445534699940041080874) (lf 13758980235) (lf 13758980235)) (lf 8657903665)) (node (node (lf 936845489248256136) (lf 6862999522521609830416) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8929061901273753084066) (lf 7674728314962298044424) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990867) (lf 1044939574134423612) (lf 1990867) (lf 1990867)) (lf 16846250171)) (node (node (lf 2080579601) (lf 13423247412) (lf 2080579601) (lf 2080579601)) (node (lf 102816351084699) (lf 9003056020057410568204) (lf 102816351084699) (lf 102816351084699)) (lf 1769680) (lf 3293449)))) (node (node (node (node (lf 155659) (lf 3227941) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 13423345728) (lf 11611185285) (lf 11611185285)) (node (lf 11658900736126696767532) (lf 882783596854083598) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 1990891)) (node (node (lf 9731907717) (lf 3514795) (lf 9731907717) (lf 9731907717)) (node (lf 33538393350181) (lf 7084387493895012302902) (lf 33538393350181) (lf 33538393350181)) (node (lf 55531042086981) (lf 9002812838871671652388) (lf 55531042086981) (lf 55531042086981)) (lf 7315497005)) (node (node (lf 113811198697607) (lf 13825761358) (lf 113811198697607) (lf 113811198697607)) (node (lf 131404458745999) (lf 8781280757807751200776) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886822541) (lf 9002812845468741419056) (lf 130305886822541) (lf 130305886822541)) (lf 68727329169461)) (node (node (lf 954846693886673028) (lf 7084261376612771282968) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322573477) (lf 6272631652368769122316) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 1099009158747635772) (lf 974871) (lf 974871)) (lf 115457138711704186634747998))) (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 138552290541646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705591) (lf 9445471637450629873684) (lf 69823216705591) (lf 69823216705591)) (lf 15906709733)) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 936823494854443016) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630279) (lf 8707908128071660404772) (lf 1630279) (lf 1630279)) (lf 8523735119)) (node (node (lf 3288473615) (lf 138551888470140) (lf 3288473615) (lf 3288473615)) (node (lf 11215908654132681342992) (lf 7674584199774221926408) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131405532717255) (lf 8707746005082144538672) (lf 131405532717255) (lf 131405532717255)) (lf 1040503)) (node (node (lf 10671546503) (lf 113260301500446) (lf 10671546503) (lf 10671546503)) (node (lf 12819292327) (lf 7674611223571009454092) (lf 12819292327) (lf 12819292327)) (node (lf 729113) (lf 9003074071839315427408) (lf 729113) (lf 729113)) (lf 1148555360443678910))) (node (node (node (lf 13221601413) (lf 3162431) (lf 13221601413) (lf 13221601413)) (node (lf 1908873) (lf 9371783745845017919518) (lf 1908873) (lf 1908873)) (node (lf 105015911309487) (lf 936830091722719252) (lf 105015911309487) (lf 105015911309487)) (lf 15638257831)) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941189316623) (lf 1071972720797663268) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906181) (lf 9003056034351061729318) (lf 128107668906181) (lf 128107668906181)) (lf 7449976913)) (node (node (lf 114908697059469) (lf 6346391609265000529936) (lf 114908697059469) (lf 114908697059469)) (node (lf 63225878470707) (lf 9002803816279254106120) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858316945) (lf 936846584397135922) (lf 114912858316945) (lf 114912858316945)) (lf 8389615731)) (node (node (lf 12550627467) (lf 100067235512366) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 882782497342455820) (lf 33539064487979) (lf 33539064487979)) (lf 2056395) (lf 141304291885248))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 9297969756748374245422) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4362592317) (lf 7674611236765148987428) (lf 4362592317) (lf 4362592317)) (lf 7449960491)) (node (node (lf 81605370723245044590043142) (lf 13087522846) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403519221931) (lf 116010422599730) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162629) (lf 1044928579018129450) (lf 59928820162629) (lf 59928820162629)) (lf 13577380159482921353264)) (node (node (lf 10134659219) (lf 9371783738148436525072) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 9002947931467330224136) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1153025966801928252) (lf 64327135043605) (lf 64327135043605)) (lf 68727329366077)) (node (node (lf 158331687862288) (lf 138550545711156) (lf 158331687862288) (lf 158331687862288)) (node (lf 1126004372998078618) (lf 6272631653468280750094) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 843877) (lf 3260685)))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 138551351017536) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 1098956382189092878) (lf 35738356244535) (lf 35738356244535)) (lf 1990819)) (node (node (lf 10268844169) (lf 3260771) (lf 10268844169) (lf 10268844169)) (node (lf 59927477755949) (lf 9371900852629469298742) (lf 59927477755949) (lf 59927477755949)) (node (lf 97926681115943859833552900) (lf 936838887815741476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104127639725)) (node (node (lf 7600842263877932630150) (lf 16912769148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 6493893499862860808200) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062963875027648652) (lf 1044931877553012784) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 134706483601589)) (node (node (lf 954862087250813060) (lf 9371810764144247308312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16443154581) (lf 7010501415318493364236) (lf 16443154581) (lf 16443154581)) (node (lf 2023641) (lf 8781695118660283990078) (lf 2023641) (lf 2023641)) (lf 115457101795695841518534718))) (node (node (node (lf 2483101701) (lf 3227955) (lf 2483101701) (lf 2483101701)) (node (lf 1368201) (lf 139654889193596) (lf 1368201) (lf 1368201)) (node (lf 34638307647519) (lf 765693304540315668) (lf 34638307647519) (lf 34638307647519)) (lf 15906676933)) (node (node (lf 11476885643) (lf 3424633) (lf 11476885643) (lf 11476885643)) (node (lf 792728653582860428) (lf 950352989259120652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15503794375) (lf 9445795905419894161444) (lf 15503794375) (lf 15503794375)) (lf 140203773485263)) (node (node (lf 26939175837705) (lf 94567664025616) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460911) (lf 6494019600652427411464) (lf 12953460911) (lf 12953460911)) (node (lf 1071971074416656582) (lf 8781587024572645507120) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16577880247)) (node (node (lf 1677893641) (lf 95669054717996) (lf 1677893641) (lf 1677893641)) (node (lf 1499317) (lf 9445498654650347634700) (lf 1499317) (lf 1499317)) (node (lf 1777865) (lf 9445795942803289505896) (lf 1777865) (lf 1777865)) (lf 70927023841345))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 6641611587432091074604) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200551866543) (lf 1153002877057728532) (lf 140200551866543) (lf 140200551866543)) (lf 16577781927)) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770743847) (lf 116009885728810) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443769540) (lf 7010555475006696325162) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449944113)) (node (node (lf 97316510998665) (lf 6641602564839673528336) (lf 97316510998665) (lf 97316510998665)) (node (lf 133602945179827) (lf 9002812823478508863496) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027432137) (lf 1153019369732145202) (lf 14027432137) (lf 14027432137)) (lf 17114833147)) (node (node (lf 86441664369572064459407374) (lf 112161863598126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576115755) (lf 1071933684510588940) (lf 34638576115755) (lf 34638576115755)) (lf 6241820749) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 3408207) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 900825490267832366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8657575997) (lf 9445498667844487168036) (lf 8657575997) (lf 8657575997)) (lf 15906726091)) (node (node (lf 113809185431691) (lf 13087719478) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015240155279) (lf 140751649374268) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827885064449117683724) (lf 1153014971685634090) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7852679219)) (node (node (lf 12013756563) (lf 94568200896536) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 5460875833932270125068) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 1098986069003108412) (lf 134704738771093) (lf 134704738771093)) (lf 114852675792889672121417788)) (node (node (lf 417827) (lf 13423263798) (lf 417827) (lf 417827)) (node (lf 35738222026805) (lf 747675607495917582) (lf 35738222026805) (lf 35738222026805)) (lf 942187) (lf 3293455)))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 14228717652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738356211759) (lf 9445795893325266255886) (lf 35738356211759) (lf 35738356211759)) (lf 7852597349)) (node (node (lf 7379382255801213173892) (lf 3375473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 1144024268998164538) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111478853765) (lf 1098968476816998436) (lf 117111478853765) (lf 117111478853765)) (lf 130307497500845)) (node (node (lf 1187857) (lf 918828892922937388) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 7674485120582419595272) (lf 35737416622125) (lf 35737416622125)) (node (lf 100948774286038799349235726) (lf 1153018270220517424) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 134705544077493)) (node (node (lf 3691241495) (lf 94568603549726) (lf 3691241495) (lf 3691241495)) (node (lf 34638307680295) (lf 8707601870102859120652) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728663) (lf 9003056050843736145988) (lf 1728663) (lf 1728663)) (lf 141304358953151))) (node (node (node (lf 2483200005) (lf 3408183) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 6715398556030482104350) (lf 11879620745) (lf 11879620745)) (node (lf 96111964126363120197550110) (lf 9002803822876323872788) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15369543845)) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 1071972719187050508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8486430125394151096454) (lf 7674638259462424887334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203773255855)) (node (node (lf 44533509398541) (lf 102264245534736) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879686289) (lf 6567833598545164107784) (lf 11879686289) (lf 11879686289)) (node (lf 1071970524325265550) (lf 9003056039848619868208) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1144050111280365750)) (node (node (lf 14563877013) (lf 105564659515436) (lf 14563877013) (lf 14563877013)) (node (lf 1581237) (lf 7674638245168773726220) (lf 1581237) (lf 1581237)) (node (lf 1007709) (lf 9445831973799331790956) (lf 1007709) (lf 1007709)) (lf 1056893))) (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532267569981440010) (lf 7084360466799689891884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200551833759) (lf 9003074038853966594068) (lf 140200551833759) (lf 140200551833759)) (lf 860263)) (node (node (lf 918828891648401540) (lf 9663963152) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026049810447) (lf 1062965521945559082) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443769480) (lf 8781442906086034505770) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315726417)) (node (node (lf 792713258540826760) (lf 9371720687753653223440) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 133603213631667) (lf 1071931485487333384) (lf 133603213631667) (lf 133603213631667)) (node (lf 941365585509941392) (lf 9003056040948131495986) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114816755)) (node (node (lf 104464276209814) (lf 139649654702126) (lf 104464276209814) (lf 104464276209814)) (node (lf 105015911276699) (lf 8707718963693170966540) (lf 105015911276699) (lf 105015911276699)) (lf 1040479) (lf 3350935))) (node (node (node (lf 1188963496839159814) (lf 3391829) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 26941055131661) (lf 7527091336166825705524) (lf 26941055131661) (lf 26941055131661)) (node (lf 17248559295) (lf 8560081973902582349860) (lf 17248559295) (lf 17248559295)) (lf 16040943787)) (node (node (lf 96217938927759) (lf 12886237248) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218744414351) (lf 6272523563778688778248) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 8707800044979138199594) (lf 130306155323595) (lf 130306155323595)) (lf 16577880243)) (node (node (lf 10182836929063844724740) (lf 102264782405656) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325524299813) (lf 6567680478356856487948) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098997070630109332) (lf 1098992666072973372) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 139105067245805)) (node (node (lf 1466531) (lf 139650191573046) (lf 1466531) (lf 1466531)) (node (lf 68723570860085) (lf 6567833601843698991118) (lf 68723570860085) (lf 68723570860085)) (lf 1925349) (lf 3277077))))) (node (node (node (node (node (lf 90119) (lf 3244321) (lf 90119) (lf 90119)) (node (lf 10773348927598900822020) (lf 116560715481146) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 68723570810925) (lf 8707655914397899292686) (lf 68723570810925) (lf 68723570810925)) (lf 1990887)) (node (node (lf 110511187370119) (lf 3391835) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538124898317) (lf 7822284277342989189172) (lf 33538124898317) (lf 33538124898317)) (node (lf 1630403) (lf 801730897652367396) (lf 1630403) (lf 1630403)) (lf 8389501029)) (node (node (lf 113811198697611) (lf 1638467) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105872015) (lf 7674476113383164837896) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 9003083058147849257002) (lf 130306155323589) (lf 130306155323589)) (lf 8389566549)) (node (node (lf 117110136316053) (lf 116558433779736) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170917) (lf 8707502790911056789516) (lf 12148170917) (lf 12148170917)) (node (lf 729111) (lf 1153049056546455612) (lf 729111) (lf 729111)) (lf 140754468897004))) (node (node (node (lf 1335435) (lf 3359023) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 138552156323916) (lf 15503581351) (lf 15503581351)) (node (lf 69823350956063) (lf 7674584206371291693076) (lf 69823350956063) (lf 69823350956063)) (lf 7852564549)) (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 927853686846767180) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412634141899923931268) (lf 8707800041680603316260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1135037413930401964)) (node (node (lf 1140973577) (lf 954870336271843392) (lf 1140973577) (lf 1140973577)) (node (lf 4362477613) (lf 6567779555349635563528) (lf 4362477613) (lf 4362477613)) (node (lf 114912858300559) (lf 8781505959779352690736) (lf 114912858300559) (lf 114912858300559)) (lf 9298262528114529304756)) (node (node (lf 12282175639) (lf 105563719991326) (lf 12282175639) (lf 12282175639)) (node (lf 12282388647) (lf 6567806579146423091212) (lf 12282388647) (lf 12282388647)) (node (lf 1777753) (lf 8781695128555888640080) (lf 1777753) (lf 1777753)) (lf 1153061709118619838))) (node (node (node (lf 13221568645) (lf 3178813) (lf 13221568645) (lf 13221568645)) (node (lf 1450121) (lf 7084369466302363254814) (lf 1450121) (lf 1450121)) (node (lf 140200686117051) (lf 9445534687845413175316) (lf 140200686117051) (lf 140200686117051)) (lf 16040927463)) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189349391) (lf 950356289404665892) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311039013061) (lf 1098969576328626214) (lf 119311039013061) (lf 119311039013061)) (lf 1144045712428351662)) (node (node (lf 82209907429028706310520840) (lf 116557896908816) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 32439284441139) (lf 8560081958509419560968) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 9003083061446384140336) (lf 5436448785) (lf 5436448785)) (lf 1693423836420964440)) (node (node (lf 10671579275) (lf 138550008840236) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 801717703512834060) (lf 1531963) (lf 1531963)) (lf 1728715) (lf 141304359002305))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 129205167038635) (lf 6862999539014284247086) (lf 129205167038635) (lf 129205167038635)) (node (lf 9371810785588483047582) (lf 6567806592340562624548) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1925227)) (node (node (lf 43433863667727) (lf 10939990040) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510375) (lf 950367285326413872) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893197963) (lf 855777391849996330) (lf 13893197963) (lf 13893197963)) (lf 7047094321)) (node (node (lf 936845489248239752) (lf 7600869285471334072336) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8929043885775664726162) (lf 8560226073697495678984) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728659) (lf 1062953972912341052) (lf 1728659) (lf 1728659)) (lf 2072701)) (node (node (lf 4362330137) (lf 112162266251316) (lf 4362330137) (lf 4362330137)) (node (lf 138001260109995) (lf 8781713105571002810380) (lf 138001260109995) (lf 138001260109995)) (lf 2097368) (lf 3326217)))) (node (node (node (node (lf 548875) (lf 3260709) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 112163071557696) (lf 15369347237) (lf 15369347237)) (node (lf 11658900734477227950124) (lf 936826793187835918) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 1925315)) (node (node (lf 10268778629) (lf 3162467) (lf 10268778629) (lf 10268778629)) (node (lf 26941055082509) (lf 9371783759039157452854) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734412128261) (lf 9445534696641506197540) (lf 46734412128261) (lf 46734412128261)) (lf 68726792233005)) (node (node (lf 113811198828687) (lf 13826023502) (lf 113811198828687) (lf 113811198828687)) (node (lf 7010555477762724118670) (lf 9002641686692668473352) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062963875027697860) (lf 855780690384879664) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 112434676543674628493180980)) (node (node (lf 954862087250813074) (lf 7600869289869380583448) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573461) (lf 6493992581253686394892) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 1153052355081388092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 115457138711704186634616894))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368229) (lf 139651802185806) (lf 1368229) (lf 1368229)) (node (lf 34638576082975) (lf 747678906030800916) (lf 34638576082975) (lf 34638576082975)) (lf 16443580645)) (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 950373879711924232) (lf 130304007577765) (lf 130304007577765)) (node (lf 6912860231) (lf 9003056033251550101540) (lf 6912860231) (lf 6912860231)) (lf 8523735087)) (node (node (lf 5435957263) (lf 1144052856904466556) (lf 5435957263) (lf 5435957263)) (node (lf 11879702701) (lf 8707601867903835865096) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 9002893910262034235440) (lf 113813078204559) (lf 113813078204559)) (lf 974903)) (node (node (lf 12282224791) (lf 116558836432926) (lf 12282224791) (lf 12282224791)) (node (lf 12819292311) (lf 8560054939110678544396) (lf 12819292311) (lf 12819292311)) (node (lf 1777877) (lf 9445795929609149972560) (lf 1777877) (lf 1777877)) (lf 2105473))) (node (node (node (lf 11074183301) (lf 3211583) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881714614408) (lf 900825489194090526) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 105015911309471) (lf 1044916484390223892) (lf 105015911309471) (lf 105015911309471)) (lf 16577847527)) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060967) (lf 950352991003951142) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502109321) (lf 9445795906519405789222) (lf 119310502109321) (lf 119310502109321)) (lf 7449976881)) (node (node (lf 97316511015049) (lf 6862900443329807499280) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031319405306755432466) (lf 801715504489578504) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14027448521) (lf 1044932977064640562) (lf 14027448521) (lf 14027448521)) (lf 8389615723)) (node (node (lf 837756402512576650) (lf 102266258800686) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064487963) (lf 936825693676208140) (lf 33539064487963) (lf 33539064487963)) (lf 1663131) (lf 3187075))) (node (node (node (lf 13356032135) (lf 3440973) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 6863008546213539004462) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 4362592305) (lf 8560054952304818077732) (lf 4362592305) (lf 4362592305)) (lf 7181262891)) (node (node (lf 81605370723245044522893318) (lf 12080930868) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155303) (lf 127557509644348) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 1062942977796046890) (lf 44535388872717) (lf 44535388872717)) (lf 13577380159482652917808)) (node (node (lf 10403094675) (lf 9298023783451228373008) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834789) (lf 9445669789237164769288) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400632900) (lf 1044942872669356092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 114852675792889672658419804)) (node (node (lf 303139) (lf 139650057355316) (lf 303139) (lf 303139)) (node (lf 1126004372998013082) (lf 738668408241160206) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 876645) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 30239724199943) (lf 139650862661696) (lf 30239724199943) (lf 30239724199943)) (node (lf 35738356244527) (lf 8781505941087655018510) (lf 35738356244527) (lf 35738356244527)) (lf 8929278100447367282850)) (node (node (lf 110511187435657) (lf 3342691) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 7600923351756606799930) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111747322053) (lf 1044925280483246116) (lf 117111747322053) (lf 117111747322053)) (lf 130307900154029)) (node (node (lf 7600842271574581174410) (lf 16913031292) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781505959783715618958) (lf 6567680476157833232392) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 1062946276330930224) (lf 1695823) (lf 1695823)) (lf 139104664461525)) (node (node (lf 1237015) (lf 918844285347528728) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 7231862344203410636812) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 8781713133058793504830) (lf 1777815) (lf 1777815)) (lf 141304358985967))) (node (node (node (lf 4630585349) (lf 3277107) (lf 4630585349) (lf 4630585349)) (node (lf 1908903) (lf 6420241643651337650206) (lf 1908903) (lf 1908903)) (node (lf 69823216672815) (lf 792714902304587796) (lf 69823216672815) (lf 69823216672815)) (lf 15906676901)) (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 1062946280693907620) (lf 950356287794053132) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13490512007) (lf 9445831934216913190948) (lf 13490512007) (lf 13490512007)) (lf 140203773485231)) (node (node (lf 44531361882121) (lf 95667175669776) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879702673) (lf 765686707470549000) (lf 11879702673) (lf 11879702673)) (node (lf 936862535504150670) (lf 9002947953457562779696) (lf 936862535504150670) (lf 936862535504150670)) (lf 17114783975)) (node (node (lf 10330573011789929414664) (lf 98967589650476) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581239) (lf 6567833600744187363340) (lf 1581239) (lf 1581239)) (node (lf 1777817) (lf 9003083092232709718120) (lf 1777817) (lf 1777817)) (lf 1056895))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 90068884532267570048622626) (lf 6862972516317008347180) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200551866527) (lf 7674728321559367811092) (lf 140200551866527) (lf 140200551866527)) (lf 15503777959)) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 25841409253391) (lf 950367284923760682) (lf 25841409253391) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 7674638261661448142890) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8657952817)) (node (node (lf 114908697043081) (lf 6715389541134645952528) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816485367955) (lf 936823494652952584) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912724066449) (lf 8707718984583891894322) (lf 114912724066449) (lf 114912724066449)) (lf 16980599027)) (node (node (lf 87421577519247) (lf 113261375242286) (lf 87421577519247) (lf 87421577519247)) (node (lf 94905178124558541550665754) (lf 1098955282677465100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8389369941) (lf 3260675))) (node (node (node (lf 9739988966106397196292) (lf 3457359) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 7527136368864564609070) (lf 1417261) (lf 1417261)) (node (lf 8657575985) (lf 792723698397610020) (lf 8657575985) (lf 8657575985)) (lf 15906726059)) (node (node (lf 87420906365063) (lf 12483584058) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458762415) (lf 1099008059235991647) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947084) (lf 8707718980185845383210) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577896691)) (node (node (lf 7748434236364146507923) (lf 95667712540696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 6051171644292049518604) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 1044949469739221052) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792886373586534460)) (node (node (lf 1351843) (lf 112162400469046) (lf 1351843) (lf 1351843)) (node (lf 35738222026797) (lf 6494019603950962294798) (lf 35738222026797) (lf 35738222026797)) (lf 876611) (lf 3375377)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 16913072252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356211743) (lf 6272631656766815633428) (lf 35738356211743) (lf 35738356211743)) (lf 7047258181)) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 59927477723149) (lf 927851487286640704) (lf 59927477723149) (lf 59927477723149)) (node (lf 125908377247941) (lf 1153011673150750756) (lf 125908377247941) (lf 125908377247941)) (lf 139104127393965)) (node (node (lf 9346855575561) (lf 810743594935025710) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719405) (lf 9002650693891923230728) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 7231979457584931782704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1135041812513980628)) (node (node (lf 3691175943) (lf 95668115193886) (lf 3691175943) (lf 3691175943)) (node (lf 11437512784544503578646) (lf 8781388846397831544844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023623) (lf 8781713136357328388164) (lf 2023623) (lf 2023623)) (lf 141304358887615))) (node (node (node (lf 4630683653) (lf 3424567) (lf 4630683653) (lf 4630683653)) (node (lf 15637815461) (lf 6862972508620426952734) (lf 15637815461) (lf 15637815461)) (node (lf 96114251527134608856891438) (lf 9445525680646158417940) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 1892455)) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062946280693858444) (lf 950352989393338382) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912455614661) (lf 9002803832771928522790) (lf 114912455614661) (lf 114912455614661)) (lf 1144045712696983758)) (node (node (lf 3288473609) (lf 105562780467216) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 792708305234821128) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 9445777897618454413360) (lf 1712209) (lf 1712209)) (lf 8658002025)) (node (node (lf 972861642219094152) (lf 13423181868) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953493657) (lf 8560081960708442816524) (lf 12953493657) (lf 12953493657)) (node (lf 761883) (lf 9445831974898843418734) (lf 761883) (lf 761883)) (lf 8658067521))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 102816082665643) (lf 7527082324569524437036) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551768223) (lf 9445804903823055896596) (lf 140200551768223) (lf 140200551768223)) (lf 860261)) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 1071972721200316458) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443753096) (lf 9002803834970951778346) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315726385)) (node (node (lf 936828446616682632) (lf 6641611572038928285712) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133602945163411) (lf 1098953083654209544) (lf 133602945163411) (lf 133602945163411)) (node (lf 696403) (lf 9003074055346641010738) (lf 696403) (lf 696403)) (lf 17114816747)) (node (node (lf 104464276209806) (lf 100067638165556) (lf 104464276209806) (lf 104464276209806)) (node (lf 138001528610995) (lf 8707800028486463782924) (lf 138001528610995) (lf 138001528610995)) (lf 778271) (lf 3514795))) (node (node (node (lf 1188963496839159812) (lf 3424597) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 59926672416811) (lf 7600878312461798129716) (lf 59926672416811) (lf 59926672416811)) (node (lf 17248559281) (lf 8707655926492527198244) (lf 17248559281) (lf 17248559281)) (lf 16846250155)) (node (node (lf 113810124972175) (lf 12885450816) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384971431) (lf 6493884492663606050824) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082829) (lf 9002947950159027896362) (lf 114912724082829) (lf 114912724082829)) (lf 16846315699)) (node (node (lf 10182981059645083369476) (lf 105563317338136) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64325524299797) (lf 639588116927201292) (lf 64325524299797) (lf 64325524299797)) (node (lf 9002984002601856041108) (lf 1153035862406725692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304224719085)) (node (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (node (lf 68723570860077) (lf 792711603769704462) (lf 68723570860077) (lf 68723570860077)) (lf 1990885) (lf 3293461))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 155655) (lf 155655)) (node (lf 88255274414894044026257412) (lf 138550948364346) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658630518499585720364) (lf 9002803819577788989454) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 1892547)) (node (node (lf 13490004103) (lf 3490139) (lf 13490004103) (lf 13490004103)) (node (lf 59927477723179) (lf 9298023803242437673012) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663171) (lf 7010564478907416199204) (lf 1663171) (lf 1663171)) (lf 8389501005)) (node (node (lf 96217938911367) (lf 1638595) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746023) (lf 8559919828922833928200) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 801737494722134064) (lf 114912724033677) (lf 114912724033677)) (lf 8389566517)) (node (node (lf 117110136283269) (lf 138548666662936) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170901) (lf 8781289767206029213708) (lf 12148170901) (lf 12148170901)) (node (lf 974919) (lf 1071986461069115452) (lf 974919) (lf 974919)) (lf 2089087))) (node (node (node (lf 1597579) (lf 3457327) (lf 1597579) (lf 1597579)) (node (lf 12282290311) (lf 139651667968076) (lf 12282290311) (lf 12282290311)) (node (lf 34638576148527) (lf 8560027921910960783380) (lf 34638576148527) (lf 34638576148527)) (lf 7852564517)) (node (node (lf 10403029131) (lf 3178869) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125925) (lf 1144026468960944204) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 8781587017975575740452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1135037413527748780)) (node (node (lf 26939175854089) (lf 1135014321366990912) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 738665109706276872) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 9002866888664269963312) (lf 114912858267791) (lf 114912858267791)) (lf 1135041811574325428)) (node (node (lf 10671546515) (lf 13423067166) (lf 10671546515) (lf 10671546515)) (node (lf 12282388631) (lf 765688906493804556) (lf 12282388631) (lf 12282388631)) (node (lf 729173) (lf 9003056057440805912656) (lf 729173) (lf 729173)) (lf 1153061709118554302))) (node (node (node (lf 10000375941) (lf 3244349) (lf 10000375941) (lf 10000375941)) (node (lf 1908913) (lf 9371765731446508404766) (lf 1908913) (lf 1908913)) (node (lf 106115691307167) (lf 855765297222090772) (lf 106115691307167) (lf 106115691307167)) (lf 16577798375)) (node (node (lf 112709673787531) (lf 3473789) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060971) (lf 116009483075620) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035269) (lf 1153012772662378534) (lf 128107132035269) (lf 128107132035269)) (lf 7449976937)) (node (node (lf 79724190736521) (lf 138548129792016) (lf 79724190736521) (lf 79724190736521)) (node (lf 63225610018867) (lf 8707655911099364409352) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912858317001) (lf 9445804919216218685488) (lf 114912858317001) (lf 114912858317001)) (lf 2056315)) (node (node (lf 12550660251) (lf 139649520484396) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399027) (lf 8781451896792614846476) (lf 34638710399027) (lf 34638710399027)) (lf 2056403) (lf 17249067201))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 7527082325669036064814) (lf 102816082649227) (lf 102816082649227)) (node (lf 1581121) (lf 765702100633337892) (lf 1581121) (lf 1581121)) (lf 7449976939)) (node (node (lf 81604190059559036492267526) (lf 13087473688) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155307) (lf 1062965522348212272) (lf 105015240155307) (lf 105015240155307)) (node (lf 8634004080183119200394) (lf 882798990016872490) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8657707057)) (node (node (lf 1204243) (lf 6863008529720864587792) (lf 1204243) (lf 1204243)) (node (lf 8929061900174174208146) (lf 8707800026287440527368) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1744981) (lf 1071961172301299772) (lf 1744981) (lf 1744981)) (lf 70926889558077)) (node (node (lf 4362330129) (lf 113261777895476) (lf 4362330129) (lf 4362330129)) (node (lf 855786745484361882) (lf 9445795892225754628108) (lf 855786745484361882) (lf 855786745484361882)) (lf 2097360) (lf 3178765)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 113262583201856) (lf 12148056197) (lf 12148056197)) (node (lf 11658900736126696718380) (lf 1044913185855340558) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 1925283)) (node (node (lf 110511187370117) (lf 3195235) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416805) (lf 9371810780636921724982) (lf 59926672416805) (lf 59926672416805)) (node (lf 11953940561512599404548) (lf 855774093315112996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 110016824868412175078228012)) (node (node (lf 6420178585566483398790) (lf 14228414548) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 5460875831733246869512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936861435992506508) (lf 882802288551755824) (lf 936861435992506508) (lf 936861435992506508)) (lf 139104664576213)) (node (node (lf 7822230218758660702340) (lf 7084369463003828371480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148056213) (lf 6567779557548658819084) (lf 12148056213) (lf 12148056213)) (node (lf 1777875) (lf 1153055653616320572) (lf 1777875) (lf 1777875)) (lf 115457138711704186097745982))) (node (node (node (lf 1089541) (lf 3162419) (lf 1089541) (lf 1089541)) (node (lf 1450151) (lf 138552693194836) (lf 1450151) (lf 1450151)) (node (lf 69823216705583) (lf 7674593213570546450452) (lf 69823216705583) (lf 69823216705583)) (lf 15638241477)) (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 936823495659749384) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181895) (lf 8781713118765142343716) (lf 5302181895) (lf 5302181895)) (lf 7449731119)) (node (node (lf 44533509398543) (lf 83572547584016) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751783085) (lf 9002749773083725561864) (lf 106114751783085) (lf 106114751783085)) (node (lf 131405532717199) (lf 8560226095687728234544) (lf 131405532717199) (lf 131405532717199)) (lf 8523800631)) (node (node (lf 12282159239) (lf 138549069316126) (lf 12282159239) (lf 12282159239)) (node (lf 16577454263) (lf 8707628891700623392780) (lf 16577454263) (lf 16577454263)) (node (lf 14564368585) (lf 9003083079038570184784) (lf 14564368585) (lf 14564368585)) (lf 8658083965))) (node (node (node (lf 13221666949) (lf 3244351) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 9371810767442782191646) (lf 1400875) (lf 1400875)) (node (lf 140200551866551) (lf 1062930883168141332) (lf 140200551866551) (lf 140200551866551)) (lf 16040911047)) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 34637904994319) (lf 950356289807319082) (lf 34637904994319) (lf 34637904994319)) (node (lf 128106595131529) (lf 9003083055948826001446) (lf 128106595131529) (lf 128106595131529)) (lf 8657952873)) (node (node (lf 114908697059465) (lf 7084261372214724771856) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619602099) (lf 7674647250169005228040) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858284177) (lf 1062947375842558002) (lf 114912858284177) (lf 114912858284177)) (lf 8389615675)) (node (node (lf 1302559) (lf 105564793733166) (lf 1302559) (lf 1302559)) (node (lf 33539064422427) (lf 1044912086343712780) (lf 33539064422427) (lf 33539064422427)) (lf 2056347) (lf 3195139))) (node (node (node (lf 7305658333200028598407) (lf 3490125) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 7084369475098456277038) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4362575921) (lf 8707628904894762926116) (lf 4362575921) (lf 4362575921)) (lf 16040960235)) (node (node (lf 87420906365067) (lf 13087703092) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524477583) (lf 129756532932668) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 1071950177185005610) (lf 59928551661581) (lf 59928551661581)) (lf 13577380158383141290032)) (node (node (lf 12013707411) (lf 9371810759746200797200) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 9003056017858387312648) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632852) (lf 1062957271447273532) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 114852675792889672658419772)) (node (node (lf 319523) (lf 102266795671606) (lf 319523) (lf 319523)) (node (lf 1126002723126591642) (lf 8707601871202370748430) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 876647) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 13691846732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738356244511) (lf 9002947934765865107470) (lf 35738356244511) (lf 35738356244511)) (lf 1876069)) (node (node (lf 13490069641) (lf 3244397) (lf 13490069641) (lf 13490069641)) (node (lf 33538124849165) (lf 7822284280641524072506) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713432342661) (lf 1062939679261163556) (lf 112713432342661) (lf 112713432342661)) (lf 139104127590605)) (node (node (lf 7600842271574581174406) (lf 17046986878) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959233624260750) (lf 639585917903945736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 1071953475719888944) (lf 61028331806735) (lf 61028331806735)) (lf 139104664461493)) (node (node (lf 2080579607) (lf 927851484602286104) (lf 2080579607) (lf 2080579607)) (node (lf 1098977826827436180) (lf 7674584201973245181964) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 9003083069142965534782) (lf 1728711) (lf 1728711)) (lf 141304358985919))) (node (node (node (lf 1409392645) (lf 3391797) (lf 1409392645) (lf 1409392645)) (node (lf 15637733513) (lf 9371720695450234617886) (lf 15637733513) (lf 15637733513)) (node (lf 69823216672799) (lf 7010555462912068419604) (lf 69823216672799) (lf 69823216672799)) (lf 16443547845)) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 116007872462860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15503843527) (lf 765703200144965670) (lf 15503843527) (lf 15503843527)) (lf 140203773452495)) (node (node (lf 3288473613) (lf 98965710602256) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783057) (lf 7674611221371986198536) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071971074416656526) (lf 8707908134668730171440) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17114783927)) (node (node (lf 10268893333) (lf 100067101294636) (lf 10268893333) (lf 10268893333)) (node (lf 12953510041) (lf 792710504258076684) (lf 12953510041) (lf 12953510041)) (node (lf 14564270233) (lf 9445804950002544263272) (lf 14564270233) (lf 14564270233)) (lf 8658083905))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 7527055302971760164908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 105015642808479) (lf 8560226080294565445652) (lf 105015642808479) (lf 105015642808479)) (lf 9076870068535266164902)) (node (node (lf 918828891648401546) (lf 3506559) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61026049810471) (lf 950373881993625642) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 8560081977201117233194) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449747505)) (node (node (lf 114910844559501) (lf 7527046280379342618640) (lf 114910844559501) (lf 114910844559501)) (node (lf 133603213615283) (lf 1044909887320457224) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027432081) (lf 9002866889763781591090) (lf 14027432081) (lf 14027432081)) (lf 16980599019)) (node (node (lf 105014032031887) (lf 116559910174766) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550600218) (lf 1152998479011217420) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8389369933) (lf 3285391))) (node (node (node (lf 1188959098322862084) (lf 3490127) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 1144024268192858158) (lf 26941055131685) (lf 26941055131685)) (node (lf 11806492703664705601584) (lf 7010555471708161441828) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16846282987)) (node (node (lf 96216999387271) (lf 13087752250) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221903) (lf 5239505895649074839560) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939107644646129676) (lf 9002866885365735079978) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16846332147)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 6272532573176966791180) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098997070630109380) (lf 1062963868517138492) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 141304224768245)) (node (node (lf 1368227) (lf 116560447045686) (lf 1368227) (lf 1368227)) (node (lf 68723839311931) (lf 765690006005432334) (lf 68723839311931) (lf 68723839311931)) (lf 106994141370981130044981282) (lf 3178773)))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 17047289982) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956087) (lf 6493992585651732906004) (lf 69823350956087) (lf 69823350956087)) (lf 7047258149)) (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 1144024269400817728) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111747289221) (lf 8707718976887310499876) (lf 117111747289221) (lf 117111747289221)) (lf 1135037413930598604)) (node (node (lf 1140973581) (lf 878300895061114926) (lf 1140973581) (lf 1140973581)) (node (lf 35737416622097) (lf 7674512142180183867400) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929432590) (lf 7674701315354766327856) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1135041812513980596)) (node (node (lf 10268893331) (lf 98966650126366) (lf 10268893331) (lf 10268893331)) (node (lf 11437512780695877238806) (lf 9445471633052583362572) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630359) (lf 9003074065242245660740) (lf 1630359) (lf 1630359)) (lf 140204578824383))) (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (node (lf 1351817) (lf 7084333437505344225310) (lf 1351817) (lf 1351817)) (node (lf 96114251527134608856825886) (lf 801722101559345172) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 7449944167)) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 950352989795991572) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 1044926379994873894) (lf 128106595147973) (lf 128106595147973)) (lf 1144045712696983726)) (node (node (lf 5435957257) (lf 13422952464) (lf 5435957257) (lf 5435957257)) (node (lf 12953460881) (lf 7010555456314998652936) (lf 12953460881) (lf 12953460881)) (node (lf 5436465229) (lf 8781713125362212110384) (lf 5436465229) (lf 5436465229)) (lf 1693423836555280488)) (node (node (lf 1269787) (lf 112161729380396) (lf 1269787) (lf 1269787)) (node (lf 1482905) (lf 8707655913298387664908) (lf 1482905) (lf 1482905)) (lf 1007691) (lf 8658067521))) (node (node (node (lf 2617434119) (lf 3178821) (lf 2617434119) (lf 2617434119)) (node (lf 96218878664843) (lf 9297969755648862617644) (lf 96218878664843) (lf 96218878664843)) (node (lf 7084410014100092207262) (lf 9445831925420820168724) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15638257865)) (node (node (lf 25840603766799) (lf 9664225296) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123585063) (lf 1098994318964588586) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302231115) (lf 801734196187250730) (lf 5302231115) (lf 5302231115)) (lf 8657936433)) (node (node (lf 7674638247921714299016) (lf 6715398548333900709904) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133603213598867) (lf 7674701293364533772296) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745107) (lf 9445831941913494585394) (lf 1745107) (lf 1745107)) (lf 17114816699)) (node (node (lf 104464276177038) (lf 102266661453876) (lf 104464276177038) (lf 104464276177038)) (node (lf 105015911211163) (lf 8781587004781436207116) (lf 105015911211163) (lf 105015911211163)) (lf 17248755921) (lf 3178761))) (node (node (node (lf 9731907719) (lf 3490133) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898341) (lf 9297978767246163886132) (lf 33538124898341) (lf 33538124898341)) (node (lf 140750441922736) (lf 8781442902787499622436) (lf 140750441922736) (lf 140750441922736)) (lf 15772246187)) (node (node (lf 113811198713999) (lf 13087801408) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904783) (lf 630578718649188360) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886871749) (lf 8707908131370195288106) (lf 130305886871749) (lf 130305886871749)) (lf 9224480056519836713138)) (node (node (lf 117108257235091) (lf 13423018008) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 7010402336126691033100) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 1062977062656868412) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140754468946164)) (node (node (lf 10773132750418740527108) (lf 13423296570) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738221977645) (lf 7010555459613533536270) (lf 35738221977645) (lf 35738221977645)) (lf 1876163) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p27041 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4c5b38279166e19d40fa8291160a012410880a904e20f147338b631cd202fc1168241070a0e3c59884d7169e2c7c0f78e330de605a41a6882f0f9a1fdc0be4e69807a0e3c58f4e678092142c06c4e658cfa1742731c5670ad62d8c730c4831cbf142c2544e5d890218942b584929cb313fc2e84e4b917620ba721c79d08c122ae2e585108fb31c340be87d91155385638684e91c2938fe1838b5e9c7b04dc05e4e158ace15ac2548b629b8701a42d1491b89d21a7a3f3c483095111c63ce86be86930afc11c8b4303ea0b341658b69163602bc36140bf8fce11c405f83c506d607d41a48639042200540268e2b163e38545a7434984822d943f38471017e07d45b58349169e2d5448d837d166e370c58f434984822d9430d822d166219043f38471017e0dac11c81f506920d141bb8b1f009a084431a863b16ce2d8c2408dc3166e381433482191c2717dc40a88bd111d370e1b58dc3009a11c405f83c503ea09c40548e59104538460fa8e108fcf11c405f81f51c922cdc3f38b4f16aa246e1e2836b07922d7c1d1836306c21be40b78b6b06fa2c7a3f3ce49166e11c405f87db87962d5230cc8bb102511c60f7822d166102fe11c8b4304822d9448d80bf068f0a9c70940bf923638fc1208b65045a2cc43208e4b1c7a2d3c59b8e431c820d1c40e87d1102a086c00480bf16ce18643ed40bf845a2cc41208b650c82392c48d8b371c8220743e88815043600240028001103e1f4c448881b0f9a38f45a78e43068e082c1068e3f06d608e45a182b116aa2c141b78371163e2dac05f8b630cf215d434e8726817f1f9c30e85f70cca11c409b80be88e3211427484710d3d246e71e8b4f1236013458f8e1586de2d5248dc24116ca0dac11c8b4303ea385244ac7d3102d208e0fa82110c762d8c31a8b6704722d0c582851309de246a3edce570cd2208c2fb87db112938fe13a836b04722d0c0fa8e3f0422396e31a8b6705262d5272cc27504722d0c0fa8013015208445828635052a2d9a725c2391c9608b47024e4b857e08e45a181f5045a090459882cd05962da458d867b015e09bc1538b651c262d0a722c48500d214c432784ba9c7b0dac0fa8e3d163e013472582110bfa2e540b7836b1c89395e33482549cab0e8c5af4e4b9c7a2c7c0b7804d06d608e45a181f51c922cdc725822d0482390c5988e0516ca0e647208641172a207440f86050c16184437886f90ec21f443e98b6b102a224430d821b1006002402a8b1b0bee00b433581cb16d20fb41858e538dc61afc3ce8b6c9ca31a7c727c6711c9b19cc2e84e4184ea08e47208b429c97392471e8b1f02de0dac0fa83610732390e59b82750472390c5a14e49854e2d9c11c8e49168539161dc81889c7b08e45a18e3d166e39141538b671c93090436e8b649c8f1d9438f4e459c8a18e47234e4586d607d41088013002a39141b3860b04e139160fa836b042238fc11c8b4307b22d7c5aa837d08d22dac72283b5137538fe0248b0504722d0c1488b549c7b38fc1cc8e3d06d63914723cb6b06fa2d52722c1f50c721be4108801506c938f612782391686083411682411c0a2d94709827506d608e45a182b116aa2c141be8e3d16d6206c37c87cd108a1c7c238c7650efa102c2388b6c9c7f093c11c8b431c7e09d4721c22d04822cc47028b650c82086440a87d1103a390671e8255160a19a41588b669c7f0dac1278239168607d41168241166238145b28641043220543e8881d1c7a2c1402482110c6a2d9c334827d04a938f6050827b04a538ee40a8e39917a207270dc2d3166e0afc16f82dd1c3538de0508285080e094c71888449c6b120c028863b094938ce2b3856b16c61ff624180510c76129a3ecc7d90ff938c645d881a9c5f205445e88309c5b007425a818f0b6e136a715c6f906cd38a602480d09c4f22b44054e258c4600ec1034e238cfe02d4138491b9236385670a82109c431f4c44885f69c3f1b4c5b44e1d85960b3470dcb1b16d238660578e178cf609ba70ac6351c271b745b34e1186c20d8c00a85fd04211a9e2d685e28d4b1a942fd86a6900707c402e82d50435045e4678802822b045400d81169c1f2cac5aa8379163d309e7078c2706fa3252707c37b06fe3132706c0590c82086a705c481007e123a704c0b50ba1381e057867504e5215e45988b510ad295613c83cb14a938165988b4305822cda701c5b31c0315642f14dff8a92138429a4dfd81520a8406844cb85fa37ea25fc4cb097e168a6fdc67b0d8137e633e826e9bef19dc35e4df587de37ce3b187610c2937c66ee81e110f7071401644dd8c82087226bc4dd0b22135a33cc4830aea18dc25446778cf219dc2e84877918621ea3eec7dd10ed37be25884e10a8e14d26f6c7591bd709741f64de98a9a379e25885389bcb12c42a685349bc71d7c3d34de18aa617826efc7590f051b1639b875f0f560c0c1f646c38cf609ca1f4c6c50c061b0a1f3c3e90b9e0f9a6eec1a7038607826edc3090455376631686629baf1a4434b86149bab1a4c34c86149ba7071c0ed4dd1868a0e726e7c09909b137361a283f30705372e2d587409b931b443658d7e9b8f2da45b386cd1685371605380ab0ba1370e30785fb009a08426e0c1f105b20f2412a4b9582de0d92594c1ed04052c0e594803900662c0a594cb9500622ca26dfc04701a5) (q (ReplayFast.packedGroup 6 0x1f461e48b548737201c0038b2b007207b41cd81fe8cf30e241d3817106c90e6e33c8b31103a1f4440a8807000e2cac01c8b5f06d6001c59581ed0fa62dac59485eb04320e641cd8b4f03f61be45ca8e0e8fb716bc2d147d3800e2cac1bd8b548f9f07b40ff46798cf21f3611a8b648cf3201c0038b2b007207b430f85f5040d186e02786788beb0dac0fb800716562d54707836d06f62d3c5b583a50df22e52003c22d000d0d1e12b800d0bed072633786a0817f072c0e4802c800f08e45a18b5508de2d543fb8347166e2cc411c8e0504822d9432085f51c661f344148b4306561b4c36e8b6916ce001c1588b050c3604843ed8b1b06162d7a003c24116ca08e45a187f7068e2cdc5988e050c8217d471987cd0da62da436e8b670cde18d44228007070a02fc52d86a1076a248470845f5800e0e141a382391c0a2cdc3fb80bf168607d43348b670c6a17d41088a53009220c45828b5f16aa07c43e945f5868e2cdc3358b690cd22d9c2fa8007166209045b28641047238140f882b116aa2c14050861b0fb62d7c1858b1b00ba200c40a88910fa2059c0b787cf12391f6e1a382391c0a2cdc0f880bf16861f4e1e484691c6d186e5828007070a0d1c11c8e05017e25745a1400796622d3c1a38b3703e208e4702824116ca19043ed881d0fa2205410c839b16be200c58d8b43112638bc104820b041a0d1c11c8e05166e07c4598824116ca19045a787db103a1f4440a821b00aa001c40f87d31066186c05f81f5123e2d5401683cb069a299437886f303922dac1f787590e3d224e3ed881f0fa620cc1a382391c0a1fdc05f8e4114a6254c1e288929c832cc41a38b3703e208e4702824116ca19043ed881d0fa2205410c839b16be200c58d8b431c5f0c2c70f47db966209045b28641068e08e47028b370fee02fc3ed8e2e90630d1c59b81f50cd219ac5b38b690c6a20c2717c1f104aa094c2f980050016086c717834c906308441858049106138ce0f888131036086c002825694ab04dc582491d801e00dc58f461b923a186c5a78a550046004c1a382391c0a2cc459b81f103ea09041c28b65042219042fe821907320d9248ec61b169e295404e8013068e08e47028b3703e21fdc0fa88150fa2207412b866916ce18d41c282108c3702741a382391c0a2cdc0f887f70c3620543e8881d0fb6094a30dc91d0c360d1c11c8e051ccd29565988e33068e08e47028a55169e390440e87d1102a186c733cb31166e07c45a1821910060e6c58d8b5f04820c2c72ace1f16c9394e46788ae9c830d1c59b81f10fb6390252ac91d16aa08240118347047238145988b3703e207d455688910432200c1cc8b1b06c20d9405880ad0ec21742448c209068e2cdc0f881f5102a1f4440e8890923b38cc598461b96aa399c52a820900460d1c11c8e05166e07c40fa861b112339041e283c91caa0d8230dce67166209045b28641068e08e470280bf14aa082448e8023166e07c45a181f5103a207c3e887d3102a224410c880307322c6c1b08365015a181430586f10ec21be41f68b6b0c3617dc3358e5316d1399e598824116ca190452a8209041a027401383470472381459b81f10fee02fc0fa8b4f16aa0f2c5328253039637d440e881f07de18143e887d30eb22054419821b000e0d34379871f16d5396e3358b689c6719041208b6494ab08e41a38e050fee26ca4a9c7f7017e294c1a38b3704722d0c1c28b5514aa2d3a490c7650fee02fc1e2840916a920c658287f7017e08e45a18b1b02be04844a9482f960a2d9c2418b630a2613bc490482383920faa1a4c64508e10d1e3fb8239168607d4116824116622d940f78641068e0f141a488310cf6208c1528b55160a20bc139830106062d7c58d846900ba048410d88e3902622ec414832a905f208c15288310cf620bc1168b3104be02bc7194823906219ec4178347078a09045b287f703ea09c400980a9104520be5aa8347070a2d3c1e38b5f071e2c7c0b48209078a09045b2822d166219040f787f704722d0c0fa826d04e220bc17f809d0152205458d815f160a1f4402e812111c600dc724c7cf001d258e37c8b6a868f0d1c418c24116ca08e470f8b42868f0d1c5a7838504822d941168b310c8207bc3fb80bf04722d0c33d8e4916360174165821b10261f34422883106022d7c4b18b5508d2102436e876516ce18d43504963963602fc11c8b43054a0974582815f0242258a418c831054a38ca724c67b070a08b459880bf04722d0c0fa80af060609bc36182a507b22c145af82c912bb059409b895c9c672c1405f823916862c6c0af81210596257270ec8ad108d20c63fb80bf04722d0c0fa8e1d14a50d1e1a388931c9220c2449c22d166207bc05f8391071e2dac58f86f302d20d32418c7f7017e26d21a3c22d166209045b2864110621f4440a882f04722d0c0fa834705960b3458d8b69015e19ec719483582f6101c0d887d788ce0f0a1a3c22d166209045b2864110621f4440a882f0fee02fc11c8b430fae2dac1c8834714a51f5e1168b3110621f4440a81ef04822d94320821b00ba2c6c0578009105e20d43eb889304722d0c0fa861b0de617dc3328e33868e09ba417c1ef057e086410d839b00ba2d7c17f8b1a8fef08e45a18e5b04ea08e45a181f516aa0a44582804904221fdc1c88b6a8fef09d45aa82391686) (ReplayFast.packedGroup 6 0x22b43638b690c82211c3f4880711762234409840d081e0d1c00480050bee1a0c06043478c82001c59581ed09ba086c20982bf08e22d7a162c4b50059085e5828b37014203020ffc76716d903b6240856b092101ae5a18217074a03b41e28469057e12fc59b806b0a62001c59586050ca2192c5b48b650c3e0b12035c3c5155a004400e806d00d6019c0ff8b1b0df61be41ab85a3068e2daa25fcb43042e03b423482fd16d21b4c3e64469874a07ec25f81ff0c7d0b160fd8007165607b413b82c70cd6095440f88ad10160804101836b00762e5458f41ff878a0e940fd80071656004400d801d00ce0d9458d836b07122d545b581ff100e202440588bb117a22b440d882b108e11a459b82c501461fda234c00716560a2c1ec8b5f059e11a42f6832b16ce046c0908b050552034225fc3c5074a07ec556860506be1bec37c835704562dac008806d00d6019c2d18b1b068e2cdc1ec83e30bea2d7c0f082cf03a228e21a3c0071656189c0f682c504ee028c129881f115a202c100837f163e06ec0c440ed842e0e945a181fb000e2cac0f684bf0be217cc33c889304e62cdc3e886050de21be41158b6b003a015403382350c4e0d8458d8b6506d60eec051820116aa201c45d881b0fda22343fb834707922da45af845f0d82073c28a80ec8fa307ec1d28369003a18fe31f822a8cf307ec301860b045600741b445f3842e19e411185f28cf32d0c10b863f8ca2192c72a45f39686085c1d284bf046a17cc59b85318a622d521a3c66b0c7e0d1a298c007165609dc1d281fb03fe201c45d881b0a62028c58d8ddb060a2da45af866d8cd637022f9cb651686085c17e8e1e8be30e9425f81fb000e2cac00d8023013a0d841b483870c0a2c7c5aa822b00760a2c0ff8807101622ec456881b0fd214c459b82fb01522c6c4488b048a63001c595828b03da095c3fb866b079238fc5b444bf83f60afc25f801b004608ac3028368897f0afc0fd84bf0456007403383691636182c16287d0897f0afc301865104e62da41638b36842f2d0c0fd8b31042e0afc1658e05059a0b2458d8b6916be02bc33d83d904e5085e5a182171176201c5aa81ff800e2cac0f6828b0a622dac1c486f903fe2d9c31182010406383c01f8b630c6e15d439141ff83f61be433c8389000e2cac0f68aad0c6217c40ff82031c1e18a430f8b9516c62d941d48483009e15d425f84a68be318c40038b2b005e00fc01d803916c62c7c58284830aea397a298c1ed0c4e0dec100421796622d0c1a181fb000e2cac0f688131036085c298836b070e0e2458f8b5516d60a2c3e98831166e24841e883c9079e2d7c48d805f0eca1d9c5b685f116d2190c3358e328be311ec2b4c79d0f95017e0038b2b03da00ec0ff880d113222a43138aaf155617c412b85ef0be619b410c821b0e1a017c3968569073a170c41d88c3110917c60038b2b0c4e07b400280a104362c142f886410e1a2d942b5862b123f2d8c0258e629237001c5958b43051607b45b386691b8e095c36f80a316da2c6c23d891a906320c433d86751b8d20c60038b2b03da2d0c5aa828b007607fc40588ad108e1fa448f8b0511222c6c057827104e60af41818b690c86086c369800516ca18ac418491f800e2cac0f68b43051600ec0ff880d113222a440588ad112e202445e882b0c4e02a4138827305522d9c3b58dc706020c0c5af8b1b08d20174195821b023617bc2f8868f0e1a13a42b580d300962d8a448c09f024202f23e9c007165607b45a1828b163e00ec0ff880b115a211c59883c51242247c59b42179096206c40981fb000e2cac0f683990fa60e8c10b863d0bde190c5af800500ba2da458d889104ae2cdc33d8303015e09cc1e28b5508d210f43c386be9123001c4488b2a8a632cc45a181fb000e2cac298836106ca17f430586f916d622440038b2b0c4e0f1440d81ed12422cdc1ec8b5f16aa11a41bd82011012202c45e88ad1056211c19585ed08122d9c3b286a105522952490c81b1026095412985ef000a086a48fc3c507b22d7c23484068bdb0f140038b2b03da395c59b83d916be2d54234876b081114c640d8b4303f6001c59581ed00460054015816702e605bc58f803b0a6217b41b185fd0c161bc437e86f916d6189c1bf8205101620344568899112e1fec454889316aa001c595837f0c4e247c5b3876b1c2a1a3a48fc00716560dfc01d8aad02fa159c2b5891d96c63964254491b8616390a449c007165609d413b8271166d17b60038b2b0bda22461458b548bdb0f140038b2b163e00ec0f68255166e0f645af8b551c1e11a444881fe8a63001c595816f163e00ec40d881316622d0c0f685ed0bde086c002805d163614c41e287f7166e0f645af8b551c1e0a2c23482051123202c4568847080d1fde0f6827704a514c6003816f163e05c40118b4303f60d8c2fe86050df61be45b587f716ce14c412647f78cca19a43fb87d184e62cda298c00716560dfc3328aad0fa209cc59b866b16d21b0429885a30cc612fc2d78b630ad629a23e8c007165600ec0f685ed040a202c45688470fd219944188b370cd609dc5b4825306161f445af4831800e2cac01d82ff04e20aa45af8275160a2d54234840f01821d9448d47f78cd2199c59b830316d11f4e0038b2b03da0e641d2821916610e6e050800716562d7c0f6839b04a6))) (q (ReplayFast.packedGroup 6 0x2d5459b8b5f0e0619a4006820704aa38c4403405f800e2cac1a385f316d6189c00483c500d607b41ee805f03960f8c0e383db16aa2cdc5af870304fe003431f8207100e22ec40d866d04a62da405080a3160a2c6c157814905ee0344008810e8c7f001c595802f007e00e45b18b050a160abc06c45f383f60e2437c836487bb0d1c00483c500d607ec0038b2b03da19c437e83e50eb20f741b28b55166e2d7c1b58387071209fc58f8b6b0076189c1038807101e22ec444881b10ca18fc1578b050be60034129463f800e2cac5b586270d421a9431984e91c162d8a02fc34700d607ec0038b2b155a017c2748e5908d22d8c5828629007e17cc325863e8ccb2224432464b800e2cac14b8b548c7f001c59581ed01821fa4456880b040e1c0c5aa45f3813a028404f8b3716360a8c33a81ff85d209ba02fc34700120f140358007165607b402f827505460abc5aa83ed166e2c1401c80a10c7e192c12c86650cd62da43788b650be6202c456884703fe1034381c1fb000e2cac1b5837b12c60d920ffc7650d3e17e431886bf16d61e740ff46f1848e01aa31fc007165600e4035881f115a202c2fa405f83f62ab402f86750c7e19e6704826e8c7f19d41a3806b03f6001c59581ed057e0b9417582e916622da458d864300ba1a8c2fe86170c660d945b1836b007e081410d85ed8c32201a02fc00716562cdc02f85ed005e2cdc00483c500d6001c59581ed07da11e41178b310c7e201c40588bb115a206c3f4864b0682046c49082d51636052458280a10179192e0038b2b03da0afc17a8e5b04a918fe03585f588e217ce0038b2b0be3187c59445ed8bda01ac00483ed08f217c45828b37000e2cac5aa827f0be60d041798b1b023e24ca2f9caad02ba02c42e845f1955a37122f6cb370bda036458245ed8d4a001c595803916aa09fc55687650bda393435145ed868e00241e281fb000e2cac0f685fd0c2e0d941b58531840e202c4568847081913762fe860b0d450d1e011801502e60d1c5aa82750012001c5958aad052e09fc14c8b05166e2d9c1f284bf81b211a628185d0879f001c5958aad0c522d8c1afce590d450d1e0038b2b02de2c7c01d800906be0d540b98167005600541e281ed155a2d54707834716ce0f3c5b586310e3e1d943ac840d108e22b440587f9040e05f4314856712390f3e0038b2b007607b43138207101620344568899108e1fec41a434782de001c7078b1f00120d540b3806b03f60d1c0d883c308f208bc199833916be2cc470d8a52868f001c59581ed1c4a203444c87fb007605ea006c2d3045e2cc2004cb55000e2cac0f6800903f60f3c1b186f916d6189c006836102de2c7c01d837f040e202c456884700d60d1c233847d16da1d9c2074347868e0f3e1d28b3107462d7c1cc800d001201ac0fd800716562d542348b6b1c56008c0b78b1f1c1e00ec1e78471848e2d921e7c007165607b430f8641040e0f3c45d880688d32d541d18b5f07520024035800716560dec1da89df13c20f2420c83f7082a2cdc4f689eb13921d4c17587aa87a3011c0c443cf800e2cac0f688131036086410b82bf05be2cdc3618b68868f003400481fb000e2cac0f6836306c21be40b3816f16d62c7c313803b06fe081c40688990ff605ec0d883c2801b01ac0fd80071656003459b805f84fe2d52006cb55000e2cac14b8299001a2c12004c06b03f6001c5958b5500120a5c13f8299160a2cdc006cb67015219d41a34009800e2cac1c48b6b0c4e0e1c58f803b16aa0dac03581fb03da081c40388bb1026206c02f8009001a0da41cc83a3074a2d7c5988217166e0a84054834704d6386c33d835385d22da458d83518c86017410f421785a60f2412a82530bde001410f400d800e2cac0f6862706d600ec103880d11321fec0fd816702e60d440be8023155a085c0068b36842f0a841a38e231cc900362b58b63000e2cac0f686270076081c40588ad108e225c006862f0c662d945b3876b081a103c36386d90792119c5b48b6d16be0bd4721400d8ad62d8c2b3802b002a001c59586270952398c2748b670ed619a43474009960a0e1c58f8b5500be001c59581ed07122dac313836b0076081c40688990ff6202c45687e9100e22ec446806b03f6091c11783b316ca2cc41b48641002a00ac0b3817d0ace15ac5b180090bf6199425484e90182003438185f6801315ac5b185670c82001c59581ed0c4e00ec103880b115a1fa440388bb102612fc06084e9095217e43198b670e7a1dac381800916d9017e0038b2b03da0e245b5862706d60e1c58f803b040e202c45687e916aa01ac0fd85fd0c0a182c30886f10dfa091c1178b6516621cf45b6846916ce017c3b2869f0d4213a415182af042d017e0fd806b06d60e1c58f8b5507122dac2fe86050c16184437886fd048e2d941178b310e7a2db42348b67000e2cac0f686270076081c40588ad0c820eec1a9880d113222a442387e9100e22ec40d881306861c342388b05081a12fc06084e90d460a8c1968b3707a20f241e78b5f00be118416b879d16d112fe0038b2b03da027400280a104362cdc15f827288e315ac48f4469800e2cac0f686270076081c40588ad112e203444c88a9155a1dac38685670ad62d8c0048b05009612a4274868f1b8a19a459b8347854209c2004c007165607b401d82071016) (q (ReplayFast.packedGroup 6 0x37921d3c0a905fa385a1cdc07706bf204c45d87de86a7195432985a286a319ec35f434f8ebe0d1e39b87a4867b0e4c38f433791162002197c0a901a10b4e0238dc501a1096631b85750e4d095631586a2843319d405482a904e1036e05985d081af035c00980da842f3874405400d83f60032100c6370e3d030633582db0146095a035c0650b45015644c8848801b05bc1c68e2a8013028c16a8256800701ac004800d069e0e9c1d183a506b22d7c5988003076e374c0608201065e0cf402a82d305ba2cdc58d8263021e00440c4405580d6000c100833d065e030402a800d074600241d38dd308fa2db41db846716aa0e945988b5f06b20d3c1cc83c5042e2cdc151826316ce1da42058845031222ec008884b021e10ec0e88b1a842f2d7c0038b2b03da085c45d839b07a22c12100c055001a0e8c004806b000611f45b6846716aa0e945988b5f07320f140fd8e1b04022cdc4d98259103a22f4426843b087a07443c48b1b05ee2da2100c1fb001a0e9459883a316be386c02a8009074e01ac0018dd308fa2db41d483e50f4a08640e88b1b05d207fc52c867b0401086651a8a3705d608063c48b6883ff02bc0ff40c180aa01ac001846716aa00341d28b3107462d7c1cc8009078a001c59581ed163e383c01d8407108e211445688bb1016085c7128207166e2d9c30b83e307ca0a8c33a83ce80ab01ac0018b55001207ec0038b2b155a09d4325829904fe2c145b38b37015219d41f183e504de11a419b80d680072d5400683a516620e8c5af800906b20d6c1a7839900d607ec0038b2b03da000c58f8e0f0076030459b825500aa09d432582991c362c145b380a90cea09bc17582e916d22c6c321805d043e204c45d8807040901560608b37000e383c5aa83c5165607b41008807101622ec4568813108e01545b582191c36294c175835284330a8c5b3876b081901561e28007165607b41238b650c82086410e8e1b00aa0a8c1508263105e00b4029840d0c6e391a12ac0071656187c2384201800e2cac58f803b0be903060038b2b163e00ec5aa81ed04fe085c45d88070be9000e5aa800d074a2cc41d18b5f073201ac0038b2b03da0304001827505460abc59b8b0505a6085c45d839a800703045aa8009000e2cac556825516c60d1c59b827f155a01ac00480c104aa2d8c1a38b3703f600341d28b3107462d7c70d8b5507320f140038b2b03da085c45d88070bea001c59581ed000600e41298b05103a142c45e884d04010d1e31983e307ca19d41af425596aa00341d28b3107462d7c1cc8007165607b4314803f04aa2cdc13f8347100e22ec10bc8131036085a1a3c00716522caa12cc007165609fc0f6866d04a62da405182f7163509560fd800d074a2cc41d18b5f1c3603045aa800907320f140358007165607b455683e307ca19d412a864b160a11a402380a904020354137884f02920bac4568b1b16d2205c1a842558cea2d7c70d8aad0cf2001c595803f0c5207b417582e916d22c6c321805d043e204c45d8807040503065aa800d074a2cc41d18b5f00120d641a7839900d607ec0038b2b03da2d9c3118299068e201c40588bb115a204c40d889704aa085c5828b3707ca030470d825916c6144c2778a5714c62974175840116d2199c347425988122d540038b2b16ce0a642ba8b6b0f060dec3b58a5e8183001c59581fb001200341a783a707460d641d28b3116ce0d1c40388bb10260954582803903da0e645aa829910362d7c10b8b37101e2224432862307522ab413183dd05ba2c6c060856704b22d8c241804f0ae2370c01640c1800e2cac0f6800d07322d5414c8347100e22ec40d83a516620e8c5af8813042e2cdc004826303f601ac1a7835904aa2c1440588ad0fd2030427484ef16c6120c02784a9094600b43178e2c8183001c595803903da0304002821d0c8211c21eec007165607b4006839916aa2d9c14c8347100e22ec40d83a516620e8c5af8813042e2cdc004825d07ca0d3c1ac8255160a00e4407888910ca202c45687e9112e188c1ee840916c6144c2778a7514ce030420080050d1e17bc10f4409809e06421eec007165600e45b3862316aa159c12c8b630aea2dac3c1837b0ed629aa1a3c007165600340048359069e0d1c01c825516090d1e5aa800716560a643118b2884b31204277849284ab011c35381908403011c12a80d5014a080212ac14904032c6c23581d10875017e6e280d8801b001c595805f16ce003414c8b54801b2d540038b2b001a2c1401c805f16ce0d1c2f98b6b0c4e00241e281ed0e061dac298400d80be2d9c0038b2b068e17cc5b5862700120f140f68b550e061dac298805f16ce01ac00682a1166e19a41a385f316d62d5438180071656189c00483c503da000c12c881f115a202c100400d80be2d9c1a385f316d607ec0038b2b001a00ec58f8387172a1bf45aa87030ed61e0c52f400d868e17cc5b581fb000e2cac5568255001a0dac1bf8365163e1bf40238191031206ec2e88dc50aee140406c400d80be2d9c0038b2b068e17cc5b5862700120f140f68207101622b4423800d166e0f645aa8b5f0ed611ac204400d900e22ec40d805f16ce001c5958009078a01ac0f686691cae096415f800d01462d7c58d847902920d0212ac05f16ce001c59583470be62dac3138009078a01ac0f683e307b6) (ReplayFast.packedGroup 6 0x16fc27a4e93860637ea748c5930b4206f2747c4a70c661442746c1e11d170404083802c84af019c12b4e898c761f9a743c66f0d453a1624487010d712db63e18b6c9d07116c0ed4e81909223543c84e7f946e15ba73ec04b094939ee72a88d49cf31464426878a9cef029406a4e758b66178a739c4f50b7e1db2738c73708b61eaa737c061013539b63dd87491cbf1cac72f4e6b88aa399a734c01d0311399e3af87a49cc71ab43c7458b8b161d0272fc6ab0f153976286804b094d396e02380d09cb316fc3c54e578b5a178272ac8490a390f961f285d09ca715c44328dca9c9b008c0c44e498036026a297c6770a5e139a723c0450945222e31886a0876f06bc44540f381e60eda721c839106939062e188d69c7f16b441547dd8fba229271bc1a7005938ce39587490bb538be0ec81c708c138b634386ea9c5718dc2524e2581ba057248ec91d0ad91c9e27085328e431c9c2fe87209c4719441154e1f8cee1b026edc7530f4d15ee2d6857a917b1f0c45e4a578f860d3a467c62f0949230e028863b042122f639b884491771d4c3d148b589be1462459c8710a3122b602784a491331ab421a8790911f13ec2e846538e92194a446c043008a15e2445c1a9005922262788519110f21c4434478d8f6a295a1a6c1e312f9080e3148202801307bc004425783ee376a0f9c1f30699086e0f7821a843f07bc10f41f183e2095a129c1f104a5096e0f8825a891f1204247449189021242249c4810925081e0f682068a37176428d456f8aba15ba2b6c55d0ad9176e2ed878c83a717740e9478f8bb61e3a3c5c5db0f151e4e2ed87928a3f176428f45198bb2146228ec5d90a3908160f682048b87222c2e1458d911616323fcc8ad0ff11f8645687e0910722f44414885917a3922430c8bd10c1202645e8808910322d445947d591861f52435c8c310d520de461883690cf233c440483f919e20fa412c8cf1049214642888668fe722243f947e391121f8a3fdc8990ff517de45d85f6909722ec42547ed91761fb22fbc88d0bed220e44785f68b87221c2e148819106170a3eac8850b851636440858c801f1f54007421d83de0872378c5af0de138760d081da8f23176c3c84dcb8e5a372a33cc1fb0cf1386e01e8e5c818307c406041ff83f207fa1d3c1f9074d381e0fc8e069c3307ec71544cb8ca2132a6fcc1f91bf11b0e0fc86c2842307d410844a189061282253c483094d1bfe2b186fe82eb15940ba422b83ee08aa135c1f904d515fe2af857e8af3157c2bc457d8abe15f2273c48709cd128e24184a29c2f029c6df44a58906129225dc485097509ce0fc827284db07e4136427183f209c2137c1f904dd0d9e0fd836686d307ec1b4436583f60d921b0c1fb06c10d8e0fd8362972b07ec5ca4b4f8b662d3a51ac44d14691d9e3988766843307e410c4e1583f2388a6f0c5b31bc138460cf81bc9c1f16cc2f24e0b8966168a702c4e10a21379607d8dd1838e11440ee4dc790ca1d026e1c071036937060cc83a08aef157c38a857688e31cd42384b6d8ea629d25b3c4b10b452d962b58ae896c715342f14b5f919221be445886e81df03bc07a802c969f154c2f14b378e5a1d0242bc85708ed2cc621e84769657115c0ef4b1b8bb61cac3c647578eae1d5430a4b058b9e1e0a466c743115e233c2ed88cd0f1920ce4568832955f1d442ed842b0e5e1e32556c7c314b92aae3968742903b16c440e4a7588b60d1a535c0b709e929a6065802c94cf226c3764a658cde2172531c6ef113f22cc45a889e903b1c6440e4a5f8b6e02540b28163014a0364025804709aa167c0de487f911621fa52ec5b50bc9296e034811290e3233c4384a598082034252bc5db0e56295a31fc1f90c7d295e35686ed0f22228e2fa889a8de3157c37843cf8abe0f3a450c8a3114115de24c85768d8b1cdc362873c94ab11542044a5391aa209e451882692a71d04460c953118128e627788548d8b1d7c22781c7146a0fb43628e18946f24743a04a35835a258e0e381e092bb13842e84953918622c2490c74f0e0e0fec3b847c58f8a21122bdc55f0e3215ea48fc0f702c50d3e227834e923b21dc458491b8e121d02454c1c1112f0e74449c3d510762106461884090fb1d242b84839919e20e235ac6b510b921d6729883890cb17d4457485d8e621cd430a485b8b661782427c85d10b5213646a8849914621d2422c7530f4920f63838740906b1cb46e848318f921792417c4551ba520ae3e185e4903b157c0c2857a8ca7176c21c86529037371401648178886374a409c5570bc5202e1bd8c8c90030e743ffc8b510791fde45a87fe8fa71a1c6dd47d18eb21dfa21ec43d11991f3642984768f1311243d285cf03b51da63ae875b0c291d9e2b1875b0dfd1cf63af84550f551c0e2af857a8de312542bb454b8a96138428746b98abe15da347c66f04a919e60b783608cdb06ac25a85a28cd31ad435c86148ccf1d3c1fb87708cab0d146a446538d5a1e3a325c1ad03b518fe33a826e8beb233c46645758bb61cbc20f878c8ae3176c39784370f1914c625884da89df230c46044e590fa1dc445a88c487070d141c144a9889a06b46e9443b8bb61d243d9843b0f1a230446188d088e319143d1443d919e214a21dc7b308171d243b844098342374a1eec1c503b5080e01f8202879f12542bc43b789ca)))) (q (q (ReplayFast.packedGroup 6 0x2e925e2c27f05022f125c7cc65190a0a145c74f459e8a324c1408bcc9e8b0a1413f8b969e8733a45d5829718d53cd67a18f35174e0a0c5c84f3585123cd27a1cbd1192e0a046764f419e820a1414b8c6e9e832ebc13f8b9a9e7f0a246bb4f3d8292055c29a4f3b8026008c0c5401f803e008442e4c7799a631dc13f8d0c9e7315242f04f3799262f341468d109e6b0a6c6334f33802e03423e2c7c50b2620c2798c2eb0cf609b2797c02303213cb66e28f0701a13cae023819084af194412b47a98b5a1792084c7a70f521cd43b441038212040c0164f2980963c9e05280d29e4b1c043784f238152034a767c1f703ea0932742c6591d9d2a2602680510af12a0630080170c26062438f870294f719143318a798bf61b024b2c3bb022e16b42f287c713da045c35383bb078216b441885e50f8e0ed453c8965131b15344f149658b5a17943d686a70a7a278c5a7855913d629ec46888d310d622043fb8a81131a2a244b281990b56372c2eb86870e021ae4381848902ee13e409881b49503279453fc5d71d0929f62df851894f739b44f34a7994fe2a0453c8a7d1e46175c53d4a798d4e153453c4f239d0a29ee53d8b4f14f13c860ef85cd0b3e14ea742c7490d0e16b42f287ad0d4e14f426f8e6d11a221ac27784f11d0a1db246bc4df0d5613d446b878a9e3316b478b86f9172a3c6278fc6310e3d3c762d68f158d723c543814f1b8be63c5a78cc71f0c6e15e278bc7030d7205bc78ac04f03113c4e12e82b49e231ebc3a488658e8221943c54f0f8eae3a82786c01101a50d4e1a9822a879f16bc1e74f0b8ce6139a784c6030cc53c1e023804b0af103be54980ee9e0b2ccc0d98c309e07088c18640ef81de21ee54981df03ba06ac43d4f0190ba1ea2078c0f101ee00b2045c08b00fe00b276fc0491dbd3bfe3a787709de7029408946b58f4a1ad43d34eed8eda02ec74a4ed7838e0772767c5950b3e136207cc4b901f214d271bc61f165217b410d4a938386069c0ed48938e5e0e72408c811091d21e613b8d06832b07041fd874f0329110e22181dc906b069c40b47898e8223043ba45c1838617422b8c04101a5134626f851c888309741f3439f8eb20faa0e9c6fd06c9065e0d58e36832b0d1421488931dd9045e77981970782261438485a7076a25e408b8195033625c440b897b03a62624199c7c70f11074e39684d0822f0f040cb83b512f21cb477989850e12169c41a89890f6a1d0445788b1022e20e42fa84ef1d9a25ec0e98971102e110c0e3859503ba20c44c385d51dae102c3a48e6d06de1e2c2ed8983073e0b7c086897483a70ed41e08979086e15c41d087910b82084c35486ad03a625d406e833308820c5241ac7c7088b383c4bf4197876a3bcc54981971c1e286a0cbc3b51de62a4c0cb872d1c1e27ca0cbc3b51de62a4c38481791dfe3b3c3c485e70bca383c2c981970ba6269c50b855703c624fa0cbc1790e1216ac2b78e7f10f21eec41c8a1d134e27cc4838903088a1f140cb89ff082220d277fc5e71c1e1cac2d587b51cfe1d042dd85d3115e17d43c586ab142e152450c4ecf9c1e287a549c7ad08f61f1c3e48a930e1205e47678efd8e5a1cac4fd4ecf8b5639fc76785d31df728945a78a1c952716ac4fb8a93146228bc0cc87070e921d0472988af135a20e42fa8ecd1cda1e2c5028a290d5a071c77a89d68f1317942c985950f113be62d9855909b5317e3dd8c5e8bd316cc2ac85e89de73bcc1dd8e0f13c53bde2ab85e68ee71d3c34387729de70eec3e487211de627a277ac10d03b93bce1dd83b513ba169c3e487c708fa1eb41dd872d13da3bcc2ea87050e921d0445788b10bea13bc3c5876d0d0e39b436586cd13ca279c2a48d349de70eec4f54eed83363bb2778c4e70ba13bbe1a2842907f63522776c42910693bae2e188c89dd31cb47674ee79c4e1fa2772c5950bc9248638389209d7b3af47738ee519a20a5c5d14ee784ee0a341458ba69dcb09fc1408bb69d7b3af463a8b8d050a318a75ecebd17160a446334ee384ee0a3c1458cec9dc309fc1418d149d7b09ec13c8b909b1f18143914d5f809a084631c8210996b013c3f3464781fe058a268c7b51d79130626884c10b45103e32486470b45085e10b840e901732d46af880b1aa5357e1b88375193932d665a8d5f1b1d3b7e31a82b104213b762d38edb8e12174c73f4ed98e0e371e3a48dc70bb52a4e395872d15253b5e3828e7e9dab0aa431f4d5f86da357a769c33905793b4613286149d9f169c38285d51cfd3b36215883487070fec1c14ecb9b96254e4328aae9243254c49048018e5e2002764c1991d8f1cb4557842b068a200640088d29d7b371c55741939d7a134a0c6c193002a0632532c7050e8111163a9844514ca1f4204dc01301353b1635687909d8702bc0164ec1810e00b275fc0a904dd3af602287e69d77121c2e84eb98b420782731c42f1cc53ade3b487a29d6b1cac3a04eb38cbe198430a4a658f0218c43e28a650f4d3ac63af83ea9d5f0c24360426984d20fb2756c2071023214440846b78d6e1acc30a4eab8c661292754c0dd03b13a9e35786ea9d4b22fc3b64887910e13d246bc86f11ad219e3a788669c4338844234dd98c5a3764751c6050e3d3a8637b871e9d3f02940684e9d8ebe1eaa74dc59d09b53a6625885329d2f020c0d181bc9d2b) (q (ReplayFast.packedGroup 6 0x1cec7e446098c021824331440f881e198a73fc5a71cfd043e052810ea03f0a8c352410f80c2043a744c0511d11407633a8272a03718c43d94e0785fe381a80cc0a5021d405e0b78366a02b180430786a2a02738d47c95011919e37647c94e2b8b5a1c0c7158fa0a01f132444684a4a01b1a2c19380bb177d402e05a8272a01312d43ed45b98cea09c227cc1f503f20aca279c4f30b7213e2803c0f704460c42802c20905653e7e7cf88c6919f131c467500382de0e1c1b2500182de0faa7ffc5250ba13ff631986730d3d3fee33a869e9ff318ac3318ff78c061a7a7fac4b5010e13627f9c5fb0c161c7a7f8cfe11e3d38ce3a48e329fdf0ac43524fed8bf6182c38e4feb855a1a927c8c63700961f9a752cfe11fb1219e3a788671d4938ce7c88e329fd30abc3524fe79c2a02a42e8875d04e13f9637c8fce9fc718c4319857e9fc317f4305869e90cf17744334fdf8cea09b206ac0a901a93f7613183ec9fb71a0415e4ed98e563b627ecc6310e393f5e0b481f29fab1d4c3c04fd3821600b27e8c63319693f3e31c871e9f9b0f9c1d2830e9ddb1d7c70483ec8d1b13bc43585d70d1a3bb27e5c25107ad3b9e44681bc951b10043838cf51182160a525c41d082e2a32523cee7148e292a3b8c4010e0e1dc2760c47714721dba3eec6af1aaa1f743754e958a8a1abc6aa87dd0ee9355635784d08a6316cc2a6853094c7298c3a145db913622742fa886b0b77176c2dd8e949a9f16cc2a684b109a6136c0228ec099eb1c1c343876e917b116445e48a590de2292422c7c310892a862f185910a712a1e63e8ee119b12a1654387070e0a2a12543ca870e122a825fccc1117de09fc5fc4ce199c233d46aa83cb1ac933866a78ced078e33826a7c3d30792353a7e4c4850ac2168a7e3c68b0dd53f162af87531b89384606280c9005935862d8817f1c2124762d3891c9a3b068c0374c37986e11b42358d0f9a1e34642b58c34986f35842378d27186e15ac68e4d61988e35842b58d689f8712d40374a47882e291a7e0c4db09aa3efe31787e6921f16dc04c81bc8fab169c48d474596361d441f9834511a221041ea473f8aba174c3ea407d921e2444016407b91e623c4016400180f6000403e45838e7e160c3a24fbd915e17d458d4fbb8e563ee63558fb78f222134268491d923a1d12433c1c110cd3a162d387050ada1d142448e849f6b068c04281bc9f6317942c98fb0887710641fb843a9f6711446e94ee59dca077a7d8c75308ba1e9273cc72b0ea21aac73c4faf87ea0c9423b443b8e56174c382843a9f5b16cc5b14edb8b5605e476d4fab83be16542f14fa98832104c4fd4b2b835a2caa709c5910bc512be355853f0dd512b626f86ab0f22234c46a88810ffe212445085190dda1bac2c48581095a12bc32e8683073a0e843a086f31c26086a7d3c5510bc616442ca85350b9a0762523c4130832291a788c72b1e211dce2eb87728f6719d43d94f71883e3dc244cc72f11313e960d381d89dc309dc77046538f62194a7d1c5ab15550d360f3834c96371edc58d45758e9215d27a3c67b1e8d3d260548f489d0706b4741420383da080a7d0c5ad0af1357e2da8830872b0e546af45778b5e15da58dc75108322c6a3b3c3570ecd29f63558a7d0f1d3e7e45086ee8fb7157c3ed4a378e0a28dc2b6452f8ba202c4297488989be22227cec1c71f113e6e0e381d89f330fdc3b94f978f921ea2272c70b09ca15ba7cac7051b753e4646884ef0ed9235e29f88d69e8b3e4424186110bfe3e547cb871d0e3e16b47a285789f2f120c7c981169f2b3e3c4834f938b5a1ae27c7c483090a16cc2ac809709a9061624186110bfe16c42bc86b9030a1c7a7a2c1851f1d369604c8f449b47368c69786cd1b493e4641885ad022d3e3e47381e311c13d1624184850b6e13627a1cf451e853e3613f8afa9f1707f479a82991e810f7e1ef85d090f321e46424e2d8e6e38b27c4c7590ba138b60d285a28f670a8c35147758a8a38b22bac7b30ae91dbe3b785bb0ee93d86057867b1ec1254e2d5895315553e1e253850c9dab006c0684e61809618cc7304e0d81523b520f7c1ef1c193e1600b80d89f071bcc0f9496b807225aa7c0c0771eff1f8c4074f7d8c061a8a7b5c42b131125ae05e820692a3254420b896a949f3dac5274f7b88622a2a7bcc05700ed3dde08e805700e53dd62f68f669ee70bf41d84ee7884a107c20c8a42817b3b9c05e4f71886e10ac5244f6f83a2039a7b6c0591b2d3dae2148a98843b016410e4f698236034a7b3c05d05c2365e321821a99ef1a5430a42d9814a0442168c0af0d850466033811885870b0c6938cdd05b23512161c2c31b2e0b1c67b42c385860b4468241ff8cea0a8c0ff4eaf8cde19442948eae9ecb00e45944f63899238d27b0c30304dd3d7e42887e49ebb16d44094f5b8d621e3a7acc72b0f6a1e2a7abc10d14693d5637c83649e4f01040a38f269ea719bc34f4e338f5e38ca267c4cf0c5e01142534f5182da02b40164e638ea2398a044c5b10112060c0de4f4f976e31d414d8d149e9b011431784cf09493d2e33a8635054e1a8a7a4c2a500920362432c72b10c93d1e175826e99af18e41c8872298f700540694c6598ca33ac64a82771a2531966328279051631b2632cc7b04fe335a5e2c67b1d7d2e9634b8780971f2e3c5e28cdf052e) (ReplayFast.packedGroup 6 0x31125cacc9d18a60dcc6a9438d871a2e52863c62d0e3d431600e80230225430e36986dd1b713eee008801d03223ed2740c53f1d010d8629f8fba82e30d8433c8171037943060b681cca17f3dfc10150bd815e09ca85dc06304553d7e7af848ea17323144408a64a16f02bc13550b58aca157c0c850b38a0a0ae2773c5b103063b9a84bc0570062047403b4b8d8c3a07bc247886110290a3e1478b8c9c1711540e3875f1c153ae62978eb8a0bf16bc82f4e5990e217d472c4f4f8f8e1ea25cdc05d0596086a147c28f17360a2c1468bd097370a3c5df82971e9d0a3e14c829b051e2eda5c6cb9b212e2e3414e8f4ea12f0a4c84b4b9b98fa2e6c1488c96a1631d4c3e1877ea15f1cbc1d050ad8cfa09b2855c16d03113b162118ec4a1530684717909ea14f026429850a592ca0f0a851c7370f55396628f851d0b0e3962850c359074a00b4105824c9f4f03f47d3509f8342077a129c0a304a5019603280690b4606ec1e1509d8cfe09ba84dc76920b92a663558a989f63045c1e14d558f863ec2525c53f1aa9291e5258a469ffb1efc7cc44ff89fe3ff27dac5b71f693e960e18fa4a01719fc8054f2d8abe3cb2540c02915013e662eb8f98a133114c74e5097852a2e4284ac6310e492e065c081331805424e2b2856306c929f63c8858714f937be3a4878e8a8f37bc17b8546a12318d410486a29517193439d442d885a2a2a75dc5611d75423e27085369b9f16dc6e748638ff6218a111c2231a39127e24f85789fa70c8c06f84390d5a0b8a082c1051fa53f1e1938fc6a11b162428f454789c2151c74c508b88a61ad248fc335123d41de19a80f102b5206e2cd81a310353c4e1988f129d031aac74088b4a0eb1964374506d8d56283a720c69d019a41ca54dc01700520622536c7011d692416381857f0b5e38d2480c6330fcd233604990748e8b107453645dd8b2214d2256c417084a2822072c72b1199024e83685b50772024c83b85e30aa214f47018aad1eba17743ac8907120224144818a1f142e286484589f30e563eec355819b01ba03943c889d1095a234c46a8335064a1ffc424815b137a0e841ce88b501920974109834309560fbc68e80be8bbb0ee42ee874513fe287c50b8a191436070426f85d30aba39023a2ca9b103a27fc50f89e313e607043a2508b883a10944fd50898b6e060c82f508785ee40d2525c42514952a6e20b8425153541b60f2906ca10b20ac2c98844a107089c7e1508183f607e41f3507f8e321e0a83ecd61005941ee31986310d7141e6023818aa0ef025483ace03141541ce104833b05790f3e1e783930de129ce21c8a72a0c7101483144e58baa1392035c06900d541c6030802ca0df1bbc44f8582812b41bc1df8094a0df07940f3892f20db380c4bf425b85b6096a747ce8f0a1d229e2ab86a68bef17dc453506b8e0a199a536c42114d91106229844094cb169c5325069841225ca833c629040d41966e284e6a0c71a243b750619e0e034a818c4f120621db282fc49b111a3c1c5448052a0bb19a481a50598f962972829c49509ad0256829809503ce41645a78f5d20b7079c49f50599282380c50b5053a0a61f5a82bc5d50ccd414e82983b903ca41565a7897ea0a702540f283b913011c9e2a48e130e4d41462a485e2a09f156435350438b6a178a24ec49d1f253b064a18a8d8a9a24fa100c57904021c0a04ac0951167079c43fc9371c06278a28cc8a1118d025643f809503ce079420087070bae1a9c29e8519209e15642a6893912861cb420e868720862a3426f87891d8222fc2c086d31165413e2008707209e1a1c54686d313e61074760504f8a7a1c1c82188bf118a27cc49f88711102154459b8a190b0222d228cc6a70a321564742c3b9125d162e2c2858a945f39142d1487f812a079c4a3856d8d4e156450e4519877225fa04ac0951436025428c81e512fd146604a8a1d13c61c142e985a708020ee44f9872d0d0e1e2204ac0950a3207944c24519812a146438281e703ca24bc4bb855920862a34464865910fe15b404b848909ad14660f28986812b3a1451781e7128a27a404a840120862a341dc88bf119619644fb8871109e14c477c841d08ee28a42558518945f28bc742d04f03ce3a1470189369d0b026438285d30b4e410c46488c510fe22042b78e8502ee243a827c1e71c06251a7bdc4371ef5410e2008cf48adb169c2e9856ca013068c8044e0ba086174239cc7391c15413639b844f1d3928e651c8476a0971cb43c4443d963610f47d7503794a60b8a28dc4df01c2146a0c9c4b10a9a16cc0c984d30c6e40dc3c15049864a3f1a823c221049941162d9854d0bc129ae15a82b30d0229aa821c75f1dda41061f6903f8cfe139a2c5c8810b15146e2a0851aa07b16b4381503b8b6612c42a684d4858b121416250398eda16fc27b4e7390d613bc73947dd8a8a0c8c3ee44f3891213ca7e0cfc100961352715c5ad1e0e38aa813c757204d064e2a684b10b66064c29850378c6618ac26950358e6e11643d5451989be14fc3698518a067151405d868b09e940c6244902f8e023e4a272c17909c9198e31586628e7f137c39f502d83de40ae02c839aa0531c5c38886689c831d447208b1aa04f1e043bf870f1ba9409604b84daa0471804309871e9d4717e475150218bfe184438f4ff78bf23fda7e4c6070c22))) (q (q (ReplayFast.packedGroup 6 0x415c2e18919118a06fc4df8881166e3a0c03d47cd8f9a07a447347cd8a860ca43e08aad123210643c586ab11361bb432c8da4867b23fc4868483122223847c9833d07e60fdc477871912290cf62418f931f4218442ff833d06521f0452f8aad123210643c587cc890b16cc24184850aa6134c26a82491a21297e241801900563e847c98719031110ee3a785d909be297a205cb1b11a213bc3db8483003200ac013802107ee10ec2eb840b205e01f24e2c4151f95270e3a990f293833e841ca8f9286130c2408940b99f1602e24dfc1c111d526f60f388e0925b1ee43df892c8f1f1d44355878e937316a420084e4936f3e841c98f92914b1eec27248718efa1a7a28ec6870bae137c29f88a50a3a21cc438886b113613d409b86ea914b1a1c2eb811f02561dd445284f4936b141c069499b8b6620c24b9cb3d12b704ac58b4959814a3c3477949578f5e3b6223dc47b21c925563d78dc692971154842470d8b9a14322fbc5f70e1924ce22e80fb213d1e2e2fa88710d56150c53e43bd85ee0d02049c9bd12e61e2c1de89bb0126079c4cd8a55081239ec25489c7082203744db872f169e26fc874886321d5024e1de89bb21d2252c04989329297252c52a84091cf612a420880dd1c062d3c874895712b62554397886312b1252e701894a877b26d44998b4f1abe1a9487489bf138a1a1c7d689c11d9a271c3e38f4f077a270c3908f948f1726f44b989b90f153b363a48eea93732d3c6af90e913663b344df89b9138a271c3a78eeb21d73eb44e04eeb8bae1a1c2a284df0d563dd47a0813710d213d2766c9b51265297e7758772936b2d3c2ac85e908fa297a4d9c7c71c1d1e2e4de8b4f12e626ec701878b155a1a9449980d7137e26e44e2868707ee2f44098809916b11e2e70189bb169e24cc0f389bf137226ec7d689330b6a178c29e90e9138e27044cd872b163610643a884df1d02218c3c588d30b1203744d987ff165626dc76683bf136925ce4b989bc9cab04346e849739caa25ca825c5a70e0a412a72ace551376380c8754e6d8bda07ba72ace55137925667d689589cab2d3c4df90f90b6620c44e28333138e1cac34387490bae16cc8748fad0bc6380c4e0853d126639b426f86ab11ae3dd446a81211ca943e64cd90f91c0624ca87cc1e312e508465448210871b1be41c650f7814a36fa247c035091d43d60dd81b70b4543ce013802b039a3aea878c1e312891956209865491531cbc0cd841d07e61d441a288a8a1df3d3c08b50ed8f523ec2874c7ad21ca43a2875c1e9126543a63e089baa1cf1eb452e50e58f52045a16ac2d500ba200c871c0e70fe62062467c507119d43860ab850701ad437e2d886b881db00d43458b8c807b00f407650dd90a21f9403c4eab85ea22ea3ecc0451d550dde49b8707128d05a62b5803d02d21bcc1bb87d89f970fd47e550db8f82233286cce830b9e39c286bc0fb1655371e382872b1b8d2ba6571876b15d143562288408911b1eb43d4452781f603bc783888d02b50f9641784550ebe168429381dc87c70f8c1f2505f830e417a869c7c90bcd170e3a7855d0e0a170c4649056a1a3141c79450cf8a520fa2866c7c30a620fa2247c61d091d39fe0e3875f08aa0fb2646c6430cd60b5c6464e438c3238c440185ef001138563db872b0f212c0e01a8b02912f18ac34f453b88ba04343d585cb0b9e14ec2cf81e0812b1d9404a48439d160bfc54947718e1239fa2dece150cea036c13843f183f607e41f8458b848a06f22c2c1a103b10f563a7870708020d1439683d50b7a1dc449088bf0b0a390a1eac72d07aa225c2c588429a471e741884a43978204c45a44a3d8162044a51dcbc302622d2a3a2c745147a290c20a8a3a947b104c20d8a3c9a43348469286c71a452ef6092811f15f92d165de81311689419639b85a28e8b105c3a24feda0ca1742538cfed111529be589813116f110a65388a3f085229ba40dc19f1035148e33b852309cd432e39587d49fff075c7ff50c9882611da250c6330a0a1a9475584a1009e1ea43be903ca17f42fc6e4cdc91aea1b1c6bb50bf9af2360436d8d869dc342fc7718ee119a142fe63a8c9704fa319a7f1c1c503b13ab601f8ead091d3f7601680bf1fb90876019821d0bda2ca273dc1a11f351e2e35880e31cf61e2a7bac6ab0a861d243ba889b1e8321c42fa88b50b0e1e2a52dc1c714b53cd653a8e7d8b9e3a0a6f6c5b31055296e2288dec8a4f14bc3d543dd8b6a06b439b845b1d06427c1ee85c90bc6168c2938a5a9c5f100423b4d519b1232741418cf28e07217445d457f9fc615fc381850b0b5e39f2645c79d06160fa2621c62f094d30fe275848e985309d43514c219eea08125c5ce2f08c9124e4a380958f7a02520becb8b02fa124c1bd836d18852e2e5c58c2119360ddc6424c2186de0df46454b8b9842308c1b88c28892705f461f837518a105f61bf837906e6354205ccf351e820a741438b8a801f0dfc2b581ed0c4a12048648207017242fc00740b98172124c0be50c98ad6203485fc7fb02f93ee6313837f0076081277ac035217e01da72cc61f0409323610d800503e121362238ef48f8b21347ad444988921f12629c5f510e21aac72c81d114f931160308ef29857043459548638a7e3ee2249c863092505ee0b4817a972b2e546228c2b06de3232622c37906da) (ReplayFast.packedGroup 6 0x1fac4488abd037a00dc01e8acf00762b0c0fa85610aca0184016809d1c790f86184803b071e2b0a184c5c90b8e158c2b2830907da0fbc1d1836486130c24559803b1586090401e8acf00762b0c76f8adb0dba2b62184c03b15860c2411f8aa886132b4c05b85630aca0d9c568803b1586157c184837119ae2b7a184c03d00e22b4c01d8ac30abe165c2c78309022e0f8474487fd118642cc26d43e1807a2b3c03885970b1e13642378a82861300ec1208ac2856f1f8c03b403d807608e4561403b80762afc56e830880772b8456c8309007600f455e82b7159e0f84403861903fa2b3215bc245061107f63208b9a807b00f4184891103fa091415982b50a123c9a01ec2b715aa00f456f8ae1061217142cb858f15ae134c27580411566143c2768a1689d707f4488830919b209d42b1855f1cde0efc3e9872309d618c456d42b7861200ec122830907c20adc566c233159933660a68147056519960228900807b244413a803b15c22b6430f837f040e0c2401e8ad50cca2b3412282b795c22b643208309008a201c30c891103fa157c5678b9b157a0adc25384c919171b9456b42b78c0218cc66c82b68ccb08cc184403d922209d401d8ae115b2187c1bf8207101e199401e4ae184960c2256ec55f0aca06e43e7c04303151b6640786651c350c26554803303fa1b6456783e1101e1f8c3e78ae115b2336c55e824d19160c2456e4c8b959e24440fe82b71d5e2b763698adc95c32b3c01983e1101e1f8c11a8acd00b204f403b4a5f859a3db23e7cad70dca2b640a0803307c2203c3f1807700b208d456646d9955200cc4888247065a0cec11783e115b22b3440780590fc61b6456b86db14be2b6c1578ab28db31b6401983e1101e1f8c48887cf15b617242e385c500ee1b1c0928add157a14a4645860702291b6601983e1101e1f8c4888ae10db22b6c3e7c2af156604c403b43e1922209d459487cf0c4e187c1b58adf07c22b626afc1590bc524466af8911006609145544cd180b201da488cd5f012636f45598cd1048a2aa4123891115b133462c781570bc524466d28cd10c4e357c1a0822f12220afc5668e6d040936f614b8ad29b4b357c2c7847d0bc933466688adf0abe163c2f2877d14e136862b1855f0e4533460498cd115a50f862b1855f07c1357e6af8ace9223157c1b5837506fe2b4455f89112125357e569828b012533d633786c099b7015c093807689070b2c2414cd9808215842b280a520e133566688ac9050e2b0a668c29904fe2b6a62ec58f0ba130fe40c87f301d12e3613c8bd085132e341448ba3050e2eda144c29d051233425c6cbbf19b20a1468a46bf8bf217ec35f4b038b3a1e842994a7d8b2e14b42e843e18c5a1c8a0f8c66b05ae3db471d81f087bf0f841ef4a5f806204d403b4a37946e34e436c8d3e946f1b243678d369387071c7584217842e081a184c0a5029614a40338308937f1ec47ba49bd8ebe422a214c7450851003e01d800e87ab1ef41ea499b806a2e32484c323121123fe2ea88fe8fa700fc3e9462580623dda306c30b0c19121e09f848684471ed472f41698c4a05a2041c0830445255623390da8c43188461f492d851a3d92495c7b91d8924a637190c2924f01c4581492582964342087c147021d00f6312803c923f1bd486348e1835e238248cc0b5207d245605a909c92230ee40c6444b88963f32486c7b51cf124260718e9491ff169c51b48f78a8a3f1a41ec5ab10791f7607187dc91df072c77648eb8f5e38ca1b0c7b506c1239e3dd8cf480ff01fc48f48e1810e420a416c4251ef520460208e9e8fa718a440882028f9b11ec230460d8f3a433a303c5d10b36076a2f5c1f90026009c057887a8a7742dc13581c503b9121e09e81311775120e095832b105a389c44a8b290bd62e6a168c30305a1110e4538b4f1f0d01f635d853a80f7155c7d54021a1ce233200cc02111fe006423390db137900ae2c988ba80433d1400cc07b11ee23ac254890d11d61f4c4778595038e121c22183330906245447385ab003200ac0138021123201f435585ff8e0a3c42241c48311c1110e47f87d311d6071c2438443125a119c486848300321834308802b0c0e17fc1e189b70e3a1af43e5818b123224443558dbd0f9a3682221c8eb038e110a477c8eb105e23ac0e384871f9216942d688ef102e374c4938925125210444aa48ef91d63f242d685b30b4a071c2438dd31256104448c87bd003200ac01380211b8e01f23e9c8eb034223bc48485b50fa524264758a5511df01ec47b48e18afa238424186b891c30e4c2bc457d890600640158189204215f23e9c4a91f911f362b58c5c8b871cf42d0882e890f121c2b08f8888931aac3dc879088871d7c75d4185838e110a03dc07b030a0f143dd87b5122a112448c418580f6243400c802b004e00842e1818500fa297c7a789150b5a24642f18a7f1212154c48341859abe061448845c38ace18442ff88e10eca1c74382874f0b4e01ec48687cd0f8e170a3e6c7650c1a17fc3e689090d3e1f4a470c07b122a266c48347cd9bc2241a2e1c9190d562192224c449138512166778cdb051631c2205cce919aa0a2c635433da17241aa03dc9071f1e241c47f890d067a238403d83f70f9a245203dc8e10a860ca43e085a70bb2006401580270042121448484df0ba61f3448a840b0e0a)) (q (ReplayFast.packedGroup 6 0x88e1118964867f05ac0c4422384460cfc395856d0e0e1d2482788a70d4e154429e87a90f5a0f0437b85d706c61db44628881107a265a37bc7070e9226542d588650d562882111d04f114e1ea43d686a70aa20cfc2b687070d0e088c3638f110b560f044ca42238d0e1c1c3a48583115e17d41118aa4867f0ed42b68f4f114e413c19f8687154d0cfe8278f4f15220f048278f4f13321ea41e0856d0e0e0dac3d68f4f1b9622c4277876f20c60fec504833f138d0d8e35587490bae1a1c26f8f4110d222fc81843539232174219fc33f1f2e229c1b1904f14fa1a9c2d6855f1da63c4c0648e2b02aa40440c4824d003a05ac1da835286c71a9c2a885ad209e157c71a8a8906c63e847c9860b0dee29022b6cf970ad929f62d68ff120f620fa219c5b5086528f603485970ba229f451e4ad78ac2278256ac36502f92b4e0fd81f502f915ae200856a8ac315844f540f981f213845694abd959a346413b8cf086fb307c1be8c809567157c783805e8817102c55e827f15652af655e8c928f431e8437a873a95a7004400d80d895a32cf413f8b32959f30d413b8c32959b09fc145837918612b0e2c885930cad2afe3ac83ee957b102c13c8c78956733a413b8d10950f3b845438ab304f20a4c6374ab398fa0a1c6314a879dc23b8c14c8a8686af0d5c7d8473f86aa208a2ecc0a904e10a560128f848513176439f427d851209f414a827b17190a5613e8ced05222eba13ec293052a09f45d34aa98046005406c47338abe17421aec6130e6600b41ae86fe952f005c0148190950b0074008819095073a2c43d42118b62084225fc0b303b1084646182110d7105ce00a8173097d29de011801501a129860098f2e94a3010c0c44a49863205040938b8094830f5c8558ef0805700ac2f2475b8eb61bd43d549c3838e0fb24ddc0e3149526ce29e90429223008c63d48a58f520642451c89b0dd5074e1f381d307d91d1645187748dd31f2c2f34433834206f2216c8a30dd109b6137891504da072c2e844298e8a10a4216842708662922216c42d148922462cc8eb8907f3e4c456903c8ff711544e147f986060184294814f0fd702bc08947d78fae108c2128a408faf29dc2108a5086bf01cc1af8f6c8f3f0a041428ac68f2f17e47be41f181420a040f84795806240b23aec2fb02b51c2e78a818c8cd31d6c3ae86691e0110766b5841d1aa5191e74f80111de511160088e68883b0f4c67944178372056a1ebc0131c990d8e7e79012838307043e38a5d06c611120e0c36307ae07043af85cf13fa27844be841d0f2e191c4f88195082d191e0e08363077225f220ec1c106c629744be44179c3a26921b1c1c106c625944f0436386c60ccc1b181b107ae1d4c3af8417031a1c8432389a303c6107449d46478ea6105c39081b1031a0d8c1eb874707f616ac32388a51359191e2d583fb0e8e107445290f0883b1c1c3e38e0318be05e450d44179e9e0d8e0d883d703821d4c3af89fd07f60d8c2d683c31cfa26940f185e50c8e24f21b1c1b1031a0d8c0bc8a1087af1d4c50e8753038226cc50943638e422a1462841c18ea607044f583630382173c52e8797012a38744cf43638fae173c74181c1012a267a0e0c1c10b9e3a0c1eb87d6838307041b187970e8e29743d4809512e226b43de89b886c70d8c0e084010ea61d6c3de87070f2a35a46b387210e3e16b483d862d1aca1b1c6b143638e16173c1b18e83083a07043af8417012a07a435389310ab2269a385c5cf06c63a0c20e81c10ea61d7c0c6879f0e4210043858c5102f2105e4bd841712e11fa632784ba8f3f281420b89ac883b0ee41b1c411038210043af875b0b9e0d8c20e879f0caa1f5c70e89a08f3f10743af85cf134610440ed81a10fad10763af841d082e27ba3cac79f0f2a35aa1ebc1a114ba1e5c0ed41c18ebe1d4c2b5875b140e07041b189f908260d146a4879714ba43b20e0c7530ebe1fa42b587c10ea627643a9875f140e10543a3832108ee214c41f87eb1ad6116c1d5879f135e331c6c681c105ae0f5a3f5c75308ce173c3cb864b135e079c46689468fd31d4c2e784590772261c0f2864b135d191e3d688cc8ad70fcc503456187ee277a275c54909c2397470244cf8d0e3e7c7fe43e18aa2191a184c4511d190ae634c8092841f13247234207a056297a0b4c2bd012504ce33786310efa1a8201ec2b9012500ee3138206806f00ec5618309071e00dc1848ad300762b0c2e485c70abe2afc0b4803d08060fdc1c2839107de2b7c3b58adb05623984530856b15a900f60b48133157e00dc1848ad3007a2b3c01d8ac30b92171c2af820913760a4c1fe8adb1cc22b541c2839107de2b7c2b58a9682d300ec5618309007a2b3c569816915b60a4c0bdc209012505a655f8037061200ec561855f1cc22b541c2839115a205a456f4037806e04ce2af81168187297c16688e2806f0c2401d8ac3041e157c2b283e103162b4c55f85c9061200f4567803b1586171c2af838507222b441f78adf09d62b543fe8037099e13246458ad8806f157c01d8ac315a62afc2e48ab306120e1456885c707de0e4456f84eb15aa3a242748037007a2b3c148836b155204cc06187e90ff206cc0bd44eb8ad605a450283f714210f8601e8acf15a62acc148830906d600ec561859b0b1e06c41f08abf006e0e14568817b0ff6) (ReplayFast.packedGroup 6 0x3ede2a18a0e9ee33d8476b4a8395262a0a522cf7114893ea62a990529b831cb46e04f9f8d56260a7cac94303ce26aa7c7c4df1f1d2536212894c9f1f2d7c278443d883210f27c5c97f1f1307a449f4f859f0a380c50e4f859f0a261a4b4c5b309a910c621889689f0f121c5a1813915f93e160f489469eff175c511413b825e04ec57b4b79826a2de27bec42513393dee4c38f77812a25c2471c8e304353d160128f449eeb00540238ad4874337541d04f2399322fb416d8c669db32fdc1408bec988b3dd457f4491806a12425e6cbcd02723c8a327c64f09b5051e0a38c448d771aec00c81f91db12f365e6813116a91bfe3ab86ff1ba93dd659a8281164d3d965d08bcf15fe266c5e54ceb99d60a0464a4b038cea2c0c7ef409b8036026a75bc52512310a365638ae3051a2ada581c75904d914ce2998b03096e3ada7a2c02903991e7e01b879f156d0e861d08dd701ad3d0664a8bcf050233aa73ecc8f19ca0a045e448bb8a1239f234cc69911752f5e14d8bd69e7f1bd47e74ed58ca20bf41a842d185a2095a714c0111da925ce05482a51c511b0e2e883df01661b0a4adc97312b604945fe4f3399d23cfc5e64dfb8c8a14a46fd464782ae0bdc29486469e5f09d4068403180b200c2786cf0d16fa049457f4f21922a0fa41a88f611e413c8e09f8afe9e43193c29a4f1b80ce1faa677cc99050633ba776ceed1afd3c4e5938b5905062cd2770cee11aed3c3608f8131162d3c066088b7d05362fb2778c29b17913b7e76f8cc09ddb32541418cea9dd72fb41418bf69dcb35dc649829b17993b8e648828319cd3b86674828319253b7e6308283196d3b6618086689d9b19141a84e4792320d8c7234ec59c7a284a75fc095126125b63d48722869f1eec4b642d1869e0b42625cd4b19260dcc6254ebb854a2f1275cc19703c13ac64ce80df126900c60188076991b38c4646495b827a256a757c1431aed365e1668d969d2b0bac33d8e9281d3015c09480e89d270a8475f4e7d82ae0abc06b4e79800a01da61fce43100e080a539c09f03fa017461f4a4d949a29cc54f4e6d8a523a4a735c0fb08ba3b92734c6ab140539968368a149cbf397c7d48a09083e27ba72fc9fd142a10ac4f84e5d81c6283a728ce5d1ca2273420989ca9cbb27f44e7842713e139067208e5d082a108c5044e5d939a10644ed4e51882a106c4f74e4d9c9a273c19489349c9b0c8c190893c945b28b435586ad13a919f633e90bc81bf037c07089d4945b276c3578a2c9c930a045eb4e4781b609ca256c4ad13fa10c450a4e41939e27f42178a149c7b1c14508494d883225321a6c34d134a24c40f48970869b0d3449e81e5125d38ee4a389af03c6261a719d00b1cc938b67c985050d4d16e62f585b8931723344c54e2b831242ac8004e1f808239240684dc78ce63a6266bcc9917a60a046774a999b8e3c5a54ac55f19ad29a63558a688d632a6454a416b82d63c522a0c6b10a82038c7db4e1b8b2a3c6a426c4a907851ad60d08ee70d69111e223884d021a3c8270bc3c120b1292e11181168f8b1f145254e058e5a066420d839c92c3105451c495f806601e47bf8dea8d7f29944a244e392c2257a044c08920f90e860128f32842b004c271419d842a06741d044eb8d7e13aa6c7c41f08912b6670b81d890af215c59b44e389c63a3a4dac3211256108c5984999864224ac35690368f4306941ee845b1331171602589b4867b175419e45238b8a148a1eecad907b9187632687a08ad717e46c745618ad61582248c61d0921358e2ea8d6280571f0c0154deb806617c2408c1471021371e1c58fe48c4300d4310492d8c3e24b2508c1171421233e02588ce9b7b3b3c85044438aae110a19ec7bd067936962ea904a9ac71ef483542d581460b52421c1f9108513962d484e48ee305e43b840b98172024a1eac41307a933de2d682bd056a02a48304cd9858a136a66bcdc520c12586209841b12c1331e28389b69917230c4e04a35838e1d7c51a852f2099318e22e86688613065c18443e5838e0f92293c0fb18c6149a63ec187093d31ee78b86f9001a080235ac1a508ae2662334c6690d690fc68628ddc8613071c22883f1061131be2af907b1ca1318e0fb81f90619317e72786a098a316540ec40f1803203c2451c5430d561e2c4514c31865a40125f0c10d211d2ebe0e384511bd52e967ad828911a12e6e22b864a8d371a6c67b47038ea62e943c0877f0d2240a43814b8d8c66135a570c45d00fa2a4c00c8a8280fb117403e810d0b42077a45dc8bb0d26217256fc45d062512fe36182d1097d2b6e27e85d092cf181456d495f92ce10544af4add88360b8a56dc60b0d812b662da845b1d06436484f8e030b92391471647d188a61f0c6f190290fa117de395892a81eb03d4037434b869617da553c4551dad22460e387590f86115442288911bc6164c2cc87351e72387a552ce4101252a463e185e694fb18640f74a698a7e1342533c45b035a1cdc2a98e8321b2077c2e485cf1c8a29d42ef85a2938f3c8c15a45db8bb61dd22e5c5cb0b9a0faa4ccca931d16077a4cbc0c714d1265628382bc9123071c22a8e6b1122378a434c6ab18a6299a432c1e912891bde37b8865192a0a745cc486585320a6c5e746f797c232ac14b8d7e8adb15b4352828f012515b615e82b320f63fea1b1c91907bd))))) (q (q (q (ReplayFast.packedGroup 6 0xee447488f11cfe0f5447a41d383a623b21e9c3d311f500861e9802111f5074e3d484788043245c23d81d309f223a401081e511c9008647483d30042079c46e44f989f223b218dc7b707e60c6a27cc4f90632183c0fc81f5002e009430084790abe16b435387a90f5a1a8c485854d20a2034c41f887101711a8e46e81f903ea005c01288a30f161a0442980b908ee034c20083f309fa244c7ce88f489f311e4827890288f307d4014801703f6064423c817c88f7245c1e988fb03f207ec20883e7083223d20e9c1f903ea07ec47682b503a611ec27c817c88f7074c23f81f503f20ad43078029002e18044528a9715361a9c28486a30fd611ea0e9c47f03ea07e415a81d3152e16b439241d383a623b2392c60f0c02178c284869e89f31df443c447f83f207d427c8ebd01250ad615a87c688f3184c300872287a7184c0fa8029002e18040fd88ed07a611e43d488a50e4a05f223cc3d308fa0614049860f03f207d430086a1150d0f4e1e9847908fd21e6309860112d911fe0c2809303f207d475e8907150d0f4e0fc81fb07ce23d44768185012607e40fa81fb07f211fc43c83d3171e32141418ce1120f405428490d287a721e4476818501260fe40fa8029002e0f4c647847d06e62294623487991da061404983f903f207d4014801703f6337c6338373186611f4452447f91da061404983f903f207d40fd8a8710f2337c633837508fe33c243cc1f903ea21e41e98c7704ee323a43cc1f503f621e21e0c72f078117e62fc8a7889ef02dc27b48f3803207e476146fd8eb242b215dc00d202e1bf43c1427d852e31b200cc0191f5a241a01ec27d007902e615d80b881e303c40ad488d8e56246a3edc2c50fb50c260868f571bba386c4b1426784ce0c222edc3190bb619da43ecd5110fa32cc1438c7290fb09fc14c8d02907b27fc1f989e289772d3c25d4835875e0ea41f3483183ce269a3f5ce030fd5208e0fc8ed090030fe41ff89fc8fd71df434e84a521bd1f1e54380928dbf08046978d370d9634e2100c2010db61b4469f4201840234c233bcda30dae1b846d845db8da61b946d4457d8daa1b7c6d84439939e285421c89a48a470a1c5f544f389e62dd414e8bee89e70a6414b8b8489cb0a14669432f851e0cbc54344b78396098c55f40f181fe03c206fceb101be038c4d5449f9c1e156a23dc025002e034c27c42bd95123c1c15e44479cc61ab41918744884f1a1c2a2843506461ab439785da878310d42a043b58b5a1a9c35c853d09e50e0e719827286731b6c689433382f225fa0cac74f03290616525818483a7408c569419587f613920c2c117076a065449c8f9707820ed44bc85ab11e206144f788f3022e1a9c2d6847b067225941dd89f9096e074c38389fb1dfa078c4ab87af107a268440088b1150613bc1058f070fd5065608b8f97022e1a9c2d6847b078225941dd83b5030a3c642be8a81088e06540e9888d068a3b2451983fb0e0e3bbc2d5872d1b9635244d889211162109c2eb88371506289c1c18177093d074e2d68a810afa157c19987c703821e943d381d307ae43042e886770a4613ec42e84fd041a3b4a0cac345130e06541fd89711a920ccc7b54447940e24ec4bd87070b563d3c50481e312ae3c444d184270d52111c73448179ab20f2c67c45ff8d5617fa400c427085e272a3f5cfdb0edd12de4fc89ef07f62772213c4b7084e10d450444b7939a10ac4ed447f8efa11fa1a8c5350a6e12dc1a84761871e241237dc1b914dd17fe2d385fe8ca714144ca43539f5a0d4a2e5c6fb2005088e0cd8437100221f2013c0270036004c01184b8830b045c2d68831022e22340c241a78bae1db20c2c47b022e1a9c1e0896507760ed478c83e7049e097413288230ca63c641f3825d04ca208c2e585ad0afa088c19c81c7030a181c40b88350ec206ac0d38f1d219e1fac1058f1f0e4e33da329c223151e194c4d0897903c624e2329ce3b0e0e1d2459886530b56394c4ab84351339194e4b889750ca6294c7e94b319262394c4974a8f951e2622411c5ad0afa420419c875f0f8e208c3d38e671d461b0479f885d04463ce483d8cf690473c5c4118f14897342047ee410b821612e206bc27501ad12e625c8082938f271c15e42018d8e34ca0e9c5930e6208020d3d081038e069c0cb826303a508261048396929b11542e18f711cfd10c64a6843094e704845394999884626624dac7b913692906807820e938b0c0c6fd40f981f238a2420c2fb1e35084640e82108c2342d45204173804605ca267c7bf099d0d76308835c8cab0fcc32a4763821a006474542698ec609a2413c3351e050c6e5988b1a85c709443a8841506361ab473188d111aa210441389c505c606fc7544b15926a04344a14225844a093221dc5d708752c462eb8f8e961f2c44587837316292d7e4aa8a0a95471efc48444f596be13d254fc7c1153d10f63db843c953f1eec3da8aa2948f1ed454f48c18e0a175453288c11dfd20b6523882c967f17547bf4b1985e60d02580c4c90d4d2bde5a7893e951f25240f189b094df2a3c5de8a6e951f04f4095813715ed293e2fd8f08823302bc17d81189323264409b813d160129165228b01023e2c62522c131024a2dfa4c8cbb902622cfa4c7c157068125be4c8842b131d20b64168a4f151d253e4b784318862253a416c82d1489) (q (ReplayFast.packedGroup 6 0x94419d4a49835a20bc53a89bb1492435c4e44a4988ce277c19084151a1a1f0c56b49bb8822116c226845711db278c4f689df0ea227243dc8fad13ce3d6c46a88491cea15642a9893713762792446cfa501151ede3db888c803307e400c44478f62111a06fc11b01bd10e64ed84388d870124361482781ee209a18dc41906351e861658a7283a7074c3d046ff804223b2362c1d30d89172e01f906683ef07dc524426783f2099a159cebd05650ea61d485ca85c71ee417146c386d63dd2299c2b90dfd0a3e18086c2821314cc08441738aca05ca0b4c28f02d12b1e5688b2286b339744e7435583160e5a0a0c35506b20f0a09dccd5006e2bbc1418ac68247018447940078282001c09d81231625276e5948f7d13b5337646689709653108421189b082832ca40a04cb9877e0d3212dc66b0146096a524c0a500ce00b209dc13b1492001a09dca490275099e3228266996720044ef83f513c12e06130830e85af351466e82d719792de665c82cd1a0915ce1e181b9049904be2b98720824704bc0918afc965304a46594141970205045bc40bd817a2ca253ac1c114e9290667b8312915b22b42668a4099ff060c02943b18e6e0ec267cc85d213133de1d5831099c3098430a4cdf82fe00b2669c85d0f4925de4bb81e9126d32ce5248b81023a2eea07ac19701ea00b2655cd411a6a1b6c69d439f838e11441cf4a87950e061264eca1f0d56286236fc19703b119de45387fc8bb71b7c2ed86dd0ced32364f88a1512fa278476489fc9793195c30a4317862e27f41fe8a12951f34345e4827b19c90c5e20183f5140d0c5622b899684eb0c5418b85bd0545034613a80d0931f09d454745d984ea176238fc2750e3d1bf613a86fc929b09d44c744b784ea25320e4c2750391024e25b8092857b0af40494a4d949a024a411c82301250cbe13a832e938f271c04946538ca6024a013c027012512e625c8092830b061404942098412024a645c2751ced32168398092963309d458c4c7784ea387a52cc27514b131ce13a8f208dff1bfc0494b0384ea2c0a323c2750c8d1a3e13a868e842309d41084c6d84ea396a2dcc2750b712ace13a8ab298c709d47964c319862024a34dc69b0125317e13a8c5e975f2ebc04946998d32024a31fc2750c7d017e13a805e955309d4554429584ea0a5207cc27501f11e5e13a879685a709d416949c184ea2702136c27504d9204613a881094ef09d453b417384ea05ca29dc2750a7516f613a85bc826709d4099425584ea0952623c2751d0d2fbe13a90e0918709d446143bd84ea0ef2535ca6b0125128613a84a094e309d45384a5b94b6024a5f3c275215924864908092922b09d448a488b84ea222a220c44101252f5e13a8fde89bb09d426e4bc584ea405206ac27501a92ece13a8fe6920f241c0494bb184ea2f125cfc2751e612dfe13a8f4696cb09d47b04b3184ea3a7a1cac27507291b1613a86c4874f09d41d34afb84ea37e23ebc7d701251a5634a80928d271a4c04942b18562024a156c2ad0125082e1058092854b0a9404942ab8556024a157c2af01250aa61548092819f033c04942a7854e024a14fc29f01250a8e151809285430a84049426184c2024a132c2650125097e12f809284d709d4135434184ea0d02198c33101251a9613a86a481b309d406c427184ea09c2137c27504dd0836106809285670acc04946a184ea1a8219dc33b01250cb6196809284bb097404940c5818a024a064c0c90125098e13180928d3b1a740494ae5835a1ce2066c0cd01252b4e020804716b22b060d98c4e868f11641a34893883e224a068ce2901a202fc05483ec95373f8c0164a97806e2a5c13c8277158d2a5e571827f15892a3e0a98a58950f0eec08b827519152a0e541829104f22bea541cafd050a2cca540c939068a24ea53cc6191919294e7c0820484cf19ec30a40198032099a526c019204d208e00c8822820b006408241038032040a4dec019213512e600c84b8932f006454146ff80321bfa1d0c019074114ce00c853282130064084499580323ae2044c01901111ad600c86b492db006463147a180321e82293c0190a4d1a6e00c869a8e070064381469980321a623e8c0190fa1259600c899692c700647464669803219a2045c0190115065e00c819690870064421481b8032206a4abc0191379248600c8dbc9237006482e4917803240a2489c01920ed242e00c8d4e920f006470843b780320eda478c0191ea102fe00c80be91db006478740ef803203ba43dc01910f523a600c8eb28d6f006435b475780321d5a42ec01910b91da600c8768914b00646f94879803237c2438c0191be91fae00c8dd68faf00646ea461580321852016c019005911ee23d8cf317660a5c63947c78f8e32ac13f8cfe8f8f0a641438c6c87a73b941e98299053a2e5a392c27916410df61be8c74880b10141ff8a128e3f024c05c8f47051d1a8e08f8c068c0f2b945b28ac083ab3b5c30381d51ba5184e3eb8a4c89f331c414b8bb088f711ec13f8e4888f732741428b9e88f311e464e8b9f053a32ca23cc47917ae362223cc299052e2f9a1e9cca5052e2f720e9c73703ee07ec22d81ad0761008630981f50052005c30081fb11da074c0c4817d0e3e00a400b88ed03a607ec0fa818902fa00843e1887883a723b41e9802103f2074c3e18913012a) (ReplayFast.packedGroup 6 0x3c478f87210abe04bc044829f0266097c12e869f2182223c2f1429f872640d43ad83c305ce0bfc37d40f18d761e8a006c1bb07260704390855f025e008400683950c720a7c11f822d009a3cfc152825f068e0f0c0db817f0b462b84078802d00d229bc044c931092624f2006c1bb07260704390855f025e0084559825f04ba003404482bd206a0f0c196817f030605a457081cd138e2b6c82142bd84ba003412f81bb07261c84097802105d60c0417e82bd076e0f0c2b981b702fe247c3ed8dd8876f0edc1d8408984ba097c0e08021066205a415e80cd01121cdc81a8459076e3dca044c55f038200841e181b9036e05fc4998089039a042c25f85d0956706ec1c981c10e4204bc5ed8bdd206a0f0c19a81691eba2aca5eec39303822f6c0dd87211fe604bc175830102d2011c55985d91eba38aa5edc393038206ec09780210e42157c631816905d20b9c17590350f560f0c2ce817f0306020c5e1c02d177b02cc704491b8c621df4334885d1d550d1e22c891b076e1be41d841bb8f860e4c3a98347078606ec2f24bb990321fcc7b7488789be1aac29f888711690d560fd801700520d525d6c4f90d9e09f2523c7ad1c1e1f045234ba99176179a5aec5090bcd2d4e678828117a9189e31386291b352cbe5978ca106e2321a597c37b06da355a538ca711cf92c965a98b27165e0dc45924b5396ba2d4c1bd8b4c96bb0db41ba8b5c97330c9c192893c8577377c15d4b9383ea07e415a4b77a082174259ac5090d4907c664d8cf1198a2d740f88bd48bab175448e4b2d941a14fc5074a4994922eea594c54315391e966f187a50f2319bc42e442d885a1e424ddc0b9047200f24a8c56d0efa05a24a7c7c31fa924de49b8afb050e0a646384431886225444a7427f9e2626ec14c827f16712be6584829915f12c8e49e80bb14192c860d081d905e638720e2c1c50202076257dccef126d14ee29d8afb053a0a645c94afb9de2323a568c47d06812b166bf899b1add1b6664a8d6d1b06313436c8fb894cf055c06b428d94ce0a34148829715892b3e33d866f056926e649d83f707fa061449e43fb87f627f2233c467078a24bc4a3874f07ee07943de893115a226e45678948937306b44a387bd08ce24bc1d9882f1372251456c822107612b662d68c7a95a3119c497894703ca24c43de83f711ba24e420983d50e5a35ac852833d128a16b4353899718fa417c3e5807d0ab52b3e20c87cb1ad52ad6030802c8f6f3ef43db45c78abe2ad45a78e888aab165c2c78555204911362e485c70ac615941f683ef089a0d920f0c2f503c12ade2ac834c956b165c2c7823f0482136213dc03704f62adc13c8ab484f70a1413d8ae295933ed41c78fba94eb09fc5584a7194ea31a414b8a7094cf299c1464ab990fe0a5c5f54a759cfa0a1453849e593ca0a041428c2293cb30cc14b8c1c89cb27942724a73951e27945dc4a719cfa2ea413f8b9294cf2ad41458ab09493344414b8c7893d327a487244f999ae13e4142827f173927b67cf898893d306143e486a48e4b2b1c145872493cf27b44f489e703661c963928b2293db27ac4f681b3159d27b6568827784ee2cd24f5cc2303662c9a4f4c28b04fe3c124f3cc1f04f230724f2c29104f22ea24f0ca4b08fa061415989e113ca1df4352850b111619c454b82d31f4229c2242c6e50da2121468b827f18fd27961dd818508fa0acc5258a7713c2279c1e889e493cf292c0c2847d13c20acc06b850920852796159857f022d278623e82b481a31d6406844eb8a921c9c35384ea8bd7135412484d28a77327c5ed82971ac9075648a853b0bd62bec0ea49df891e00d486e45b985d23b5c2dc406f8b221654037452397f23bac14c852293bb3b844e4c9c9050e0a6463549c999f609fc65249bb96420a1c59645238a462fe24cfcbdd050a33ea4c6ced910fd1f1e79780a71b8a1de462f427d9e8209f414287c692ef18c462349379a02361c13f8cae91db2f946c38297195d22ce5778ab9052e2b2243fcb7716ea09fc5be47c784fe2e6206dc91507be036a135c7c71dd9036e48a8be701b609aa417c1db13c109f613e8bac8f8b13cc780478f81522962351c50901ad13463518bc2897f246478582b485c7046c06b42519f1a2be20edc1db1166267a0efc72f1b1d076e0ed90a510fe077c4e4832103b6277420d85b504a227b452a8aad13be27ac2b087bf05c6279c82889e514721dca171c909097d09464e487b904a2279c1e084be84a33eb44f141df83be279c2da898d0bc5077e43f8329023643544ef81db13ba077c4f687b9155e235442481a1087a278c5a7890f01320cb44f28a6901ba2b645de41dfa1aa277c0d081db13ba008422e8d55132e27ac773872d067a27a20edc251126e26ec0d684a903be277c06e82e3021a279c2a181db13da1ee420c878f0d56235442484d1097f278c5a789e483b729d43d681ad1376076c2e78e710d52077c171908704a224dc08689e70a8612a41948b6d13d61584688851d14ce2792171c2e313da09441ee897685c712a44ef89c9082a1e1c4764251937606b4010846704a227b43dc84a913be10643a880ef21ae076c0ef89c90b9a037407e83210d5a0b8c4f383e901921f146928d6713ca054456b869d0a2109460d6882f1492070473889bb035a277c86b89c9082a2db42b084bf19ca))) (q (q (ReplayFast.packedGroup 6 0x30440fe804d00e2325c15a8169019a01cc2418033007e2d647a68d6e80e711d42368d891aca0c041a44071809a07f40a68c111a2a01c45ac816302b6233c1528d6f19da00d472187df19b501c612181fc809b07f4026824b16b101360fe8645029a304468a82cb00ba046c038816302b6233c6b7803504b201cc0d881b3189e090464b82b5159e15cc3148bb1078a0c046b2846d03a203ac403820506d601341f086bc81d71fb442580ea84b307f40a6807102b619146088d150596017408d87df0fda212c12082b5159e15cc5d883c50602359423681d101d710fc07587870a2a1af20fec14d182234541658d7f03fa206408d82c919da190416a803d056a186441487e3072a05545ac825906560794000425982aa2d640248d151afe046c12c8d6f0c761c521cac63d1a290b2668a8d7f05922d641ca81550c7b1b946bb43959a2a053460881fd10321fcc165805d02362f4404f87a101ce14540e88d6506020fa43ce86e31b110b26038867b1a2a053460881fd102a20240ad816301520b242368d65060209bc75d8deb192d0b26054814d182207f430c88290596046c19582591ade141c3bf414d8236053468a8395029e052c5ac803d0cee1b9c736860d16ca14a4265863d1aca330423680590592238a373c395029605340b4835f84821272166c059059a0d7a33bc395029a052c01e8d151b1219dc36a8d868cef36244e286e31afd0e567018d77029a0e546bf8d150dae361c33b81170f5a0af407e80fb14f519de6bb8d150dce36220a6c14d02a20cec5b28247217d144e1178cc0829b052405c814d02a2144c33b823d09ad19de0a480b902a222cc0a88149169e144e05c85131ade19dc71a451397a235dc24484ed0a26285a459c6a71d1120160aa8f6302d11dfe02580d88d8b3bdc3bf8977129d19fe229908112ad01963628e7f0ff6071c22a875f0abe3c6447785d10e7e245433f806500fa31f427341eb83d61ad657b894083d725243da81eb126a108c821872b0fb60ee44a190a901ba218a0f5c94921aa24ec58d90d5127606840e781b10f6a23744698881077e20bc1f981eb219620144a2893f0fc21ad404c890f000219e45408b4c852320ac249428b9e6e29241458291172d206e63c836d1a11158654b82d287f702a40538a9708d101be0a4815300dd03c60788c4a86b72d940b1429d95ae15841fd429991660a6414e8ab086af0d6c1ab45b190e20f9c0e38464880b16c4783881a85af2c7c62a8c57133630ba077c0ef080905860b082d6832f065c7cd49338082029455a457d946e1b8c2be488b911636dc6d986cd1a790b3e16781d108da28fa05ec039017924a65ba8b7306e62dea48fc2f90499222e4948d430d8e1b746a343fb87f6284a3edc55115191806300860f0d3e2e4a3e4c5931d351f1e6bc8299194d1e8e6248c2d189a03b462740d58a0e012c06a475d975a11ea350c6750d411bee08b90e489431bec353855909411d6e1f48a2d09f11c562ac855709491bee2d68c6306820aca35dcf33133e0a741438baa886f28544f88437134917660dc89908ae717645cf816889cb1d4c669447d965224f219fcbb10a6d045e5258116861b1c3c38a8614822f045c186847d150e05a4054818518da0c3423e8a8702d20cfc0c243498cf60d2225fc291161112ee149829d15f909e613c8b38867312ec3708338897735d436e8d10893b34546bf86d31b0d045e5258117030a11f4186803d056a035c353850713810c3608b89e9030a0c3433a87c90d42222c24e430d830a27a4186847d05661a9c28289c088b30c9c7c34417872e0082202cb3110f50c364f485090bc6163c0c28a4b061a27841dbc0490c6a1f1a186c9e90a160c340548185149631b2033c06720310ec67448b4f0ff90ea654784e514e50e5636d86e51a290dbe09f892e868f0dfc61a433f865e012c186cfa1022d086669082190dba1b346c9421984323642163c5970ac62f22160c799145d0af646689a6853f0b943ae425980b200d403b831d14fa1f7a10cc6d31b2906ee2ab8e568307060c66f416196f20b1c1608cce82670ea4748410b88b6042a097c85d0f55042e0d683b0820b410c2f3834d0f5a262a078c0f118820de464440f186de0db46124019838e114439f801907d90226202882e80cb065c4b1404d808e42ac85a81c1176617447158453122900360dd83930e4207042af800d009a01a46e280470042022415a8639045a3cfc1a383c302fe00b4032830d06221e7452e4089866a3cbc1964069817200f41ca832c809b06ec1c987210abe3a8c7f981c1025e0084318885d009a114c22c845d078606e40db817f0306168c078891301123fc4085810500d212ea085ca6f1e1a32cc19640f19b8a430401685d108d2042c785404d872606ec7f980210c62217478f8721001a04bc3ad866902661a7c196804d0a121a9a026c55f07260acc11f8241045a01347d4830d1c8a168c0db833e801b00341c98021037607047f987210abe222c151825d04be18c442e80f10432096478f812f053e1d6c293830321821a7c4478160853f116417f8417078508663188219055204cc67c4259872607040dd800d0e42157c12c82d3055109661c981bb001a3c7c3908259025e008414f8ae108ba2a240218cff0eb60f0c1818b2a853f0e4c0e0800d0c6206ec7f9802110ba) (ReplayFast.packedGroup 6 0x1e7c1428a74828f2d3c4f14145948e2d7423d410fa1de043a093c17302da05f2087c10f056a0acc2848a90821f043c010805b129e42c4348891b06823d741e1410f821e016c08bc7530f861b14015410f80b622f41a0410183f6105a06ac2f507d1033e20883e708510336353904320f1019e4a7806680b71a7405c82b50d3a253c0c28a47169e016c5054073803a3e947798fa505e62a4a033cb4f0a921384393905109d60bdc2ee405b969e03340268b4f019a24fc5a781e920aa287c5a780cf016e13a42da81a12086414429e85071206016c20884190846374c4cb89cc80b7286464e83191c2a1e2c46a87f511362124376832d07d22744071851f028a016c4af89df19450136418893e807f02e4066855704d624dc36889dc8067071c2288dd11caa3ecc080859b16ed0026139885d0e790006000803f0df6019c49e40018df6002401f86fb00ce01342088033129e24f452389491c2a236442784770822013401f80670df624f44a48d8706322e64726830b060e0c046088cc119da0ad472180730fbe08fc0008b58806700fc37d8067009a361c01987c1069d01ce2d5872b1c2a079446982d5110219043a1405d822e1f2a019c5691b1100266b2803f08da34540048341048e091411782391afe2d646608c970c82016401985f10c3e201c10e86190836086a004c46d1a2a019c0268d87057e0bdc17882eb1822330467681d100ba028c03980e70fe21fbc44a8e390012094c2f78413043d01ce0268d87007e0ef4608834105d633b41788cc100ce0b5432080d480e300e42f8406780ce3454087807300ce34540268d87024e14a40384127824e01040398067172601346c3803f029a304403089331e4e051c16c81c30aa60c2c70e8e6e829b019c0958d14824f01cc0338d15009a361c5e8803d02421fe4608410f827a2d62039c0671d5e3452038c12b1821019e033807116b1019e033813117a101c60388c1100ce01346c380730ff208ec05c407380ce2f4409c8d7680cf019c6088071824a0532033c067009a361c3238d77027e20445ac4067829a0aac64b804d1b0e00fc09f81251aee304417b8529124a25646b784e90fa50136033804d0d520d7a033c239009b01cc0b482b51a2a2e4c038804d007e2bbc0c4810f1982019c093893303ee2d640238ad3027a10cc49741279082149403381791525043e0c4812700e605a4026816716b20554087416780e605a468a8071192e297c2f6816682ab01cc0938189009a2e4c68a816902aa359415a807115de051c292817882ab1044236815516b224cc549810e8313049c03982b5009a0bec17f8cc11aca3454236815516b21aa4125849c82ab04f4061412780e6345401f86d51b12045c5cc407380e6049c0aa80d482f302bc0eb83df070505561228b59192e37ac40787e302aa144c5e8813100610556039824516b201c464b812702ce0a844038ced14f2144a093c03f01831bec1a04073992e0afc1228b59009a0bbc6608f6d102a202401f807105d202e40b3807310321f8c676866b0c8603046c486cf01ab091c6bf40c19ade1204430880900b200cc0f687ad048e35fc30f8e59158a12442e9888300f21ca43b840738a0e012c645407182aa34541238dc8809b01c468a8155182201c468a80c116b2049c64b8033009a06c416681891981013660880711a2a03045ac8127192e00cc02682b5015200fc497807301aa35bc314818919823084636803f189e05e47d08944831301c468a86d3046a35fa039cd1500ae1aa40b388070c32365c0398cc082cf37ac1018d7f119e35ba060c0711a2a0554026804100e20ad40548d151822325c01f80c1198201746cb88151012059c10185c51add059e038803f065d030603886a9046e1272038c14d009a304464b803f0182035c2748167048e2fbc6bf8d6f091e01c442f416798221aa401f8d77211e04a428b894281830a8467680a305b6030440f88211c4e1fcc6f58d7f040635bc4678d7701d3145c074404d98222f440b480b9009a059c5ac811d007e06241188cc105c224d20c4c057023a027c15f82e705ca35940fe8cc082cf05a4124804d809a35bc64b8bd1017205a401f816716b2047402b90971dea1f7c30c86fb1ece3304172834082cf09140b4404d9afe05a4026814d848a2d62026c169009a1f7c038c6191ece144a026cbd10c4a2b0464b8bd10c4a06c408e8057007200fc46f861f013e07b4027804d19823d9c610881506d622140b38188809b08bc0b4403f807e144c577803f06760b245ac8207009a01c405c811b029a30445e8809f032e35fc16780db1ac90b3e02b82dd03a2438c0f742c9848a00fa12cc4ed1ebe425a103c14d1822013403880b9007e0b94660805d05ce35941758d87057e2f4404f811b03fb2ee47b64197848e00fa075c7f10fc201da038c239007d013601f8239192e00fc0a98b5900660534608805702ae046c19a833b048e42fc1178bb11afe330467686410736200a01fc11b1a2a00fc6c380eb1982013464b807116b200cc10341558dae35da075c03f00e708d424e40719a2a00fc6c386d71aee05540b4804d86be00fe026803f045a3302026c03f1982194468a8b93029a304415a8169159e0bf40548ed5074e03241398185032e013416790bb089e3592026c03f19820ad4265814d0aa2058a01fcd15029a)) (q (ReplayFast.packedGroup 6 0x27443528fe11fee41ec7a9893f01f60cc46708ade821f285c2af8e0b1f3227fa080c8a71f1103e63e185e081eb0c8475340ef9fee3a9431887691529034635182a90a12244445d80d101ea398483c80ef0df61f0c752886501f2393437d834d08ba30da07cc6fb1a1e0d340f48e7f1372251a07ac5090bbe1f0c63785cf152903be06886a30552142448888bb1cc241e43e18985125e0ca475289871ef6343c1fb8e7f12f5034637d87ad0d460ac42848911117614f405b86810f961df43bc85df152a398483c80d11312261449789810e56169c19485d30c0e37142b88a630cb225fc81d84d9130612ac44340d183d2252406884230832109449a893b14b624c2068c941128a25243958edb03b60e5c06883a3186d034677e81e9128a252449c89411db606640ed82090686224c41d87ff10d6234c2dd40cd9e4e08cc18840cb8df60d32063c1a5033e0d92044c6fb0111022e37d8a46810332ac6d386dd1b5501fe3af87a480e701cc13c8b4680e70a1c1498b3280b712ec5a3404d8d12000201fc57d111500de602828717e900a601483bb00a500a60018037018e032c01f850b0a061424014804d0ef21df434b869100a6016c7ae90b11f260d542f18c5d00e600b406680f9072e02040e680ef074601fc230408186ae185403f822907d22b0a01bc03f009a1de43be800300a6016c01b8b4f0102022c009801521621d6c2a58fa712ba013c0e6839707b6184c538408b8102016c01f804d0ef2022c250803f009a1df47c9408b80b602045a7803f009a000c34b84a70a961f0c3ad408185660cd40014029848e00a203dc87f131a0a1455c4029807e01343bc877d0f5a000c029805b05662a5c0a683fb0a16032c234802900e6259403d8663011608a432480f5077e073404086a703150206159857f072e0f6c4f3898b186e261203dc77d019600a43bc807312ca142c162808112d101ce0b68173072d00a6014860902020f3c037c3bf0315013677b8003807e1a5c029805b0006013403782b308f600dc1a08073148e1d4c33f87031e8a223a039c0030bcd01be0018b5d007d013600185e70006378401f869700b60534284834108f6291c4b687c11245000e01f805300b61f0c0268003029a14242a484fb0aa60d0401b8f9d0766327427c82f51cbe29c2033c1c708a20fb2001c05b00060acc1a08f430f8600fc3bc804d00a6091c1d9827d0da213e417a8a711386397a001c7c300b600fc3bc804d17321df434b86910d02014c281850b14ee03341cb80671b8a3e7452c84330006102c56389e706dd000e21987ad09d20d04123822f07660afc26b806f17c2000c4bf81e9129210f449d400389ae2e6449e847d00060b5c54e81b3132625bc451406f86820ef417a8faa80cf166c2cc85c9152e0d0403383bd03c1019e0808247045e0b1a026ccb900a500fe15a8067009a00fc4a782b501722d3c03d805b129e01bc09d82b50172014c1a0893d14ee01cc3bb8dc5131e09fc0928523077a399449b403f929e00fc5a78154807f0ad4123803f066a0fa2026c06f0f5a03440268f5d1c06337406ac1e5134d01360688b4f009903464a782b501722d3c068807b819605240ab88a7102601ec2ca80d503b200fc621870c81a32d3c02983bf1f1501ce3c18b051bbe1d545cd8b2106d20e5c83c8cc7019901be02d8fd5148e21f2029c0d100a63d7402d81470df600841e1806f05660ad454b80cb0efa1de4234812721562594039817d064a0c741d18827139d01be02d86fb00a63d742ab8147021e00841238335045e05140a48813114e1644037818d1bfe25941f4803f0efa1de40b9817c828b0f0c05c875b0efa1a9c7d3818d087205f41d18a7081a33bdc029c05301a21e0437d810f028a016a068c6fb00b6014c0a3810f0eb21d54523887d08f61dec4058a7706cd014e0a386fb00b603443be877900a606245cc807386fa2af4566834680a71bec03980d1048a091c029850b030a0ee426b8a0b09ae3e2a0c2d0430785014e0cb86fb00b6091c12280d10ef21df43488073021e008481e805304fa3d0c1a086d109f20bd41de8a71030a3a3c10a85cd07da265425689a6830b151c2d9864f0d79014e02d8147032e1bec123827d00e63d0c1228053092e1b4427c83bd14160ffc0c2893e832f1bec02d824704fa01cc7a18037048a03441a087790efa043c36884f905ea0ef453881c3032e05b46ee83ed086232cc0c241c38022013c28784d70b9a13843f48df70c9a3e4c87a818c832f38b40c841898ac20aca0c2cc4502522632068c05b056a03440bcc24704d5034615a805b0df60d0403989dd028e03442a386db00020ffc7db893c81a3016c37d807313ba02e40a3802102f21384286804b056a0d0405c86d10db624dc00082f507fe0fe406889fc82f31b6c00083ff08f901ce37d855300e605520b3c0011dbe266c771407382ce02e428384fd00b604ec37d814d0682154c2a485df028e01cc7ce817903422c842c585cf05a505e605c8341057e200463b83d104fe3e84123822f0f460ccc50d416780b61bec0a68341057e051c2a985df004213a434b877d0ef2142427d85050d7200dc44781551f3a070c40081670e1609147d880530629059e01b81a10b16103c0c8808d188a0ee411786791eca2e3c0988a8082ab0134505414d8566142415a4037806e) (ReplayFast.packedGroup 6 0x40e32c90a7012903960f58065892624c200cc8dd003224ec032894713721efc068892f034207ac773818b03a62b844a084e3027624d2032c01912761f0471f894903d6019458d892f1282234c2d588811d6a3c9404a406591ba1f043b28019127616b446d855f0ace237c4a481eb08321d443958b1b125e234c46a80d10b5622043ff88a107e6039475a80950cba196c2bb81030eae2b9449c819900ca0e74341834a8207006449d81eb125e03441f981db1292025458d88d511421f0483f868100cb11bc7d684af128500662af81c70316006449a806511221d644a481eb012a24bc2fb88d309520d4c3ff8939157e0d0c7024065831625040e385ad11ba157c4a38c6f0d0e000420081db00ca1d7c04a845511de382c82f873f02062652032c18b0386250200cc18b1282237486a801900ca251c0e1c949012a29fc7d68942836b1a240e14065a1aa16b43af807f00ca2eba00cc451038e157c3ac839f003217441f68309123106ae068893b0abe16b40858095169e0f92085c2911261034606883c511ba06c42af85ad0f82079449880950572042c82f81b50e021c6c389832512721cdc0d6845b03562b944de866d0b4621e43b483f1005a02b451e43258b56104c42b8ae1058906d60d880d10f82079449882b9128e02542d5903d1f261bc40bb849912823ff434388bf119223140008839066e21bc4408f530d3e19c473889390332104c6e08aab036a04ec3ca83b48217251c04a85ad127623742af81db03820ddc56c83d51272116c0d58ae52146042c1a686c1058a3fcc1178d18857342c45b68719032903462d588dd036225243da81e508321d4458d893101ca234c46c86591102213c3d486a70b5a3ad423b805d0e020c6416283250dba1ae481e8001009e1f6c349869d057222b40688779132e1844848891f18610d562d98094869f216c04a434d8682119a1a4c53d02e50d1e6238dc704a90d064a790b10c621f0c42287911bb50cce2d984d2865f1bec2d841eb8df607aa195c6fb153d000e37d8002819f1bec067431d8df6128218bc6fb086d041637d8104801b1bec00643158df62cb2183c6fb16450c0637d8ab685ef1bec1ac41418df6050217ac6fb105d0bce37d8cb285c31bec64642dd8df63b1216cc6fb062d0b5e37d894c85ab1bec21c42d38df62c62167c6fb1cc90b3637d882c85931bec72842c78df6397a162c6fb1c990b0637d8e40857b1bec358429d8df60a7215dc6fb08510aae37d83bc85431bec5c542938df642a2144c6fb11990a1e37d88fa850b1bec50742798df627f213bc6fb13e1094e37d8a0c84931bec49e42298df625f2111c6fb1425087e37d8a14843b1bec47e421b8df623e210ac6fb139d081e37d89a484071bec23241fd8df6117a0fdc6fb08c507de563872504ee2c9a0f0c55f0b8e1ff20e1c403000106ce26b809483571cdc0d68b66834b026404a41979c0602520cac6fb0785062e5a78094831342c44a787c30c6219a20c3c55d087505ce74c809482ab1bec37441478686088a080c3ff03b503d601e82b30c6a1a7a06ac38d0575025606a893f012a055450f81e903ce25fc4d385b5155a295450e87c113fe040403e905113a2285c20a813a81ab1bec0aa87c1057a03540e78155143a3e9c08040d582aa1f0404a8a1f21621f0c4a78e6b1f4e2db438085e50bce1a044e88a1913e6169429e80f50e5a227c3a040958df6055404a80d5028e240c4ff8b5f0ea2106458d89a711a23e9c4358a19031205cc50d843d06762a940bd8a170a7e0d8426f85d30512037453581bf1f4a24640ec85950b3606ac2f285d1120e1de464241738df606243c38155028e02545af89a71f4e327406a89ff16362354450841912061ee435388a70e3215ec29e8a17107e06040c39049057205cc6428b05018a1b7a0c4c6fb0f0e05540a38b5f134e3e9c64e8a1901aa27fc58d88d51092234c440872b0f72076c41e831b219626d418c8a1b13a216b435388a70a4e115c29e8a1713e622d42c48ec6828f1bec0aa80d513fe24fc194831b105e07a41df897e81ab1bec06a8155028e25fc0f2884d134d051e06a8155012a1cac3ac90430a7a051c4d384a9038e4354204858513e6274406e86ad1256266446988d5049e1ffc4248abf089a0d0c7ff8893211a28620a3c6fb028e055206ac155077e25fc06a809502aa1ee41df897f095227cc0cc872f038e240c3ac81e9127e37947d389d114320c8449588d311aa22043ff88a11b96224c38083430f062afc340824f1c1a03d425789990a7a285c06e86a702ba085444641478f72233482d4095943a1e1c0aa8095134e04047d381471f1506161fe800082e7037408183611431055637d8a0a803315ec3ac8187003101fe22987c3129e42c4318807e82770fdc7fe8321147104063de8a190202269c50d85a70e0a04ec4bf85b50342051c52a89ff1ac623144408b3713e60f7479a8b2b1d0643642e482c0828f1d9470b413b943604ec2ff8a1e82771ef409d89f3095227fc0ca81458766076a09dc7050b4e1ef43968199166e0cf445789ff10721fec1a1839d083627446f28f88820304043b2897f134e068452e8ee700ba074c52a89f313fe049e1ea810f877e076a080c5ad0abe1ef43b28a191206269c3d48101142e0174705810f13fe231c1fb86870a7e228407a800103d2)))) (q (q (ReplayFast.packedGroup 6 0x1ff20f7cb7f039f02cc5cf83350aae22ac639879d07d506060a18003053d041e0a182390006253c00180b90c6e050c05582eb07d2154463940ab8172000405080ab07a61b2c02940ab8ab21c545278013066a09ba050c325217d014e5e9829b193100be24d80948007000c055802f00a602840738143178a1e5c3198757066a0c72073c239028502ae02980a1028601ae11c802880a700bc35288a7000702ac00c80030d4a14145e640038286000c3a980e705560b4c3e187a6800700640558f0d0286028401780ab00a615ec027818105a6030411c83870766000c53883e7059a2f143b140538182157c31988c300a6022c3cb84dd185211ec727877d015a230c02980210abe16b441f903d093623c40b6810700d6073441a873a81cf00640558f0c814300bc31981430f66125404a402f805e025203accb705022e82017c0ab0c66050c73a8505188e131c3528797178a30a43d989011fa23a243ab86730f3e31140098015005e17440f78b9100ea04c400c40759722319c0508c4509f2050c08d8151131a3c8c4f5805700ea1f7c71887ed04b6039c1e281cf039907be35281430f66311413e8c470c3e0cf45c481ef023605442f4898d0efa015c5a9837f14a507be0a187b304fa31143528c4701820afc14a82ef174207bc40a875d10121df47dc8b52867b09f462286a502862794140833d19e21df43ae433d85023ee4403880f0c321f8c84b8bf702a2030411782bf03de32da14acf0d003102ae025850b0c66398414a80d9014e02ac35287970eae1cca19bc4d90129050e0cb814282cb380c3314143803205940a142c5864e00620b2c2c50d460592162c09502ca0cdc162855301ad0cde162814300310b1600083250672074c1ad82410569059604a81650ab20b120b2c16505890c962ac8094862b35f436b8d8c858b006418a813d058a006218ac3271679059e1268167057e0b5a0b3c24d02ae29dc53384fd09d222ec0008bef02ce3a546fe802f008e0c545ab8aed197e360464a8c4d0db23db43118815101208141b583731a9a0f8c70c416784d6059c13f43158d8e2d6c66180ed1ae106fe0df8d170dba3602184c13d058b04c45db42b987221d8214fc23901710a4609f8018849305a4318808683d705a470382b282b7056c0f54213853e0bec0f5ca6f0031077e3208e3683a7074c37086cb1a2d074e68886cd1af104b65aa812d162d061e00d80a5030d050e0a181d283b72d3c3538fc083a7344409f8b3c8287050c09e8b54837f1b343638d1283570efc14e41879f4a2a6a0a2c18b062900ee1bd803a821f1a9c1d840e585660a34581406984ba01a2068c17b0329021e0b48ffb0565020e298809480ff021c04a40658962025200cc24900ca24ec03f8949003224e404181eb126222a4087408380ca24ec03f89490f6a006449c8aaf11b2213c46987ff0e5e039420c892f03323b2406889b51f5e0e7485781db128a24d41a182130b52061a00cc0830032251403f81eb125e16a4032893b12921edc0a240e580ca24ec1f981db0766019449d83f303b603940cdc3bf01950396032893b00fe25243da8939155e234c3ff872f07e6076c1fa8419003207ac4a2892f033216a4857839d04260d0c1e683cb01ca061e0cc8aaf11a61fdc4408eb512a61c0432c8209065a05ec0bb8dc30499039603f894912721ed4032893b003225143978751083224d43e6899901ba062c7d589410fb62e944a1407f80ca24ec07283f700fd04ee3e1810b9c1e0252072c7c100ca24ec46e80e51272042c49781ab03ca25144988b6d08b6251c1a68d63126a0b144b0410b8b6a039449c87c100ca24ec4158947092624c400c83dd1656115c0c58e1d128a0afc58a8941037e061a072c06512761cb4072892f0b6a20ac4a38493067a24c400c894481cb1cb4032893b0f8206ac4a288c100ff02546f6894680cb1f04032807f0e56252203fc0650e5a24e452b894709523afa032c065127201fc0418019128a1f540a2408392620794742406580fe237414881db021601944a4841f03a624bc2da90d51262066c07290cb0bc602544a2853d0a9a154c8448f9512823a040ef86ab18a6218c25588d3113603743ff904901060e7412e80bf06862afa085c29103b601fc09d8935021626d4497894903561f544a2429180fe04ec1df892f052224d44da8949035625146e58a650e0242c44a34291877e24bc03f813b11ba074c4a487d103561afc4a341d3857e07944988451083e3b5c06e81d31629042e2da813b126a26d44a48a55021501fe45c884f061201944a4807f084a107c148407f915e17d422482b91285019646e81c300fe0192184c13b126a0b1423b841b08420a4649c84a9126104ee239813b003212a44a28939052224d418489490ff629544a58343125e251c3968e0510ea2992184c291126a04ec2548939038e11bc23584730f0e1cbc44c81eb11a6235449787ff114206641ce83430316250415c8943095e218c34380dd128e3e6c76b8abf0b360d8a15ccfad01290a4609d84a9127211ac2398e551ba2250c06e81c312921cbc0e9c8630d69070e3af84b7175d04ee237846b08e624c406585b5092620ac3ac85e3129214f409d88691d8104ee06585b51262124c41589490e56178c29e8103012a3e545a78c53128222bc44d84af1d021a042c08a6d0f05) (q (ReplayFast.packedGroup 6 0x3b40698a2a81db088c073801903ce26bc25489f914aa28cc3dc80eb13b20f0477d4085932e06840e2802d0ec602147e182ed02b503ae11180e70032079c4d790d5140e06840e285b507720efc4fc82f5053a0d1404a8099121e05c40018b4d065a0c245a78dbe81cf16d4700809481a701748228094819b153404a40b5965e35a464783751a910076130801c814712d44708d1d03290286352847880f301e409e8125180d01e658e812b1695015e2db8094803b028c1928acf0c06183c30582b500ae0acc34d80cd0146058c05182b5003a19c456782b30142052c03c824d060a1eac3e4809480f3180c307801d00ae0acc05180fb01fe052c15a80a10c161f5c34d80790ce22b3c05a830501a6183c30582b50c061f5c34d8acf0bf61eb408d86810d4e1c7414489a9135a26bc4d089ab0e0a369429f8d3516d636bc664846f018502d63d585930b3a076c3314057856a0acc05a80a10146052c2058acf00ae00742428c65046a0c3c229802b05b102d6301801d159e0c44189845305660ad405a802b166902d620582b5090a319411b866300ae16cc07c82d8803b028c15a8acf0c1e180c159801d016a401c483840b090a059463240b5864a028a00ec2b50c1e007400a8565016a02fc72740d38bd23fe205ac56500f20ad43388673016a17040fd40b5856a0acc301860f0c1602d40518acf0626052c0aa40b58fae1fac55440a385660ad433880a301de39845678079016a03ac307860b0c060e8402e80ed01a6297479d80e681df16b454a40e7856a0acc5678079014602d4075860f0c16180c1d0805d01162444338806706d2039a076c2b505662b3c03c80a3016a03ac307860b0c060e8402e808b122219c40338369008e012c073cb951f42039c17a40eb9222182c338806706d2183c30183a10d4a2b7c04a90f70ec616cc07782090d860bd2074c5450a86288205ac2b301460ad403c819b0169039e15980a31222183c30582b50c060e847ec8397008e01ba05ac9110c1e182c30183a10ce20d9417a8911019616d454a90951e5605f2051c2b5056600643388695029a0fec2058a59027e07da03ccacf05660ad403c8a4101433c9c408869480f3182c30185fb0c1e26f456782b5089608841d99047061e01e41d683af00061f5c195866300ba346c57984c1062901e6305860f0c060bcc3eb829c80ef02540b480758316380c06b40598f8e36a201ac1bf000100c669181fc8007050c11c80310006050c03a803505e208c416b81b2806b050c01880751d2a01e4051803513ba055c0504035828600c403a8e9500f2028c13f800300023b8c01a8edf00b2188442887e5027e01da050c143006201d474a80a304fe006415580a0814718ac05a40798062000c0b381b280eb00c400181070366059c0a180310006041c0d9815700ae0b9406040578006050c0558057006222ec0a1405780ae00c40018143000209fc57d828319ce01d4679807902ae006456880a1057e00041778edf01da05e203cc00105061b2c67440758d92000202bcc99020e015c00086c704d5015e0018c91164e00c40a180571176324a02bc03518ce015c5f681490521015e02b82db014604a407580e880a70c9400c403180f2014c01880e700ea2fb408e812d832e006203ac075006201e402980030286065c00c80c1025a047405d8247045e0afc5f9899b181d01d6073807900a600c44c6811d00320a040018ce70c52249c12c83251e8500c603c803100a6000c073814303fe060415f82ef026a054400c80bb03920a0403a81bb19cd072605d8c9118c206ee4cd824719d504d60738031028607fc0c0807900a63d0c09a8335003106060a1800301820544055c247036501e6001814301562df403c823105de06cc0a880c080f300c40a180ab16fa07fc5d380031796039c5c8862903da120402989271742016408381b3179e054432080c105560afc5e98f6d1eca19ac40a88190d9e202443088830fc6081424880790e523b6a083c247028502d66238029039102ae0558019064a389400c403180a6000c07389270286000405c8181020e06cc1e9862110a21f9401881bb016a3de43e241bb85d208c40608ba102363342018c0010c4221443f2829b026a08c40188c60820f039c08380b883032f2c14d8c90820f050c04a8559020d04b600c80c1023a0ba4605405380a6039c62240ab81ba3c32029c19700a6050c0ff829480a7050c57f8001053608e459340038156050c001829f0156050c0298107803203041748f0c816b04a409a8b7c8157050c02980ab0182141c00c80b505d204b409f8125181902d607380ab0a0e014c00c800304fe04fc4ee40ab80a6035a050c1250a45014e001814300a6012c0ab86a7021e02843178fbf0a02110a050c001217e3a544ee86db04d5014e0298003016a1e140a187830eb20284028863b047a0cd438a88ab217e433425240a181722e7c055862f014102d600180010d121a2c51281430aae144405a810f017102d619a891480a7000c000868b0d1218dc0838a25030202e40f780530e3e004c05a81bb039e1be413386f70db61c541e941bb9bc206ec38a8e8e839f000c0c080b90002050c08386890d1628940f78053039e1c7a0f7c6cb0aae0f4a0c0c00300021a243458107144a050c461823d0716060412d81ef0aae42fa12dcde10376) (ReplayFast.packedGroup 6 0xf5c22280290e721d5c1ae87d70f0501167448e350b5e17947448e3500360ae42d78e03008901d619c8000808b2a5448887771e29001e003803182be006200dc02b00a207847448e35003600c42d7890503ea3ed46b081bd047200dc20287770f5100de01e88f302b500c6482870f03ea000c34982ad05621dec3eb88e909663ed46b08e9102b600b411680ad0a5e195a00fc7350b45006e744817f0c362074028863b1c6a16bc0fa802b000600c400d84b5048208b411c80a319b2249401b87830d260a9c8048133003e3be485382f500323c2c3998045038e0f9c08a830b00ea01ec51d8371010b0c2459e407b967604c45da407580b61b4c039c13d026e2c1a02dc13d026e2c2a022c1cd010a075c16085d8806f05fc40e80a307721d4c3ac8045006e00f2022c67d10860bfc48982cd0bb20062018ce8900a218ec71a83b90c3607840fa802b0006060c120822d047206dc02282b1054a031479481871f8a1e143c18ddf00620b343aa8757096643d45458218808b056c05780ad016200f439980378ef21ea2019c55f080a067c5e180b88057011401584a3041e13342f1402b805608fc0228003006600ac001833b100a1a9a019c245138d00ae3328b010fb100a60b58904800700cc0158029000608fc0b44033806e00cc01480030056016c3bc85bd047e0a3202dc197000600cc01b867504e217942d985b5013500de014802b056608fc0014033800608fc3ac8037005600a40cb8019056619d4019828b031630a431986311f2602540c980e880671d64014802b056619d40598099006e039400181970066025406584c31b9d00de014802b0006090c15986750c56062c61440298006065c3c78003005202aa001c09500ea00ac0018169056619d401b8c290c5601ec0724037816600ac0cb84590031000e0cb8019064e000c01b802b01663e1a001c10b0f86016c01b802b1e9609ec31a8c291c9e01cc06b81c7032e006419380031506311c04a815b148615340eb813107522e8c1e4846b0579035e02d803700563d2c13d86351852393c0cb809502b6153405680cb02220844564407380b600dc0158f4b00062a0c0cb84870031016e4a78037005600f40398b650006016c0cb8019058a04c48068bc1144e1aac3568a2113a6094c7d6810d106101ce01b8197003200ac53740378216065c01b83b70b8e025201bc0d70056000c0398197003204f406b802b000601cc024819700320494598803681af065c4b940ab832e035a018c03103f502663198505185100a611f802880f7084c126406b8a0a240202cc5070fcd00ae02c802b053e01ec015806b14cd01ee02c802b01da08e44ee4059805601ac11c8059178a00ac07780ed0f86065c06b8f430ab60304055807b05560b4c27c8a710132000c23582ce8133024404c8997060102ae00c8125023e0914128800280b300ac0778ba900b21d6c08b80c080b300ac07780ed066a035c24f8f42805702ac0cb80ef01ce156c02c88bb03f200ac173818900320ba407985b901b60c1c05d81e71351036e06d800301f22e1c0928b0a81f30b3c08083bf0601039e05980ab80b202ac0c587b2815707e401582e7048e016433a82e905ca03cc07786970c66246404a80f90b663fd408380910bc21de40944059847200ac19a80ed00b20f4c01582e905ce07e400c87c5023e0494055809501b7024404c887b060102ae57c800280b302a402c80d7131e37f402580ab0167154c04a4059866a00ae07980ef01da030405981571c1a036c02c802b1459036e0598e930bf6383406089151e92012422140b384721bf406d80b300062f5c33a81ff018203cc077826d0b363e6c0738955135626743578abb052e2b2a073c2070512045c04540b3922a18fc0598c5d1abe030206dc0c101da036c0ac823b07a5036e06080ed000608e408e83d302a2036c3e281d501ce14ea08ec239053103ce0768e95173e19ec175875904da030411c80f307a60a640ac800281e70bac0608b9f0eb219ec13680ef12ce17e413387b30aaa0252077c0ef0182154407780c101e6047437e80ed025607fc11c83d2825724541a885350a6e1acc2cb826c823b24540a48157067d03ce07780c101e6055c08e84e11c263cf208ec23901e603bc060815702a6000c07689c9023a19bc07c8094823b055c0a48aa081e703bc06080f301da08e47a140ef866a03ba079c54f012903be08e80ef002a005c00980ed01e604ac06b8015002e004c09a890b0a9a19841a386ba826b035c09a823d149e095405c413581ae08e413e40f38cb2242c04a40ef812a04ac08e80ed026a03fc2a780f301de036435d41358256047407680d7047215347a1412b85d60ba46f48094825304a42e8411d8a920472094c0bf04e90476270811d00d503b60768094823b0bac1748536820f163c2cb85ea81f330a412a8b8c81df12c46f38c470d1e18cc19940ed8a7a39d202dc05b097612fa075c4f30a760774073c46b03a2081a069c2231f0a088c0d880e70032079c4d781a101d6276418f83bf05ea034c503829d082a03b4519809507ba2d3c48787c113f22894396847702ee19e41a2854510a6215432a8aeb1a96354c6838099107220dc3cd8ad109822d340ce838112be3532076c223077e0bd40698a0701ce006407589d9063e0c6a069c22301ce00640f389af14aa))) (q (q (ReplayFast.packedGroup 6 0x5c00f8053065a078200bc01f003602b40598053002e0cb401240178066157c03580170ac6007c07280db0036041c1968224809f094c14289bf043d00ce319801f00a6033405980e501b602b400d832d044a3b3c00e824d004a1d5c019401f815a035c00f804f00de014c06680b3018e253c067821504a60a1417b821f07820d8413b81ad05a9033e0f480cb92ea26044c1898901c6108c1b040c781a607540f480b592ea26044848982809f1a0400f8053016602b403780b5018e1f7402740c7803e014c0ec8214816b007c02980cd130607a4142406f8f5a179202cc5c300f9013e4c081e904a500963198087009639847b480a718dd007e02980cd0166039406d801b003e0cb4112801d049a00940f086330d3e18543ab8563006707b40258f69014e3fb200fc053019a02cc07280d701b6006c1dc83bf05ea00cc02781b70c3601bc87a8133164a049409880b5003e1cc44b38a2d00b2249406340b5809e3f4465a8a8514c217e47b48113170e2e0c3638b84803f006c06d813300a62c940988125019a035c05680cb0f52007c4928115016a28b41f480c783262e7205ac79b14aa0b2405a401f80b2007c3cd909f016a0aec41180ce80b328b41f4829305420b5460a403381b602b40de82f5033e00cc2fe863715a900ce05685e503de16842cd8053019a036c21980df022a0bd401080b3015a00cc81e817d0fce01640b880c700262294305896709ce17441ed87ab05aa2912019c19f0042036c2f986ff161e04c40fa803300b224a2019c1a3005e00ca0fac77d1fe107be0d1819f05ea0084302836502fa15ac751802f0f521df43bb8032835b1044254864b035a0b042e4906483db045c159406f8aca157c03790b483c3006c329815683bb0854356821e82af05a415a804b02ad076e1df82f483b307a44ba41d783c6081a0e9c1e712e1074603e83df0431006e087853d06aa05ec00d80d305ea014424480db016603340298e8903a62a643dd81d1053a100422081d584a60a14484821483a30744129828511ce1a1c58841d381a6073420081d18652073c000868703d226020e7c2b1055a02120e6c21f04a629fc14241c9817e21c20e2cc1b0dc6306203ccd850dba346a02bca3b027a04dc5864051831605ec00d80d305ea18ec0f081f51d12069411c822d0e0e014448287a92086053c03c80d7124a017487a8a3b032e1e6c42e8799170101460bd82391d1218ec02881a500ae006c0fa861b1d4206f42028ff1006d006e0c5801a837f115403e41bb8ff601f20d7c0d314220b742ea41ab90ba01720aec15d000d06a607c83d2811302240a9419d9a120f1c68f419b92323c2c01e4089902e0f241e38ce2809b034c044804c832f0ca419182148327064c1b68b5b02622f4a0c9cb5102622f1a039c073168900de74b81bd033e00da0c4cc271b0631641bc8cac8127008c7aa8092809301247b4418783a600020c1c53f09be13c4444886b0956227483a8094830301f412e82b481331f0c04c90b081cf0d54073410180fa0404069417f94aa01f20bcc4f50ed9009601280171ed211fa0b5c25d00f9059e254807c82cb040403e41118c6a044415341638c6603ba0afc7bb01a5057615382430bb50566826807c82af02a47b4415582de06e41c38a5082a70f9c03e40e780ca1f6c0734151977a00f20a6c0ef0056025203ec35500fa05320a7c0530d4d023e0bd801c80fb01f40f4827880fb25ec0a7815101a6054c5048155140a169c382827903ce1ef44d1807d139a0f74164831f13de06ac42b407d92f6054c5048151029e09e40f389a3031628040d080d30f7a055450288f50b6a01f45708a030a3a023c35481bd21b205dc77489ee82ab09e44bd815314121a9c0a880d311ea053c0f389a30342062c7738a0115c203344e68aa31405054e4bd81510f0e385a0a8c97b0b6a053c001882b0bc6022c504872b04f2079c1948153134617240d080b3019a280450186ab02a206944f782c707823a0443188a3139a12ac06e81250d020cb42d1909f160a18745a4415392f616d44158a090e56022c2f1814f03ce268c0d081d91c3a037420881531406218c0598a0082a700a44bd4151877225ea0a7c0532085053602985e2829702547df80e68237019429a41138236044a060c11b0181045608d81148033057400c4097812e00620a4c3310031050e0ab8018827f053c00c413582a6006207fc0ff003103ee07d801882570cec00c40f781ee006207ec0fd0031032606480188253175c739400983f20022050c0030141047e40d8d10823b000c299411785ca084a02cc04b00b1044600186a08217187c313410780061f5a044c003011104060018a5a81f3000c35240938006024a079c0030d25025626d809481df134c04a40e789aa0252072c4c70129036e264809481af12f404a4097812e0252048c0910129034632f80948197126404a40c58cc20252056c4c50129023e0478094815716bc04a40a3896a025204dc7b1084d026648b807b80061a647ea404591ce14643ba4029812a16d45b1401b8006006c0688e8900a218ec11c82411c6a16bc0f081f500560114014890500f61ce470781af03521df401b407b8e1e14c40018a4d061a1f5c3e1803d04c219ec51685db0ab2006402dc05b148500a674480510c760ae400d8e350b5e07840fa80030c36) (ReplayFast.packedGroup 6 0xa4c0d6817d216a3ffc2e880b104b900f62088048806f1bac37781031459009652e8020802b00842da85e50026024417a804501a60ca4012801503461ddc1f9831b1a321c245184015804a024417a804501a60054008802100060ca43c18037007a2b8c1dc83f3012500f60208150806f16d4150803d02d208346d087230dea016c11f803680b706440cf816d0b46174413e852b0a5a14840ae40258006008400a805b1f263e841dc802480b701440ab40258022008419481b9004a2cf44ad8309014a0a82012c04501a6008482181b90abe0054009809105ea00442da800307e6024c150803d052e01a40ad8241219e11ac14581d0802b004c04882f5008a034c03d802100060ca43408a5d0f5a1df43bc83b91dfa0054039805b004a3e4a039c7091dba34641bc8c8080b7004c77e809105ea01ec2a2802100060ca451889f70636107c4518a29020610b40f3807f044a26b200ac3290006024417a804501a600840098a5d0efa006c120823f05623e4c0d981cf02b611ac02b807313221c24081860d146228a4355805a802701140698aad0041004602280d300422ab401081db00220214001832d0416008400a804501a60ca400983b9011a05ac15a80cb011603541bc837b187a1df461d40d599061df41be40cb98ea30d41bf83731a3217cc683408d84220fcc0718d0c8027000c196820b0042023419480470566004c0b5408580060cb4010808d065207d41df843305ea011c009c3f30109004601080130022032c82183b90526033408940cb804201ec2a2832913b6079c1dc89b1133a037c081878c80ff275c3568a30808b01ec34387bf0eca000c194807f0002024417a826f008a1c1c68c82af04e609ec122822f03e102461df802080ff008420081da80f701ec03f80210b6a0ca40fa817f035a059c0f6806f05360a7c208829d01ba2264397899911aa236412788a1109e02440698e2f03b5024635685b500de05f40b381a103f626cc37583bf034a1a0406a81bc80ff0084194807f053e0efc18d82f480ff00842da882b01a6049c1dc829c80f7079c14a40419b8a0a82010c04100f6034c03f81e90042196404c80ca808301ec06981e900fe26243e08259004219640018329065a024417a9069076625e477e841f06aa02644c188a31d021a0425582b502d2055c19b825f0081024603d80d303d201fc4c48329063605940e9407b83d201fc4c487c104b2008403d83290eca1a1c4df8091130502d631984ff04c605ca048c65900ba0d5406680651b5a395c04a828101dd01fe0f487c10042196400183550276034c08a80f1037e06140dd8225016a0334032809500fe02440a0821881e307a43e0813b01a6045412c832907ee1dcc46388cb1142213c3ba86a921b243244bc409986aa03340a6407d9f42005c078402180f6008419481e903ce09644b8816712f20264069815f0d0e1bbc44d88250bea15d44c481c303de016403e8975049e1aa406e8adc8133059c4bc816503fa25d44c4841b0f1901ee2a281e904b100860f48021065204343e088e504b2262426780d32162253c3e1807b01321c4438b86810d6e25d43ee898280430ca4086802103d2079c4c4818b12e2116c0ca410d88321ee43c3832903d2079c4b8878d163625d446a88a10dda1aa44f68065021a033429c418b84b22624267834101a5010602082a08007000c0da80d2829b01940a6404f8316013a065c18b019502d60c580b483ab062c0ea41578316055a0e6c18b039906a60c581a8854b062c17142a183163da20cdc18b03350a7e0c58a26829b062c0a6414b8316052a015c18b00550a760c589f48493062c12440878316021a050c18b01410a6e0c589d281eb062c07a42998316180214bc18b12a10a560c589a88523062c80d405f8316017a07cc18b01f10a360c58b3e8517062c75b42898316391a0ffc18b03fd0a0e0c5856c8503062c332427f8316225a13ec18b123109ee0c5901e84f3062c7fb427583163e42139c18b1fd509c60c58fe084df062c7f8426d83163a92135c18b1fdd09a60c58fe884cb062c793426383163d4a130c18b0d3d09760c584e681b3062c06c425b8316288a12cc18b130109560c58a2084a7062c12941b5831603e40da41018ea21d240804049835a0b5201ec18b056a012401e40238316008c00a8f6884a301b471141159eee08a2077c35501dd037e08a80df05aa080c51683e91829090e051833680fb2a9c03e41c9839201f2034c06900f9024e049807c847b0f1480e41c3838601f20f5c3c503d508de197807c80cf019c03e4141828201f2118c3c505c108965d7807c8447395403e4221904601f2013c02700f9086625c807c842709a403e4211878a0b1a107c3c5058107fe51a807c83fb224403e41fb957e01f20fbc3c5053907d686a807c83df39fc03e41ed9cf601f20f0c92100f90766225807c83971d9c03e41c79d3a01f20dbc3c5173d02fe05f807c835b102403e41a38eb201f20c9c1cb00f906163af807c82fb071c03e4171878a09ca099c3ef00f904961ec807c820f0f143e640e988a601f2072c45100f9038e1e281fa81b70ee413b40d795d22b9a03cc32d006601e400040cf8d120612019c169007a05ec01940c784ca01f2059c26300f902b61aa80170bc501ae0c580e88067097414e4025802e410a00fc6a7002f)) (q (ReplayFast.packedGroup 6 0x34c129840104d609a400c861708de0082018c053036500866408ead1a590066129826b01f20aa4134800704c2098c00e829b064205846408d2d046a042c756400d84a609ac13480f9002e02d4319825504c2098c00e829b06421abc6a240078e02001c32c862d01a61eec2c188b110d613bc00682990482092405b802300321a0407c826f04da09e413f82a90ede0e4c1c483b3077e023c0108237015607bc2bc8489005a094c14a81e504b100b62eb90388047003c2a28687025100660068007048201dc00c814f0e41006600680070482092406480d1056a02a412582990e02196406987bb0b0622c42778393071218b4380805306aa0064389828d029600942cf80a3005a02fc0ba401984ce08840108186801b091c003c01901a6001c137872105ea013409580530f76176c03a86a90802094c34385d7012e06cc0558489012a060c0328284800f001c00c8391001a008c013826c8047006402983910032001c1d9800d0256176c15a8013812e0d54126809505fa0942006c0f900ee04d40a181b30d4e09d2003c019001a0e44124812b01f21bdc4dd800700a606a2006c0d3003209bc3908ea31fe60bd4026812b0492006c009840100ea00d43ed8fa10d82003435e4013803209bc026812b049218e4750801b045a3cfc11f8ff301ea3a8c39080d30f76094c343800103ee00cc10a8023007e350c66681b31cda004a011c55f0032017407386c10512071a00cc7010046034c00780110f761a1c00c805d006209bc390804d000207dc01b8249006608fc00d81d5019a06ca01bc00f0d0e15143dd801106320cb40ea8037020641ba01bc55f002208a40ca81ff03ad00c6008821d0436034c00786870a8a1eec2eb870106d60e441d983bf049209dc11483190e5a16ac6e5878914c622c432d865d09de1a34015c76d004a1d2c3a68e21080d0066069800f0d0e15143dd801100460064018839104920284148832d005500c6069800f0d0e15143dd8011004609bc0268079005736b406681d48033006413789ba8033004414380d3001e1a1c3dd85d70e020e441c48249014202e400c832d0c620984339826308220754475821f019a0422011c02b07261c841378047016e1c04069800f0022008c15087bb0a8a1a1c1e880a9014e04a400083b9116207dc2f985830266040c0c281cc805702dc38080d3001e004401182a50f7615143438129116200ac3a08eb50e5a087c13b83b30e4207042af8fa1005e0102015c5ab0b4e08a450883bf07720bd47d085f300a201f2013c01f136d009677f80218e9e0fdc1298687034d0066044841d02a5005600b809480270b2c0e2400f80f6094a005c01103b900160298005002a187c36980f9055219d415180ed0cb2025c018800f125a00e440787e3002606cc0058b68801f03e4154867501da19640078bde802b025c00286d301f20aa40888675054603b432c80530062329c007c1b30017006400a400581f20a8c002811101da014c63c400581f20a8c00282a901da014c5dd400581f20a8c0768039001600845a1800f1bd600147c0402181f2003c04e80f90546002c00b8039000a01c4010880f056e2d02010c09f000a196400580f90552044433a82a30fb63bd4589824d022e132c08c817116920164516400b81f20aa40888675054603b40fc800b049218c43bd802b00422b8c68d8d11177a1b3c3ed8d170336022c14784e48043044407c82a90546002c1248765005619d401080390c3e03b4013809d000a027c01280370b96085c4068055081a08f415f81df007604fc2398c088077300c17d8cba806f044407c82a306d60de41b680370076300c61c8043024500ee09f8be90372010c3d4818e806f00dc09f8bfb02de2fa201bc11f02de30e2013c0f9001f187c05e400b8c3e03e4005809f0179002e07c82a301da002c5fe813f1a21002e07680f9054619d401080250072187c0138c0706f600ec4b58807101a0274002800b1c9601540078be9006e101c2358bff024a3e0c5fd4037808603e415181f9047a0afc0ef8bf100c60be40168bff02de0f1c5fd4027807203e41548111054607e409f80af1a6a0dec01d896b100e00140058e4b004d00ae3be8248804f01840078c39008600b40b78d090de607cc0f5819c804b34a409f8c008033044407c82a303f2093476a865105a2095c3cc877d074a0472003c6db004a1b4400380191d2a02a46ce804b01b1006600386d10db6009c36d86d1004a14f400c8b6511da043c6ce4019800e1b4436d8019047223b200cc0070db6000429e81b705d62dfc63981930a7a0d3c29e879d003208ec0754007804a1b9436d853d040234ac5b2802b02d22efc0038139012d00ae02580a901b1009e060813905d62f92012c4890a7a1964012853d0cb212240d9806b012d009603280ee804300ac00ac63304c1004e73c80bc80230ca40018021008a034c04882f50026005419680110b9e068c18d81e7136238741dc81068023024417a804501a600943d68003002a0cb4009807b0a8a00842da832900220fcc107831b08ee215442c81e7106e22844d8803703421a042c5878302ee1c046e683b913f5004602280d30006005419680130122004401083b9048a08e412380270866012485a80f3018e010405c4027807a0ee410180df004e040c1508b6102622f62024d0430866) (ReplayFast.packedGroup 6 0x4b40088003043e0d54000882b01a5000e002812d0a8a000c11480070f0e022c004828509be24342c483b904ee3b1c0ed4009800600a41144007800e00240fa820700061e1c096810507720c5c00580cd0509002e00280e106c100260018228800f000c11485b5025a01bc3c38003045200f410a8197000a151400182290e561e342a081030509000e0038003040d001e003800b0012003410a8c2b04ee000406987b5001e254a004c0fd00110036002842f088e004a004c0090b9a0032009c2bf032e004a006c7db0235002e00387510f0e0b3c142800b04ee0054107800d025900560028b2b01ba29a442488d51eb1002e00282850f0e0b3c00381b107321cbc215835500de218c11880dd1f4a04b4002842b0e5e0d540378e8109561d443c988d51142234c3ff8881033206c447b85e3002e3b2c7d1839d0e0219641a18f93066e1f3c1044007800e04b2004c7db01fa31442f14007800a059c13b8787000e02dc05d8009042a065c0058435001a004c3d787451bdd004e002854501a61e34007c65901310036002828505ee0d82004c17d02ca0394111816b01a6084c027831901e9001e002816704ee1cbc00381650202088c069815f050a1a1c2eb88d6800f00142a28215032e026c21a80d30f6a1e341e0865901320a12002c00f025900063b280008007078c09640018002091c0014001801a001c000801f1f2500060098011001a000c32c800502be034c003828d00021a14343825b0e0a24742c188b109de199c00c802105360c8468c8c8108023ab2000c01300220034001800502be034c003800107ee006415a8021001201747668dbb1b721c1403f4009800a0034069800107ee0ad420082f50006001c0e58185001211c406282208013034c002800107ee100417a800703960ad40018009018a099a004c003018a034c002800107ee05640c2840105ea001c0e5800d056a031c0b480a900220084001829902be088400481ab025e1924092839702ee005419089cb1dd2275a00ac0d71a8243d43828015130900661208002802700340018659000a057c069800704a61a1c2eb800100260bd43838583116221ac43b84ef0eda16fc00c8a110b4e15bc1bc8241196100667c985ad0912006c27b82828027004c1b5800501a6094c34380010bae0034001865902be001c5088e3d035e169c2c188b110ee13bc2b780250eda101c3a588471c4e20cc2e58fd719620e146ae4013804e003600180050482091c03b4003801a00140af80d3000e000c00d801700320ad40ab80750bb603b4040876b194a0dec17a83b300250066122812b065a004400c4003801a1224002815f01a6001c0268003019e0ecc1df827704521cb447f8a110abe40f4017838f070e01dc1228083028a07340c281bb00be081c0d481e300a50036003801d001a008c11f823901a600741298687000a001c2b38e3d1a822dc40d9813d00a5008e003801d001a0014069801d04a61a1c00085d702be001c2ae85671c7a367c57a8cb1091612342d3802306d60ecc1df827704521cb46e581991102081445b858d10da231440684ab004a1db402a80ef0b7e101c81980528047094c34385671c7a000417a837918b63ba406d818c804305240c0401d8022007200ac1e5135900160028011025900367c98a10800b034c00280f9000e02b47c98e3c800b0034002862b0482091c0434005801a001c002801517c6008412281371a7500860988b6e802b001400880f902be034c00a832d048a006604181d4802b0014008821d0436034c00785d7001a03e4340815f0032021c30b801506d60ecc1df82770452196c39685ab1b961e2445884ef005500560068005000e00541198056802b003400c82b304f203e400380150042065c0b5830303ee304c0908bd48043003c2a28d351cda134200ac2f5002200540fb816b032e08546a28cbd19020b7c1b68d27024a342a00cc00d000e08fc02b4005801a09e407c868102be034c003812b0532006412985d70042001407a82b30bf619bc116817b0416058410a8311061e03fc07b80fb050a081c26f802303ee2bc4433402383b203a40e48277028e087a010c01901f204ac0068271000e360c69d802105ea07dc0118635047e08b41318b6f1996030c6da40239b060acc656818901660db46ad81552006093411381e0804303e4095800d02f6021c319801d812e00c200cc0f90256003400380191b0611bc69d401981f204ac069800501ea0acc337817b05ea100400acd190da6362a006c26b01f2001c00a800d0032326c3e98d72802b09a40038023003a005468c8d83032e1b940298d7a803b008c06985d702be008443988b104d603e41548269016e1a04003801d04c218cc7c9802d0a7a014c066801114220a1426f81790e8e1d3c03382070a36161c532402d8366099404b82330a8a33246548cfd182e30fc6cc401580460d5413580f9055209a413c80d3000e00b410a801519ea098c03280cd02c500b61aa80110802014c04b82f5012a09341d980a3045500560b082c3075642ec115806d002a090a011c15f004222c432c8582804309a413580f9055202dc277886b0d02034c003876f00460064094853f005a14f42448097036609fc567801d0ce60d244ea823502c1006600380f9001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27041 : (runProg 6 (evenMask 217) (s27041,get4 s27041 0) p27041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h36 h56 h60 h78 h84 h92 h94 h110 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z905 u20 20),(R (R Z5140 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1532,Z7111,Z1532,Z1532⟩,(R u113 Z2510 113)⟩,⟨⟨Z174,Z3722,Z174,Z174⟩,⟨Z1101,Z5597,Z1101,Z1101⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7432,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2734⟩,⟨⟨Z340,(R (R (R Z4153 u14 14) u36 36) u78 78),Z340,Z340⟩,⟨Z1189,Z6723,Z1189,Z1189⟩,⟨Z1976,Z7627,Z1976,Z1976⟩,Z2946⟩,⟨⟨Z495,(R (R Z4913 u14 14) u78 78),Z495,Z495⟩,⟨(R Z1328 u28 28),Z6895,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2212 43),(R Z7788 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z967 84),(R (R Z5165 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1580,Z7191,Z1580,Z1580⟩,(R u49 Z2528 49)⟩,⟨⟨(R u1 Z200 1),Z3829,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1124,Z5777,Z1124,Z1124⟩,⟨Z1778,Z7466,Z1778,Z1778⟩,(R Z2782 u120 120)⟩,⟨⟨Z356,Z4440,Z356,Z356⟩,⟨(R u56 Z1210 56),Z6780,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2023,Z7662,Z2023,Z2023⟩,(R Z2995 u124 124)⟩,⟨⟨(R u107 Z545 107),(R (R Z5061 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1385 u28 28),(R Z6950 u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2240 107),Z7831,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R Z5226 u36 36),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1600,Z7242,Z1600,Z1600⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z272 u14 14),Z3874,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1149,Z6186,Z1149,Z1149⟩,⟨Z1869,(R Z7535 u94 94),Z1869,Z1869⟩,(R Z2836 u120 120)⟩,⟨⟨Z372,(R (R Z4760 u14 14) u78 78),Z372,Z372⟩,⟨(R Z1251 u120 120),Z6822,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2053,Z7683,Z2053,Z2053⟩,(R u60 (R Z3075 u28 28) 60)⟩,⟨⟨(R u45 Z634 45),(R (R Z5095 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 (R u84 Z1456 84) 92),Z6979,(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,(R u45 Z2311 45),(R u60 (R u56 Z3282 56) 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1072,Z5458,Z1072,Z1072⟩,⟨Z1620,(R Z7402 u94 94),Z1620,Z1620⟩,(R u84 Z2670 84)⟩,⟨⟨Z309,(R (R Z3980 u14 14) u78 78),Z309,Z309⟩,⟨Z1167,Z6446,Z1167,Z1167⟩,⟨(R u109 Z1918 109),Z7584,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z403 u80 80),Z4815,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1301,Z6858,Z1301,Z1301⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7769 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z776 u111 111),(R (R Z5117 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1507,Z7027,Z1507,Z1507⟩,(R u112 (R (R Z2482 u110 110) u111 111) 112),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z920 84),(R (R Z5147 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1541,Z7117,Z1541,Z1541⟩,(R u113 Z2514 113)⟩,⟨⟨Z178,Z3756,Z178,Z178⟩,⟨Z1105,Z5625,Z1105,Z1105⟩,⟨Z1731,Z7438,Z1731,Z1731⟩,(R u56 Z2749 56)⟩,⟨⟨Z344,(R (R Z4160 u14 14) u78 78),Z344,Z344⟩,⟨Z1193,Z6727,Z1193,Z1193⟩,⟨Z1985,Z7637,Z1985,Z1985⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z506 u78 78),(R (R Z4920 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1337 92),(R Z6908 u94 94),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2223 43),(R Z7793 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3220⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z972 84),(R (R Z5172 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1584,Z7200,Z1584,Z1584⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,Z5978,Z1131,Z1131⟩,⟨Z1782,Z7477,Z1782,Z1782⟩,Z2787⟩,⟨⟨Z360,Z4588,Z360,Z360⟩,⟨(R u56 Z1221 56),Z6786,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2032,Z7667,Z2032,Z2032⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u107 Z554 107),(R (R Z5065 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1390 92),Z6963,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2246 43),Z7837,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3262 u111 111)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1034 84),Z5258,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1608,(R Z7258 u94 94),Z1608,Z1608⟩,(R u113 Z2604 113)⟩,⟨⟨Z285,Z3878,Z285,Z285⟩,⟨Z1153,Z6334,Z1153,Z1153⟩,⟨Z1876,Z7555,Z1876,Z1876⟩,(R u56 Z2842 56)⟩,⟨⟨Z382,(R (R Z4767 u14 14) u78 78),Z382,Z382⟩,⟨Z1261,Z6826,Z1261,Z1261⟩,⟨(R u112 Z2077 112),(R Z7697 u94 94),(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u109 Z663 109),(R (R Z5102 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1468,(R Z7001 u94 94),Z1468,Z1468⟩,(R u109 Z2324 109),(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,Z5515,Z1083,Z1083⟩,⟨Z1627,Z7415,Z1627,Z1627⟩,(R u49 Z2688 49)⟩,⟨⟨Z323,(R (R Z4122 u14 14) u78 78),Z323,Z323⟩,⟨Z1177,Z6486,Z1177,Z1177⟩,⟨Z1943,(R Z7599 u94 94),Z1943,Z1943⟩,(R u56 Z2861 56)⟩,⟨⟨(R u1 Z414 1),Z4849,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,Z6871,Z1306,Z1306⟩,⟨Z2174,(R Z7774 u94 94),Z2174,Z2174⟩,Z3173⟩,⟨⟨(R u16 Z794 16),(R (R Z5121 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1514 u94 94),Z7041,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u112 (R (R Z2486 u80 80) u111 111) 112),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z5151 u14 14) u78 78),Z934,Z934⟩,⟨Z1572,(R Z7141 u94 94),Z1572,Z1572⟩,(R u113 Z2518 113)⟩,⟨⟨(R u84 Z183 84),Z3769,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1109,(R Z5679 u36 36),Z1109,Z1109⟩,⟨(R Z1755 u36 36),(R Z7454 u94 94),(R Z1755 u36 36),(R Z1755 u36 36)⟩,Z2768⟩,⟨⟨Z348,(R (R Z4168 u14 14) u78 78),Z348,Z348⟩,⟨Z1197,Z6733,Z1197,Z1197⟩,⟨(R Z1993 u110 110),(R Z7654 u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2979⟩,⟨⟨(R Z510 u78 78),Z5002,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1348 92),(R Z6937 u94 94),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2228 107),Z7808,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3236⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1022 84),(R (R Z5182 u14 14) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1588,Z7215,Z1588,Z1588⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z233 65),Z3859,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,Z6042,Z1140,Z1140⟩,⟨(R u107 Z1815 107),Z7484,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2807⟩,⟨⟨(R u16 Z364 16),(R (R Z4751 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1230,Z6800,Z1230,Z1230⟩,⟨Z2041,Z7674,Z2041,Z2041⟩,(R u107 Z3037 107)⟩,⟨⟨Z565,(R (R Z5072 u14 14) u78 78),Z565,Z565⟩,⟨Z1412,Z6968,Z1412,Z1412⟩,⟨(R u107 Z2272 107),Z7843,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R Z5284 u36 36),Z1044,Z1044⟩,⟨Z1612,(R Z7263 u94 94),Z1612,Z1612⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z294 u78 78),Z3882,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1157,Z6406,Z1157,Z1157⟩,⟨Z1880,(R Z7569 u94 94),Z1880,Z1880⟩,(R u56 Z2846 56)⟩,⟨⟨Z389,Z4783,Z389,Z389⟩,⟨Z1283,Z6836,Z1283,Z1283⟩,⟨(R u112 Z2084 112),(R Z7703 u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5106 u14 14) u36 36) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1475,(R Z7005 u94 94),Z1475,Z1475⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3320⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨Z1093,Z5532,Z1093,Z1093⟩,⟨Z1640,Z7420,Z1640,Z1640⟩,(R u113 Z2712 113)⟩,⟨⟨Z329,(R (R Z4142 u14 14) u78 78),Z329,Z329⟩,⟨Z1181,(R Z6593 u94 94),Z1181,Z1181⟩,⟨Z1964,(R Z7603 u94 94),Z1964,Z1964⟩,Z2893⟩,⟨⟨(R u65 Z446 65),(R (R Z4904 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1314,Z6879,Z1314,Z1314⟩,⟨Z2196,(R Z7779 u94 94),Z2196,Z2196⟩,Z3181⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5128 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1518,Z7083,Z1518,Z1518⟩,(R u49 Z2496 49),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z958 u20 20),(R (R (R Z5158 u14 14) u36 36) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1576,Z7163,Z1576,Z1576⟩,(R u49 Z2523 49)⟩,⟨⟨(R u84 Z187 84),Z3823,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1113,Z5716,Z1113,Z1113⟩,⟨Z1771,(R Z7458 u94 94),Z1771,Z1771⟩,Z2778⟩,⟨⟨Z352,(R (R Z4188 u14 14) u78 78),Z352,Z352⟩,⟨Z1201,Z6740,Z1201,Z1201⟩,⟨Z2017,(R Z7658 u94 94),Z2017,Z2017⟩,Z2991⟩,⟨⟨(R u43 Z522 43),(R Z5028 u36 36),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1360,Z6941,Z1360,Z1360⟩,⟨(R u107 Z2233 107),Z7821,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1026 84) 92),Z5222,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1592,Z7232,Z1592,Z1592⟩,(R u113 Z2557 113)⟩,⟨⟨Z257,Z3864,Z257,Z257⟩,⟨(R Z1145 u94 94),Z6086,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u107 Z1828 107),Z7499,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2831⟩,⟨⟨(R u16 Z368 16),(R (R Z4756 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u84 Z1238 84),Z6814,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2047 u111 111),Z7679,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u92 Z605 92),(R (R Z5091 u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 (R u84 Z1447 84) 92),Z6974,(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u45 Z2299 45),Z7850,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1067,Z5430,Z1067,Z1067⟩,⟨Z1616,Z7285,Z1616,Z1616⟩,Z2628⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1163,Z6430,Z1163,Z1163⟩,⟨Z1887,Z7574,Z1887,Z1887⟩,(R u56 Z2851 56)⟩,⟨⟨Z398,Z4806,Z398,Z398⟩,⟨Z1292,(R Z6852 u94 94),Z1292,Z1292⟩,⟨(R u112 Z2093 112),Z7711,(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5113 u14 14) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1503,Z7011,Z1503,Z1503⟩,(R u45 (R u43 Z2393 43) 45),Z3326⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3707,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1097,(R Z5589 u36 36),Z1097,Z1097⟩,⟨(R u92 Z1656 92),Z7428,(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u113 Z2719 113)⟩,⟨⟨Z333,(R (R Z4149 u14 14) u78 78),Z333,Z333⟩,⟨Z1185,Z6716,Z1185,Z1185⟩,⟨Z1969,Z7611,Z1969,Z1969⟩,(R u113 Z2928 113)⟩,⟨⟨Z475,(R (R Z4909 u14 14) u78 78),Z475,Z475⟩,⟨Z1324,Z6889,Z1324,Z1324⟩,⟨(R Z2203 u110 110),(R Z7784 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3186⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5136 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1524,Z7103,Z1524,Z1524⟩,(R u113 Z2506 113),Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z906 u20 20),(R (R Z5141 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1534,Z7112,Z1534,Z1534⟩,(R u113 Z2511 113)⟩,⟨⟨(R u84 Z175 84),Z3733,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1102,(R Z5608 u36 36),Z1102,Z1102⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7433,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u56 Z2737 56)⟩,⟨⟨Z341,(R (R (R Z4154 u14 14) u36 36) u78 78),Z341,Z341⟩,⟨Z1190,Z6724,Z1190,Z1190⟩,⟨Z1979,Z7629,Z1979,Z1979⟩,(R u60 Z2949 60)⟩,⟨⟨Z500,(R (R Z4914 u14 14) u78 78),Z500,Z500⟩,⟨(R Z1330 u28 28),Z6896,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2213 43),(R Z7789 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z968 84),(R (R Z5166 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1581,(R Z7193 u94 94),Z1581,Z1581⟩,(R u49 Z2529 49)⟩,⟨⟨(R u1 Z206 1),Z3830,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1125,Z5788,Z1125,Z1125⟩,⟨Z1779,Z7471,Z1779,Z1779⟩,(R Z2783 u120 120)⟩,⟨⟨Z357,(R Z4554 u36 36),Z357,Z357⟩,⟨(R u56 Z1211 56),Z6781,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2025,Z7663,Z2025,Z2025⟩,(R Z2996 u124 124)⟩,⟨⟨(R u107 Z547 107),(R (R Z5062 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1387 92),Z6959,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7833,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z3258 u111 111)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1031 84),Z5247,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1601,Z7246,Z1601,Z1601⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z273 u14 14),Z3875,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1150,Z6298,Z1150,Z1150⟩,⟨Z1870,(R Z7536 u94 94),Z1870,Z1870⟩,(R Z2837 u120 120)⟩,⟨⟨(R u16 Z373 16),(R (R Z4761 u14 14) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1254,Z6823,Z1254,Z1254⟩,⟨(R u56 Z2059 56),Z7684,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u60 (R Z3077 u28 28) 60)⟩,⟨⟨(R u109 Z657 109),(R (R Z5096 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u92 Z1462 92) u124 124),Z6980,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u45 Z2312 45),(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,Z5465,Z1076,Z1076⟩,⟨Z1621,Z7411,Z1621,Z1621⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z310,Z3991,Z310,Z310⟩,⟨Z1172,(R Z6458 u94 94),Z1172,Z1172⟩,⟨(R u109 Z1925 109),Z7587,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2858 56)⟩,⟨⟨(R Z404 u80 80),Z4827,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1302,Z6863,Z1302,Z1302⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7771 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u16 Z782 16),(R (R (R Z5118 u14 14) u36 36) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1509,Z7029,Z1509,Z1509⟩,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z921 84),(R (R (R Z5148 u14 14) u36 36) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1543 u14 14),(R Z7138 u94 94),(R Z1543 u14 14),(R Z1543 u14 14)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u84 Z179 84),Z3763,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1106,Z5653,Z1106,Z1106⟩,⟨Z1748,Z7442,Z1748,Z1748⟩,(R u56 Z2750 56)⟩,⟨⟨Z345,(R (R Z4162 u14 14) u78 78),Z345,Z345⟩,⟨Z1194,Z6728,Z1194,Z1194⟩,⟨Z1988,Z7641,Z1988,Z1988⟩,Z2965⟩,⟨⟨(R Z507 u78 78),Z4927,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1342,Z6933,Z1342,Z1342⟩,⟨(R u43 Z2224 43),(R Z7794 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3232⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,(R (R Z5176 u14 14) u78 78),Z988,Z988⟩,⟨Z1585,Z7201,Z1585,Z1585⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,Z6005,Z1133,Z1133⟩,⟨Z1784,Z7479,Z1784,Z1784⟩,(R u56 Z2795 56)⟩,⟨⟨(R u16 Z361 16),(R Z4616 u36 36),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1222 u20 20),Z6787,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2034,Z7669,Z2034,Z2034⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u107 Z556 107),(R (R Z5066 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1391 92),Z6965,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7838,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3606,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z5267,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1609,(R Z7259 u94 94),Z1609,Z1609⟩,(R u113 Z2605 113)⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,⟨Z1154,Z6338,Z1154,Z1154⟩,⟨Z1877,Z7559,Z1877,Z1877⟩,(R u56 Z2843 56)⟩,⟨⟨Z383,Z4769,Z383,Z383⟩,⟨Z1267,Z6827,Z1267,Z1267⟩,⟨Z2079,(R Z7699 u94 94),Z2079,Z2079⟩,(R u45 Z3111 45)⟩,⟨⟨(R u109 Z664 109),(R (R Z5103 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1471,(R Z7002 u94 94),Z1471,Z1471⟩,(R u109 Z2325 109),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1089,Z5519,Z1089,Z1089⟩,⟨(R u16 Z1628 16),Z7417,(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u49 Z2694 49)⟩,⟨⟨Z325,(R (R Z4124 u14 14) u78 78),Z325,Z325⟩,⟨Z1178,(R Z6498 u94 94),Z1178,Z1178⟩,⟨Z1955,(R Z7600 u94 94),Z1955,Z1955⟩,(R u56 Z2864 56)⟩,⟨⟨(R u65 Z434 65),Z4858,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z6872,Z1307,Z1307⟩,⟨Z2175,(R Z7775 u94 94),Z2175,Z2175⟩,Z3176⟩,⟨⟨(R (R u16 (R Z799 u14 14) 16) u48 48),(R (R Z5125 u14 14) u78 78),(R (R u16 (R Z799 u14 14) 16) u48 48),(R (R u16 (R Z799 u14 14) 16) u48 48)⟩,⟨(R Z1515 u94 94),Z7069,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2490 49),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R (R Z5155 u14 14) u78 78),Z936,Z936⟩,⟨Z1573,(R Z7143 u94 94),Z1573,Z1573⟩,(R u113 Z2519 113)⟩,⟨⟨(R u84 Z184 84),Z3771,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1110,Z5697,Z1110,Z1110⟩,⟨Z1756,(R Z7455 u94 94),Z1756,Z1756⟩,Z2769⟩,⟨⟨Z349,(R (R Z4182 u14 14) u78 78),Z349,Z349⟩,⟨Z1198,Z6736,Z1198,Z1198⟩,⟨(R Z1995 u110 110),(R Z7655 u94 94),(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2982⟩,⟨⟨(R Z511 u78 78),Z5020,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1349 92),Z6938,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2229 107),Z7809,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R Z5192 u14 14) u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1589,(R Z7218 u94 94),Z1589,Z1589⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z237 65),Z3860,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1142 u94 94),Z6050,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z1818 107),Z7485,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2827⟩,⟨⟨Z365,(R (R Z4753 u14 14) u78 78),Z365,Z365⟩,⟨(R u84 Z1232 84),Z6806,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2043 u111 111),Z7675,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u16 Z576 16),(R (R Z5088 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 (R u84 Z1441 84) 92),Z6970,(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z7845,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3268⟩⟩,⟨⟨⟨Z87,Z3614,Z87,Z87⟩,⟨Z1063,Z5418,Z1063,Z1063⟩,⟨Z1613,(R Z7264 u94 94),Z1613,Z1613⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z295 u78 78),Z3883,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1159,(R Z6414 u94 94),Z1159,Z1159⟩,⟨Z1884,Z7570,Z1884,Z1884⟩,(R u56 Z2847 56)⟩,⟨⟨Z391,Z4800,Z391,Z391⟩,⟨Z1284,Z6837,Z1284,Z1284⟩,⟨(R u112 Z2086 112),(R Z7704 u94 94),(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R u109 Z3134 109)⟩,⟨⟨Z750,(R (R Z5107 u14 14) u78 78),Z750,Z750⟩,⟨Z1477,(R Z7006 u94 94),Z1477,Z1477⟩,(R u45 Z2334 45),Z3322⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3682,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1094,(R Z5542 u36 36),Z1094,Z1094⟩,⟨(R u16 Z1641 16),Z7422,(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u113 Z2713 113)⟩,⟨⟨Z330,(R (R Z4144 u14 14) u78 78),Z330,Z330⟩,⟨Z1182,(R Z6598 u94 94),Z1182,Z1182⟩,⟨Z1966,(R Z7604 u94 94),Z1966,Z1966⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z449 65),(R (R Z4906 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1315,Z6884,Z1315,Z1315⟩,⟨Z2197,(R Z7780 u94 94),Z2197,Z2197⟩,Z3182⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5129 u14 14) u36 36) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1520,(R Z7086 u94 94),Z1520,Z1520⟩,(R u49 Z2499 49),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z959 u20 20),(R (R (R Z5159 u14 14) u36 36) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1577,Z7169,Z1577,Z1577⟩,(R u49 Z2524 49)⟩,⟨⟨Z189,Z3826,Z189,Z189⟩,⟨Z1114,(R Z5724 u36 36),Z1114,Z1114⟩,⟨Z1772,(R Z7459 u94 94),Z1772,Z1772⟩,Z2779⟩,⟨⟨Z353,Z4338,Z353,Z353⟩,⟨Z1203,Z6742,Z1203,Z1203⟩,⟨Z2018,(R Z7659 u94 94),Z2018,Z2018⟩,Z2992⟩,⟨⟨(R u43 Z531 43),(R (R Z5058 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1371,Z6942,Z1371,Z1371⟩,⟨(R u107 Z2234 107),Z7825,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1027 84),Z5223,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1593,Z7236,Z1593,Z1593⟩,(R u113 Z2558 113)⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨(R Z1146 u94 94),Z6090,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1833,Z7506,Z1833,Z1833⟩,Z2833⟩,⟨⟨Z369,(R (R Z4757 u14 14) u78 78),Z369,Z369⟩,⟨(R u84 Z1239 84),Z6818,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z2048 u111 111),Z7680,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u92 Z607 92),(R (R Z5092 u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 (R u84 Z1450 84) 92),Z6976,(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨(R u45 Z2300 45),Z7851,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u60 (R u56 Z3275 56) 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1068,Z5433,Z1068,Z1068⟩,⟨Z1617,Z7288,Z1617,Z1617⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R Z299 u78 78),(R (R Z3977 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1164,Z6434,Z1164,Z1164⟩,⟨Z1888,Z7575,Z1888,Z1888⟩,(R u56 Z2852 56)⟩,⟨⟨(R Z400 u80 80),Z4812,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1293,(R Z6853 u94 94),Z1293,Z1293⟩,⟨(R Z2098 u120 120),Z7725,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z5114 u14 14) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1504,Z7012,Z1504,Z1504⟩,(R u45 (R u43 Z2394 43) 45),Z3328⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3708,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1098,Z5590,Z1098,Z1098⟩,⟨(R u92 Z1658 92),Z7429,(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R u113 Z2720 113)⟩,⟨⟨Z334,(R (R Z4150 u14 14) u78 78),Z334,Z334⟩,⟨Z1186,Z6718,Z1186,Z1186⟩,⟨Z1972,Z7619,Z1972,Z1972⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z480 u14 14),(R (R Z4910 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1325,Z6890,Z1325,Z1325⟩,⟨(R Z2204 u110 110),(R Z7785 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3189⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5137 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1526,Z7107,Z1526,Z1526⟩,(R u113 Z2507 113),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3471,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z907 u20 20),(R (R Z5142 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1537,Z7114,Z1537,Z1537⟩,(R u113 Z2512 113)⟩,⟨⟨Z176,Z3735,Z176,Z176⟩,⟨Z1103,Z5611,Z1103,Z1103⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7435 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u56 Z2745 56)⟩,⟨⟨Z342,(R (R (R Z4155 u14 14) u36 36) u78 78),Z342,Z342⟩,⟨Z1191,Z6725,Z1191,Z1191⟩,⟨Z1981,Z7630,Z1981,Z1981⟩,(R u60 Z2958 60)⟩,⟨⟨Z501,(R (R Z4915 u14 14) u78 78),Z501,Z501⟩,⟨(R u92 Z1335 92),Z6897,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2214 43),(R Z7790 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z969 84),(R (R Z5170 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1582,Z7196,Z1582,Z1582⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,(R Z5789 u36 36),Z1127,Z1127⟩,⟨Z1780,Z7475,Z1780,Z1780⟩,(R Z2784 u120 120)⟩,⟨⟨(R u16 Z358 16),Z4568,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u56 Z1216 56),Z6782,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2026,Z7664,Z2026,Z2026⟩,Z2997⟩,⟨⟨(R u107 Z548 107),(R (R Z5063 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1388 92),Z6960,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2242,Z7834,Z2242,Z2242⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),Z5248,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1602,Z7247,Z1602,Z1602⟩,(R u113 Z2602 113)⟩,⟨⟨Z276,Z3876,Z276,Z276⟩,⟨Z1151,Z6302,Z1151,Z1151⟩,⟨Z1874,(R Z7537 u94 94),Z1874,Z1874⟩,(R Z2838 u120 120)⟩,⟨⟨Z376,(R (R Z4762 u14 14) u78 78),Z376,Z376⟩,⟨Z1255,Z6824,Z1255,Z1255⟩,⟨(R u56 Z2065 56),Z7685,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u60 (R Z3078 u28 28) 60)⟩,⟨⟨(R u109 Z659 109),(R (R Z5100 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1466,(R Z6983 u94 94),Z1466,Z1466⟩,(R u109 Z2322 109),Z3294⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1077,Z5510,Z1077,Z1077⟩,⟨Z1623,Z7412,Z1623,Z1623⟩,Z2681⟩,⟨⟨Z320,(R (R Z4050 u14 14) u78 78),Z320,Z320⟩,⟨Z1175,Z6466,Z1175,Z1175⟩,⟨(R u109 Z1931 109),(R Z7597 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2859 56)⟩,⟨⟨(R Z405 u80 80),Z4831,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1304,Z6869,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7772 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3158⟩,⟨⟨(R u16 Z783 16),(R (R Z5119 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1510,Z7031,Z1510,Z1510⟩,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z922 84),(R (R Z5149 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1544 u14 14),(R Z7139 u94 94),(R Z1544 u14 14),(R Z1544 u14 14)⟩,(R u113 Z2516 113)⟩,⟨⟨(R u84 Z181 84),Z3765,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1107,Z5662,Z1107,Z1107⟩,⟨Z1749,Z7443,Z1749,Z1749⟩,Z2754⟩,⟨⟨Z346,(R (R Z4164 u14 14) u78 78),Z346,Z346⟩,⟨Z1195,Z6729,Z1195,Z1195⟩,⟨(R Z1990 u110 110),(R Z7652 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2971⟩,⟨⟨(R Z508 u78 78),Z4984,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1343,Z6934,Z1343,Z1343⟩,⟨(R u43 Z2225 43),(R Z7795 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R Z5177 u14 14) u78 78),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1586,(R Z7206 u94 94),Z1586,Z1586⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z231 65),Z3854,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1134,Z6006,Z1134,Z1134⟩,⟨(R u43 Z1801 43),Z7481,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u56 Z2796 56)⟩,⟨⟨(R u16 Z362 16),Z4732,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u84 Z1228 84),Z6789,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2035,Z7671,Z2035,Z2035⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u107 Z557 107),(R (R Z5067 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1392 92),Z6966,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z7839,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3608,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1038 84),(R Z5268 u36 36),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1610,(R Z7260 u94 94),Z1610,Z1610⟩,(R u113 Z2612 113)⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨Z1155,Z6350,Z1155,Z1155⟩,⟨Z1878,Z7563,Z1878,Z1878⟩,(R u56 Z2844 56)⟩,⟨⟨Z385,Z4773,Z385,Z385⟩,⟨Z1279,(R Z6830 u94 94),Z1279,Z1279⟩,⟨(R u112 Z2080 112),(R Z7700 u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z665 u78 78),(R (R Z5104 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1472,(R Z7003 u94 94),Z1472,Z1472⟩,(R u109 Z2326 109),Z3318⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1090,Z5521,Z1090,Z1090⟩,⟨(R u16 Z1633 16),Z7418,(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u49 Z2700 49)⟩,⟨⟨Z326,(R (R Z4138 u14 14) u78 78),Z326,Z326⟩,⟨Z1179,(R Z6582 u94 94),Z1179,Z1179⟩,⟨Z1956,(R Z7601 u94 94),Z1956,Z1956⟩,(R u56 Z2865 56)⟩,⟨⟨(R u65 Z437 65),Z4866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1312,Z6873,Z1312,Z1312⟩,⟨Z2176,(R Z7777 u94 94),Z2176,Z2176⟩,Z3179⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5126 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1516 u94 94),(R Z7073 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2491 49),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,(R (R Z5156 u14 14) u78 78),Z953,Z953⟩,⟨Z1574,Z7149,Z1574,Z1574⟩,(R u113 Z2521 113)⟩,⟨⟨Z185,Z3774,Z185,Z185⟩,⟨Z1111,Z5710,Z1111,Z1111⟩,⟨Z1768,(R Z7456 u94 94),Z1768,Z1768⟩,Z2770⟩,⟨⟨Z350,(R (R Z4184 u14 14) u78 78),Z350,Z350⟩,⟨Z1199,Z6737,Z1199,Z1199⟩,⟨Z1996,(R Z7656 u94 94),Z1996,Z1996⟩,Z2989⟩,⟨⟨Z512,(R Z5021 u36 36),Z512,Z512⟩,⟨Z1353,Z6939,Z1353,Z1353⟩,⟨(R u107 Z2230 107),Z7812,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u84 Z1024 84) 92),Z5208,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1590,(R Z7229 u94 94),Z1590,Z1590⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1143 u94 94),Z6054,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z1819 107),Z7488,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2828⟩,⟨⟨Z366,(R (R Z4754 u14 14) u78 78),Z366,Z366⟩,⟨(R u84 Z1233 84),(R Z6809 u94 94),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z2044 u111 111),Z7676,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z589 u28 28),(R (R Z5089 u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 (R u84 Z1444 84) 92),Z6971,(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z7846,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,(R u60 (R u56 Z3269 56) 60)⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z1064,Z5420,Z1064,Z1064⟩,⟨Z1614,Z7272,Z1614,Z1614⟩,(R u113 Z2617 113)⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨Z1160,Z6422,Z1160,Z1160⟩,⟨Z1885,Z7572,Z1885,Z1885⟩,(R u56 Z2849 56)⟩,⟨⟨Z392,Z4801,Z392,Z392⟩,⟨Z1286,(R Z6850 u94 94),Z1286,Z1286⟩,⟨Z2088,Z7708,Z2088,Z2088⟩,(R u109 Z3137 109)⟩,⟨⟨Z761,(R (R Z5108 u14 14) u78 78),Z761,Z761⟩,⟨Z1489,(R Z7007 u94 94),Z1489,Z1489⟩,(R u45 Z2335 45),Z3323⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3684,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1095,Z5543,Z1095,Z1095⟩,⟨(R u16 Z1645 16),(R Z7425 u94 94),(R u16 Z1645 16),(R u16 Z1645 16)⟩,(R u113 Z2714 113)⟩,⟨⟨Z331,(R (R Z4146 u14 14) u78 78),Z331,Z331⟩,⟨Z1183,Z6695,Z1183,Z1183⟩,⟨Z1967,Z7608,Z1967,Z1967⟩,(R u113 Z2921 113)⟩,⟨⟨Z455,(R (R Z4907 u14 14) u78 78),Z455,Z455⟩,⟨Z1316,Z6886,Z1316,Z1316⟩,⟨Z2201,(R Z7782 u94 94),Z2201,Z2201⟩,Z3184⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5130 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1521,Z7095,Z1521,Z1521⟩,(R u49 Z2500 49),Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z960 u20 20),(R (R (R Z5163 u14 14) u36 36) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1578,Z7189,Z1578,Z1578⟩,(R u49 Z2525 49)⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨Z1115,(R Z5754 u36 36),Z1115,Z1115⟩,⟨Z1774,(R Z7460 u94 94),Z1774,Z1774⟩,Z2780⟩,⟨⟨Z354,Z4371,Z354,Z354⟩,⟨(R u56 Z1205 56),Z6746,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2020,Z7660,Z2020,Z2020⟩,(R Z2993 u124 124)⟩,⟨⟨(R u43 Z532 43),(R (R Z5059 u14 14) u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1383 u28 28),Z6943,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2238 107),Z7827,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1028 84),Z5224,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1594,Z7237,Z1594,Z1594⟩,Z2575⟩,⟨⟨(R Z268 u14 14),Z3868,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1147 u94 94),Z6118,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1864,Z7510,Z1864,Z1864⟩,(R Z2834 u120 120)⟩,⟨⟨(R u16 Z370 16),(R (R Z4758 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1241,(R Z6820 u94 94),Z1241,Z1241⟩,⟨Z2049,Z7681,Z2049,Z2049⟩,(R u60 Z3063 60)⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5093 u14 14) u36 36) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1451 92),Z6977,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2301 45),Z7852,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u60 Z3277 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1070,Z5435,Z1070,Z1070⟩,⟨Z1618,Z7291,Z1618,Z1618⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z300,(R (R Z3978 u14 14) u78 78),Z300,Z300⟩,⟨Z1165,Z6438,Z1165,Z1165⟩,⟨Z1889,Z7576,Z1889,Z1889⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z401 u80 80),Z4813,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1296,(R Z6854 u94 94),Z1296,Z1296⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7728,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z5115 u14 14) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1505,Z7023,Z1505,Z1505⟩,(R u45 (R u43 Z2395 43) 45),Z3337⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3710,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1099,Z5591,Z1099,Z1099⟩,⟨(R u92 Z1669 92),Z7430,(R u92 Z1669 92),(R u92 Z1669 92)⟩,(R u113 Z2725 113)⟩,⟨⟨Z335,(R (R Z4151 u14 14) u78 78),Z335,Z335⟩,⟨Z1187,Z6719,Z1187,Z1187⟩,⟨Z1973,Z7621,Z1973,Z1973⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z484 u14 14),(R (R Z4911 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1326,(R Z6892 u94 94),Z1326,Z1326⟩,⟨Z2205,(R Z7786 u94 94),Z2205,Z2205⟩,Z3195⟩,⟨⟨Z883,(R (R Z5138 u14 14) u78 78),Z883,Z883⟩,⟨Z1528,(R Z7109 u94 94),Z1528,Z1528⟩,(R u113 Z2508 113),Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,(R (R Z5146 u14 14) u78 78),Z908,Z908⟩,⟨(R Z1540 u14 14),Z7116,(R Z1540 u14 14),(R Z1540 u14 14)⟩,(R u113 Z2513 113)⟩,⟨⟨(R u84 Z177 84),Z3739,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1104,Z5615,Z1104,Z1104⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7436,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u56 Z2748 56)⟩,⟨⟨Z343,(R (R (R Z4156 u14 14) u36 36) u78 78),Z343,Z343⟩,⟨Z1192,Z6726,Z1192,Z1192⟩,⟨Z1982,(R Z7634 u94 94),Z1982,Z1982⟩,(R u60 Z2959 60)⟩,⟨⟨Z505,(R (R Z4919 u14 14) u78 78),Z505,Z505⟩,⟨(R u92 Z1336 92),Z6898,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2222 43),(R Z7791 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z970 84),(R (R Z5171 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1583,Z7197,Z1583,Z1583⟩,(R u49 Z2531 49)⟩,⟨⟨(R u65 Z225 65),Z3842,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1128,(R Z5795 u36 36),Z1128,Z1128⟩,⟨Z1781,Z7476,Z1781,Z1781⟩,(R Z2786 u120 120)⟩,⟨⟨Z359,Z4584,Z359,Z359⟩,⟨(R u56 Z1217 56),(R Z6784 u94 94),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2029,Z7665,Z2029,Z2029⟩,(R Z2998 u124 124)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5064 u14 14) u36 36) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1389 92),(R Z6962 u94 94),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7835,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3261 u111 111)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3601,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),Z5257,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1606,(R Z7257 u94 94),Z1606,Z1606⟩,(R u113 Z2603 113)⟩,⟨⟨Z277,Z3877,Z277,Z277⟩,⟨Z1152,(R Z6314 u94 94),Z1152,Z1152⟩,⟨Z1875,(R Z7538 u94 94),Z1875,Z1875⟩,(R u56 Z2841 56)⟩,⟨⟨Z380,(R (R Z4766 u14 14) u78 78),Z380,Z380⟩,⟨Z1258,Z6825,Z1258,Z1258⟩,⟨Z2076,Z7686,Z2076,Z2076⟩,Z3105⟩,⟨⟨(R u109 Z660 109),(R (R Z5101 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1467,Z6989,Z1467,Z1467⟩,(R u109 Z2323 109),(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1082,Z5513,Z1082,Z1082⟩,⟨Z1625,(R Z7414 u94 94),Z1625,Z1625⟩,(R u49 Z2682 49)⟩,⟨⟨Z321,(R (R Z4052 u14 14) u78 78),Z321,Z321⟩,⟨Z1176,Z6478,Z1176,Z1176⟩,⟨Z1939,(R Z7598 u94 94),Z1939,Z1939⟩,(R u56 Z2860 56)⟩,⟨⟨Z406,Z4838,Z406,Z406⟩,⟨Z1305,Z6870,Z1305,Z1305⟩,⟨Z2155,(R Z7773 u94 94),Z2155,Z2155⟩,Z3171⟩,⟨⟨(R u16 Z785 16),(R (R Z5120 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1513 u94 94),Z7033,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z923 84),(R (R Z5150 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1545 u14 14),(R Z7140 u94 94),(R Z1545 u14 14),(R Z1545 u14 14)⟩,(R u113 Z2517 113)⟩,⟨⟨Z182,Z3767,Z182,Z182⟩,⟨Z1108,Z5671,Z1108,Z1108⟩,⟨(R Z1754 u36 36),(R Z7453 u94 94),(R Z1754 u36 36),(R Z1754 u36 36)⟩,Z2759⟩,⟨⟨Z347,(R (R Z4166 u14 14) u78 78),Z347,Z347⟩,⟨Z1196,Z6731,Z1196,Z1196⟩,⟨(R Z1991 u110 110),(R Z7653 u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2978⟩,⟨⟨Z509,Z4992,Z509,Z509⟩,⟨(R u92 Z1347 92),Z6935,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2226 107),(R Z7796 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3235⟩⟩,⟨⟨⟨Z35,Z3553,Z35,Z35⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (R Z5181 u14 14) u78 78),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1587,Z7209,Z1587,Z1587⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z232 65),Z3858,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1137,Z6007,Z1137,Z1137⟩,⟨(R u43 Z1802 43),Z7483,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u56 Z2797 56)⟩,⟨⟨Z363,(R (R Z4733 u14 14) u78 78),Z363,Z363⟩,⟨Z1229,Z6791,Z1229,Z1229⟩,⟨Z2038,Z7673,Z2038,Z2038⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z558 107),(R (R Z5071 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1393 92),Z6967,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2270 107),Z7840,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u60 Z3265 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3609,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z5276,Z1042,Z1042⟩,⟨Z1611,(R Z7261 u94 94),Z1611,Z1611⟩,(R u113 Z2613 113)⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1156,Z6402,Z1156,Z1156⟩,⟨Z1879,Z7564,Z1879,Z1879⟩,(R u56 Z2845 56)⟩,⟨⟨Z386,Z4774,Z386,Z386⟩,⟨Z1281,Z6833,Z1281,Z1281⟩,⟨Z2082,(R Z7701 u94 94),Z2082,Z2082⟩,(R u45 Z3115 45)⟩,⟨⟨Z724,(R (R Z5105 u14 14) u78 78),Z724,Z724⟩,⟨Z1474,(R Z7004 u94 94),Z1474,Z1474⟩,(R u109 Z2327 109),Z3319⟩⟩,⟨⟨⟨Z139,Z3677,Z139,Z139⟩,⟨Z1091,Z5522,Z1091,Z1091⟩,⟨(R u16 Z1639 16),Z7419,(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u113 Z2708 113)⟩,⟨⟨Z328,(R (R Z4140 u14 14) u78 78),Z328,Z328⟩,⟨Z1180,(R Z6586 u94 94),Z1180,Z1180⟩,⟨Z1962,(R Z7602 u94 94),Z1962,Z1962⟩,(R u56 Z2866 56)⟩,⟨⟨(R u65 Z440 65),Z4867,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1313,Z6876,Z1313,Z1313⟩,⟨Z2178,(R Z7778 u94 94),Z2178,Z2178⟩,Z3180⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5127 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1517 u94 94),Z7078,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2495 49),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z957 u20 20),(R (R (R Z5157 u14 14) u36 36) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1575,Z7161,Z1575,Z1575⟩,Z2522⟩,⟨⟨(R u84 Z186 84),Z3813,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1112,Z5711,Z1112,Z1112⟩,⟨Z1770,(R Z7457 u94 94),Z1770,Z1770⟩,Z2777⟩,⟨⟨Z351,(R (R Z4186 u14 14) u78 78),Z351,Z351⟩,⟨Z1200,(R Z6739 u94 94),Z1200,Z1200⟩,⟨Z2006,(R Z7657 u94 94),Z2006,Z2006⟩,Z2990⟩,⟨⟨(R u43 Z519 43),(R Z5022 u36 36),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1358 u94 94),Z6940,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2232 107),Z7815,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1025 84),Z5221,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1591,Z7230,Z1591,Z1591⟩,(R u113 Z2556 113)⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z1144,(R Z6066 u94 94),Z1144,Z1144⟩,⟨(R u107 Z1827 107),(R Z7492 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2830⟩,⟨⟨(R u16 Z367 16),(R (R Z4755 u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1235,Z6812,Z1235,Z1235⟩,⟨(R Z2046 u111 111),Z7678,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u92 Z594 92),(R (R Z5090 u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1445 92),(R Z6973 u94 94),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2277 107),Z7847,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u60 Z3271 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,Z5423,Z1065,Z1065⟩,⟨Z1615,Z7278,Z1615,Z1615⟩,Z2626⟩,⟨⟨(R Z297 u78 78),Z3885,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1161,Z6426,Z1161,Z1161⟩,⟨Z1886,Z7573,Z1886,Z1886⟩,(R u56 Z2850 56)⟩,⟨⟨Z395,Z4805,Z395,Z395⟩,⟨Z1287,(R Z6851 u94 94),Z1287,Z1287⟩,⟨(R u112 Z2090 112),Z7710,(R u112 Z2090 112),(R u112 Z2090 112)⟩,(R u109 Z3139 109)⟩,⟨⟨Z764,(R (R Z5109 u14 14) u78 78),Z764,Z764⟩,⟨Z1490,(R Z7008 u94 94),Z1490,Z1490⟩,(R u45 Z2337 45),Z3324⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3686,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1096,(R Z5558 u36 36),Z1096,Z1096⟩,⟨(R Z1647 u28 28),Z7426,(R Z1647 u28 28),(R Z1647 u28 28)⟩,(R u113 Z2718 113)⟩,⟨⟨Z332,(R (R Z4148 u14 14) u78 78),Z332,Z332⟩,⟨Z1184,Z6713,Z1184,Z1184⟩,⟨Z1968,Z7610,Z1968,Z1968⟩,(R u113 Z2924 113)⟩,⟨⟨Z459,(R (R Z4908 u14 14) u78 78),Z459,Z459⟩,⟨Z1317,Z6888,Z1317,Z1317⟩,⟨(R Z2202 u110 110),(R Z7783 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3185⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5132 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1523,(R Z7098 u94 94),Z1523,Z1523⟩,(R u49 Z2505 49),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,(R (R (R Z5164 u14 14) u36 36) u78 78),Z962,Z962⟩,⟨Z1579,Z7190,Z1579,Z1579⟩,(R u49 Z2526 49)⟩,⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1122,(R Z5760 u36 36),Z1122,Z1122⟩,⟨Z1775,Z7464,Z1775,Z1775⟩,(R Z2781 u120 120)⟩,⟨⟨(R u16 Z355 16),Z4372,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1209,Z6758,Z1209,Z1209⟩,⟨Z2021,Z7661,Z2021,Z2021⟩,(R Z2994 u124 124)⟩,⟨⟨(R u107 Z542 107),(R (R Z5060 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1384 u28 28),Z6945,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2239 107),Z7828,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z5225,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1596,(R Z7239 u94 94),Z1596,Z1596⟩,(R u49 Z2576 49)⟩,⟨⟨Z270,Z3873,Z270,Z270⟩,⟨Z1148,Z6182,Z1148,Z1148⟩,⟨Z1866,(R Z7534 u94 94),Z1866,Z1866⟩,(R Z2835 u120 120)⟩,⟨⟨(R u16 Z371 16),(R (R (R Z4759 u14 14) u36 36) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u84 Z1244 84),Z6821,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u56 Z2052 56),Z7682,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u60 (R Z3074 u28 28) 60)⟩,⟨⟨Z618,(R (R Z5094 u14 14) u78 78),Z618,Z618⟩,⟨(R u92 (R u84 Z1453 84) 92),Z6978,(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,(R u45 Z2309 45),(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1071,Z5441,Z1071,Z1071⟩,⟨Z1619,Z7292,Z1619,Z1619⟩,(R u84 Z2664 84)⟩,⟨⟨Z308,(R (R Z3979 u14 14) u78 78),Z308,Z308⟩,⟨Z1166,Z6442,Z1166,Z1166⟩,⟨(R u45 Z1892 45),(R Z7579 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 Z2855 56)⟩,⟨⟨Z402,Z4814,Z402,Z402⟩,⟨Z1299,Z6857,Z1299,Z1299⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7732,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z5116 u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1506,Z7024,Z1506,Z1506⟩,(R u112 Z2478 112),Z3351⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3713,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1100,Z5596,Z1100,Z1100⟩,⟨(R (R Z1675 u80 80) u94 94),Z7431,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R u113 Z2726 113)⟩,⟨⟨Z336,(R (R Z4152 u14 14) u78 78),Z336,Z336⟩,⟨Z1188,(R Z6722 u94 94),Z1188,Z1188⟩,⟨Z1975,Z7623,Z1975,Z1975⟩,Z2942⟩,⟨⟨Z489,(R (R (R Z4912 u14 14) u36 36) u78 78),Z489,Z489⟩,⟨Z1327,Z6893,Z1327,Z1327⟩,⟨(R Z2206 u110 110),(R Z7787 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R Z904 u20 20),(R (R (R Z5139 u14 14) u36 36) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1530,Z7110,Z1530,Z1530⟩,(R u113 Z2509 113),Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27041 ok27041)
