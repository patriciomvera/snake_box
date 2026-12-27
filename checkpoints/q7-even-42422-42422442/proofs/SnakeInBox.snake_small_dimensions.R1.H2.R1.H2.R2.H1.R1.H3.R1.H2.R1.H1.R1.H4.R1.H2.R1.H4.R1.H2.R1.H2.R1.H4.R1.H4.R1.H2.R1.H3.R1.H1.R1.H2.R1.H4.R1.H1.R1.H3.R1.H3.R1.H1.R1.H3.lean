import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s15005 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 140749837697080) (lf 90117) (lf 90117)) (lf 135802505339063) (lf 68727060930637) (lf 102265521143866)) (node (node (lf 94567463469188) (lf 1153051259327840312) (lf 94567463469188) (lf 94567463469188)) (lf 12819316918) (lf 2023543) (lf 622638)) (node (lf 1319061) (lf 59928551661581) (lf 3522841) (lf 105558217064494)) (node (lf 130304007577765) (lf 1990885) (lf 3211625) (lf 1153055654153191432))) (node (node (node (lf 4630585349) (lf 1062977066146562152) (lf 4630585349) (lf 4630585349)) (lf 1515703) (lf 110620845065368920025317422) (lf 136352529055828)) (node (node (lf 149536802701320) (lf 1153052359242137662) (lf 149536802701320) (lf 149536802701320)) (lf 1153027620231119024) (lf 141303956300021) (lf 109963645616186)) (node (lf 1315106069256880132) (lf 16107839694) (lf 3211569) (lf 864791189650931766)) (node (lf 34637770743847) (lf 7315693637) (lf 3506547) (lf 738678309348737038))) (node (node (node (lf 2617434119) (lf 1153052357497307172) (lf 2617434119) (lf 2617434119)) (lf 34638710399027) (lf 132507192107217) (lf 10201235480)) (node (lf 10268876933) (lf 125357547602052) (lf 210014909153390) (lf 13422559304)) (node (lf 11208532105) (lf 1777863) (lf 3440961) (lf 131948912312396)) (node (lf 132504104607917) (lf 7449927719) (lf 3408255) (lf 1153051256509267982))) (node (node (node (lf 13490135177) (lf 1062963873080770608) (lf 13490135177) (lf 13490135177)) (lf 173731159187514) (lf 9445818464106941382832) (lf 1409070)) (node (lf 10330573028832560988180) (lf 119311039013061) (lf 3350935) (lf 16107044960)) (node (lf 1044936280432214152) (lf 14564270233) (lf 3424599) (lf 792721504474628104)) (node (lf 16443138197) (lf 136905372803273) (lf 12885450816) (lf 114360619106346)))) (node (node (node (node (lf 1106053) (lf 127554087092284) (lf 1106053) (lf 1106053)) (lf 7010591510958326464662) (lf 132507057873069) (lf 1080971125838446656)) (node (node (lf 113259295359110) (lf 1062957271447273532) (lf 113259295359110) (lf 113259295359110)) (lf 35738356228145) (lf 974951) (lf 16643981358)) (node (lf 12886220952) (lf 1504262753983479878) (lf 3227941) (lf 105561438289966)) (node (lf 1062946280693907596) (lf 1990887) (lf 3244397) (lf 747685508469276684))) (node (node (node (lf 4630814725) (lf 140753327358060) (lf 4630814725) (lf 4630814725)) (lf 136902151184567) (lf 131957436268750) (lf 13087244384)) (node (node (lf 1812127763) (lf 1071984268622545000) (lf 1812127763) (lf 1812127763)) (lf 1614019) (lf 9187586568371679461560) (lf 131953878499386)) (node (lf 11611185285) (lf 679955) (lf 3227955) (lf 1116992771199762486)) (node (lf 61026049810447) (lf 15906709733) (lf 3424633) (lf 87970460172302))) (node (node (node (lf 13355786375) (lf 1153019372550635562) (lf 13355786375) (lf 13355786375)) (lf 33539064487963) (lf 141303419363505) (lf 10201563160)) (node (lf 3691192343) (lf 13893181639) (lf 1720442135784570942) (lf 688204)) (node (lf 15637733513) (lf 135254427353238) (lf 3547567) (lf 136347495694420)) (node (lf 11289920815357227327522) (lf 16577781927) (lf 10200834072) (lf 140747420958740))) (node (node (node (lf 1812045835) (lf 1153051258790969392) (lf 1812045835) (lf 1812045835)) (lf 4362592315) (lf 16577896691) (lf 13423181896)) (node (lf 88520954912905) (lf 128107668971721) (lf 3260685) (lf 16107143280)) (node (lf 129205167038635) (lf 23623114840) (lf 3375457) (lf 1044923083607834632)) (node (lf 134152768077988) (lf 9150666052579048063176) (lf 1335392) (lf 855780696961564720)))) (node (node (node (node (lf 1138823) (lf 140750240350270) (lf 1138823) (lf 1138823)) (lf 9076653869361651826838) (lf 131957302050988) (lf 1117002671837872200)) (node (node (lf 1006739465) (lf 1062977062656868412) (lf 1006739465) (lf 1006739465)) (lf 1441187619047669808) (lf 16712130743) (lf 109963377180726)) (node (lf 417827) (lf 114912858267791) (lf 3162407) (lf 136347495694382)) (node (lf 26941189349391) (lf 1990851) (lf 3285391) (lf 140748226920460))) (node (node (node (lf 13221568645) (lf 1153018272636338212) (lf 13221568645) (lf 13221568645)) (lf 1581241) (lf 62129856946281) (lf 11543969816)) (node (node (lf 1220629) (lf 140753461969006) (lf 1220629) (lf 1220629)) (lf 55530505183301) (lf 8389615731) (lf 12885524544)) (node (lf 10846928735012479320070) (lf 12544308436063486623764) (lf 3178809) (lf 927843786141843514)) (node (lf 1450033) (lf 15906676933) (lf 3219847) (lf 1071944681774759950))) (node (node (node (lf 1122313) (lf 140751448391722) (lf 1122313) (lf 1122313)) (lf 34638576115755) (lf 141303419347153) (lf 83569326538776)) (node (lf 12282159251) (lf 57729259987013) (lf 17248944320) (lf 1015884)) (node (lf 12416589961) (lf 8120901717) (lf 3342661) (lf 17180549180)) (node (lf 12282388627) (lf 62129454227529) (lf 1409059) (lf 1098968479770247204))) (node (node (node (lf 11476770955) (lf 140749434224690) (lf 11476770955) (lf 11476770955)) (lf 4228341815) (lf 68727329415253) (lf 1409120)) (node (lf 7969822190145161576596) (lf 8560226109437932765320) (lf 3457297) (lf 11543511124)) (node (lf 1053944578863022218) (lf 23623114840) (lf 3490145) (lf 140748226887688)) (node (lf 1499191) (lf 7449960491) (lf 1335420) (lf 1062946279820984368)))) (node (node (node (node (lf 1597579) (lf 129756332032108) (lf 1597579) (lf 1597579)) (lf 66524279136281) (lf 7584211023) (lf 136352529055820)) (node (node (lf 149534520999944) (lf 140753461166140) (lf 149534520999944) (lf 149534520999944)) (lf 141300197744801) (lf 66528306077753) (lf 131953610063926)) (node (lf 1466531) (lf 1071971074416623758) (lf 3162411) (lf 7600896327959819272246)) (node (lf 61026184060967) (lf 7315726437) (lf 3506545) (lf 140746884087820))) (node (node (node (lf 1105927) (lf 1153025969217847332) (lf 1105927) (lf 1105927)) (lf 16711622809) (lf 1657386792662171696) (lf 105563317338136)) (node (node (lf 10182981044251920580612) (lf 1153055660595642472) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 125357748953282) (lf 68727329366077) (lf 131954281152576)) (node (lf 12282290311) (lf 974919) (lf 3277117) (lf 927847084676726848)) (node (lf 7583834161) (lf 15369543845) (lf 3506557) (lf 1153018271159943182))) (node (node (node (lf 10268778631) (lf 140749300006960) (lf 10268778631) (lf 10268778631)) (lf 12752216234) (lf 132506789224625) (lf 83569326850072)) (node (lf 31337759301653) (lf 12101532535098123534344) (lf 3187075) (lf 786516)) (node (lf 828759099600830600) (lf 6510288921) (lf 3359055) (lf 720654014831771656)) (node (lf 8929061901273685835922) (lf 136905372803303) (lf 12214362166) (lf 114360350670886))) (node (node (node (lf 5167489029) (lf 1062950674377441336) (lf 5167489029) (lf 5167489029)) (lf 105565935583414) (lf 68727329300565) (lf 12214255662)) (node (lf 3959644179) (lf 5302231115) (lf 3277077) (lf 100062001020974)) (node (lf 95119232770189) (lf 942183) (lf 3195235) (lf 140746615652360)) (node (lf 93696104730989123407855638) (lf 1941613) (lf 837769590141796387) (lf 114361155977266))))) (node (node (node (node (node (lf 90119) (lf 104464342564924) (lf 90119) (lf 90119)) (lf 105015642841255) (lf 68726792429645) (lf 900827140743299136)) (node (node (lf 1171471) (lf 1153052358839484472) (lf 1171471) (lf 1171471)) (lf 1581121) (lf 991351) (lf 688174)) (node (lf 1319053) (lf 1495254455082893380) (lf 3293467) (lf 105558753935406)) (node (lf 130304007577741) (lf 1876163) (lf 3228009) (lf 720654015100207116))) (node (node (node (lf 2483134469) (lf 1099005863165591656) (lf 2483134469) (lf 2483134469)) (lf 12416639129) (lf 132507192090831) (lf 13087244372)) (node (node (lf 1204243) (lf 140751448604740) (lf 1204243) (lf 1204243)) (lf 1153027620231119008) (lf 141303956299961) (lf 12482871354)) (node (lf 1417381) (lf 16107839688) (lf 3326257) (lf 864791190456238134)) (node (lf 25841409253391) (lf 7315693605) (lf 3252619) (lf 747685508603494414))) (node (node (node (lf 9597689991) (lf 1062940778772791334) (lf 9597689991) (lf 9597689991)) (lf 34638710399019) (lf 141303419363561) (lf 10201333784)) (node (lf 1253525) (lf 1630279) (lf 210014909153342) (lf 131954818023496)) (node (lf 11879637129) (lf 2023641) (lf 3473729) (lf 8322285644)) (node (lf 16174817457) (lf 16040927463) (lf 3473791) (lf 1153055654555844622))) (node (node (node (lf 900803497552822404) (lf 1071971072335527984) (lf 900803497552822404) (lf 900803497552822404)) (lf 1564735) (lf 9445818463007429755056) (lf 12215222326)) (node (lf 10330573028832560988168) (lf 128107132035269) (lf 3547567) (lf 16643981408)) (node (lf 10994736874783047434250) (lf 16711884953) (lf 3359067) (lf 87970057519112)) (node (lf 16443187365) (lf 16712081641) (lf 13423370312) (lf 140748898172970)))) (node (node (node (node (lf 1138821) (lf 129753110380604) (lf 1138821) (lf 1138821)) (lf 9076653869361651925158) (lf 132507057823917) (lf 1116999922857476160)) (node (node (lf 13825597578) (lf 140750642249788) (lf 13825597578) (lf 13825597578)) (lf 35738222010417) (lf 974903) (lf 1015854)) (node (lf 303139) (lf 1504245711217672206) (lf 3260709) (lf 113258019799086)) (node (lf 1062944631225090188) (lf 1892547) (lf 3309933) (lf 792721504743063564))) (node (node (node (lf 9463472261) (lf 1099009161700474990) (lf 9463472261) (lf 9463472261)) (lf 12416639129) (lf 131957436235982) (lf 1117024662070427760)) (node (node (lf 82814444134824463330082835) (lf 140753059315816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1630403) (lf 9445854497302006923448) (lf 136351925076026)) (node (lf 15369347237) (lf 64327135043605) (lf 3326259) (lf 1116992771199860790)) (node (lf 34637770711055) (lf 16443580645) (lf 3449251) (lf 114359947870222))) (node (node (node (lf 10134610055) (lf 1062942977796046890) (lf 10134610055) (lf 10134610055)) (lf 67624059232307) (lf 132507191877809) (lf 94568201224216)) (node (lf 10268893331) (lf 15503794375) (lf 141303956250817) (lf 786508)) (node (lf 11879620745) (lf 1777753) (lf 3195205) (lf 8322285652)) (node (lf 11289920813158002606098) (lf 15503777959) (lf 10201096216) (lf 792723705108496420))) (node (node (node (lf 2885787659) (lf 1153052358302613552) (lf 2885787659) (lf 2885787659)) (lf 35738356211759) (lf 16443662515) (lf 1409100)) (node (lf 119307817394313) (lf 128107132035209) (lf 3293453) (lf 16644014200)) (node (lf 129204227498123) (lf 23623114840) (lf 3408225) (lf 1062937482117349384)) (node (lf 134152768077972) (lf 7449976939) (lf 1597536) (lf 882802294725836848)))) (node (node (node (node (lf 1204359) (lf 114362363936836) (lf 1204359) (lf 1204359)) (lf 1515577) (lf 130307833233580) (lf 109964250021960)) (node (node (lf 3288457229) (lf 140753058463804) (lf 3288457229) (lf 3288457229)) (lf 106115691389089) (lf 16577880247) (lf 12214435894)) (node (lf 1351843) (lf 131405666967695) (lf 3211559) (lf 8322285614)) (node (lf 61026184060971) (lf 1990819) (lf 3375473) (lf 1153011673955860492))) (node (node (node (lf 13221601413) (lf 114360215633956) (lf 13221601413) (lf 13221601413)) (lf 12953526425) (lf 62129856946225) (lf 10200924184)) (node (node (lf 46730922074131) (lf 140753864622196) (lf 46730922074131) (lf 46730922074131)) (lf 55531042086981) (lf 8389615675) (lf 113262583201856)) (node (lf 10847144912193109418018) (lf 729159) (lf 3178813) (lf 102262903570490)) (node (lf 4362477615) (lf 15906676901) (lf 3375485) (lf 1098966279539032078))) (node (node (node (lf 1677795335) (lf 1153022671488221232) (lf 1677795335) (lf 1677795335)) (lf 105015911276715) (lf 132507057660081) (lf 864774697781821464)) (node (lf 12282159239) (lf 57729259986953) (lf 141303889133760) (lf 13825212494)) (node (lf 15637881009) (lf 5973385241) (lf 3424585) (lf 17181573203)) (node (lf 16308953267) (lf 13282196226605860044900) (lf 1409091) (lf 140748495519780))) (node (node (node (lf 11476787339) (lf 1153025970157371442) (lf 11476787339) (lf 11476787339)) (lf 4228341807) (lf 68727597867109) (lf 16107536496)) (node (lf 7969822186296669536392) (lf 8560262138234951729288) (lf 3522833) (lf 131952938975328)) (node (lf 97318390292645) (lf 843877) (lf 3514795) (lf 1153011673687425032)) (node (lf 34638441930803) (lf 16040960235) (lf 1597564) (lf 1071953479075741744)))) (node (node (node (node (lf 7158066364012550996100) (lf 130855843659886) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 66524816023577) (lf 7584210991) (lf 13087244364)) (node (node (lf 1225005487863463944) (lf 140753863868476) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 141300197695649) (lf 13872496543863466164312) (lf 136351656640566)) (node (lf 160531180961796) (lf 130855776862350) (lf 3195179) (lf 837769591886659638)) (node (lf 34637904994319) (lf 7852597349) (lf 3539313) (lf 140751448145932))) (node (node (node (lf 1006706695) (lf 140751448342564) (lf 1006706695) (lf 1006706695)) (lf 16711688377) (lf 1657386792662138928) (lf 109961363914776)) (node (node (lf 10268876947) (lf 1153052362329145452) (lf 10268876947) (lf 10268876947)) (lf 109964384813188) (lf 1711436586065756268) (lf 136352327729216)) (node (lf 15503646887) (lf 581655) (lf 3350935) (lf 1080969471202164800)) (node (lf 1369155863667154990) (lf 7449944167) (lf 3539325) (lf 1062927584633257998))) (node (node (node (lf 13490004103) (lf 936853187909369904) (lf 13490004103) (lf 13490004103)) (lf 12550815914) (lf 141303419117745) (lf 1116976278525345816)) (node (lf 31337759285257) (lf 12101532535098123517960) (lf 3227907) (lf 16107044948)) (node (lf 1044936280432230564) (lf 5973286937) (lf 3457359) (lf 1152999579059339272)) (node (lf 12416606357) (lf 136904835915977) (lf 12482723875) (lf 1071947981517602854))) (node (node (node (lf 1207006482449645572) (lf 140749836877880) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 105565935583414) (lf 16712114419) (lf 12482723886)) (node (lf 3959644171) (lf 59928551710789) (lf 3408153) (lf 1116992771199516718)) (node (lf 130303739125925) (lf 106994141370981130044981282) (lf 3228003) (lf 140751448113160)) (node (lf 93696104703966975552176150) (lf 62129722712141) (lf 837769590745808950) (lf 101165807665208))))) (node (node (node (node (node (lf 155659) (lf 107762877497404) (lf 155659) (lf 155659)) (lf 105015642841239) (lf 13429788193594314408036) (lf 107215269232704)) (node (node (lf 5301985295) (lf 1062953972912341052) (lf 5301985295) (lf 5301985295)) (lf 35738356260921) (lf 8121147447) (lf 786478)) (node (lf 10738630796) (lf 1495254455082893324) (lf 3178789) (lf 105559559241774)) (node (lf 792728653582860428) (lf 1876131) (lf 3342697) (lf 1152999579327774732))) (node (node (node (lf 4630618117) (lf 140753058922600) (lf 4630618117) (lf 4630618117)) (lf 16711622839) (lf 131957436268774) (lf 131954482479200)) (node (node (lf 1543675923) (lf 1153055658179723332) (lf 1543675923) (lf 1543675923)) (lf 1153027619828400288) (lf 9445854497302812360888) (lf 12482936890)) (node (lf 1351813) (lf 696403) (lf 3162419) (lf 1116992771199696950)) (node (lf 61026049810471) (lf 7852564517) (lf 3375481) (lf 792721504877281294))) (node (node (node (lf 10134560903) (lf 140748628918310) (lf 10134560903) (lf 10134560903)) (lf 34638710399003) (lf 132507192074449) (lf 131951596797976)) (node (lf 1220741) (lf 5302198343) (lf 210014909087806) (lf 136352864600136)) (node (lf 15637815463) (lf 1777815) (lf 3506497) (lf 131949717749836)) (node (lf 1466419) (lf 15638257831) (lf 3506559) (lf 114359947919380))) (node (node (node (lf 1138699) (lf 140751448440880) (lf 1138699) (lf 1138699)) (lf 35738356244535) (lf 7852679219) (lf 12483657786)) (node (lf 10330573028832560971784) (lf 114912455598217) (lf 3293449) (lf 1015904)) (node (lf 10994736881380117200906) (lf 1007691) (lf 3391835) (lf 882793497022201864)) (node (lf 16443187349) (lf 16175145161) (lf 1597516) (lf 828759099197292592)))) (node (node (node (node (lf 1204357) (lf 17181179964) (lf 1204357) (lf 1204357)) (lf 9076653869361651925142) (lf 131957302051044) (lf 107215269625920)) (node (node (lf 13825597574) (lf 129756331606076) (lf 13825597574) (lf 13825597574)) (lf 1441187619047702584) (lf 16712130803) (lf 102266795671606)) (node (lf 319523) (lf 1504262753983479822) (lf 3309861) (lf 6443139118)) (node (lf 1062946280693858444) (lf 1990891) (lf 3342701) (lf 114359947853836))) (node (node (node (lf 10000343173) (lf 140753461575790) (lf 10000343173) (lf 10000343173)) (lf 16711622839) (lf 131407344877774) (lf 131954482577520)) (node (node (lf 12013707411) (lf 1071986467645800556) (lf 12013707411) (lf 12013707411)) (lf 1613893) (lf 9445854496202495295672) (lf 12483264570)) (node (lf 1368103) (lf 12544308436063486623812) (lf 3359031) (lf 100063880413238)) (node (lf 61027123585063) (lf 15638241477) (lf 3506553) (lf 1044923084010487822))) (node (node (node (lf 11208351879) (lf 140748897353770) (lf 11208351879) (lf 11208351879)) (lf 33539064422427) (lf 141303419347177) (lf 94568201322520)) (node (lf 10268893319) (lf 13893165191) (lf 17249009904) (lf 16107044940)) (node (lf 12416491657) (lf 6510288981) (lf 3227973) (lf 136347764326496)) (node (lf 11289920815357025861650) (lf 9076870068535266164902) (lf 13087473688) (lf 90170691387428))) (node (node (node (lf 2885804043) (lf 1153055656837546032) (lf 2885804043) (lf 2885804043)) (lf 4362592311) (lf 16577880243) (lf 13825835086)) (node (lf 6789122479188201341064) (lf 8560262142083443769540) (lf 3326221) (lf 11543347246)) (node (lf 1053944578930204834) (lf 23623114840) (lf 3440993) (lf 1071944681372106760)) (node (lf 134152365310100) (lf 7315742763) (lf 16643981347) (lf 114361021759536)))) (node (node (node (node (lf 1597575) (lf 140750643003460) (lf 1597575) (lf 1597575)) (lf 35737953558553) (lf 131957302001836) (lf 13087014988)) (node (node (lf 3288457225) (lf 1071986461069115452) (lf 3288457225) (lf 3288457225)) (lf 141300197744825) (lf 16577781943) (lf 12214501430)) (node (lf 1368227) (lf 130855844044998) (lf 3227943) (lf 136347764326446)) (node (lf 34637904994343) (lf 8929278100447367282850) (lf 3457393) (lf 1153018271025725452))) (node (node (node (lf 13221666949) (lf 1062939679261163556) (lf 13221666949) (lf 13221666949)) (lf 1515673) (lf 62129856913457) (lf 100065759117336)) (node (node (lf 46730922074117) (lf 1153051262549065832) (lf 46730922074117) (lf 46730922074117)) (lf 97926681079912863791333380) (lf 1007731) (lf 12885590080)) (node (lf 10847144907794593103878) (lf 974937) (lf 3195197) (lf 927847081589702720)) (node (lf 62126769446959) (lf 16443547845) (lf 3391869) (lf 140748226936846))) (node (node (node (lf 4899151881) (lf 855780690384879664) (lf 4899151881) (lf 4899151881)) (lf 104466155454634) (lf 141303419314385) (lf 864774699660869656)) (node (lf 1253401) (lf 57729259970569) (lf 141303889133760) (lf 131955220676686)) (node (lf 15637815433) (lf 6510288969) (lf 3490121) (lf 720652915320127496)) (node (lf 12550824083) (lf 13282160193960349040712) (lf 1597486) (lf 792724804620124198))) (node (node (node (lf 1155085) (lf 1153055656971763762) (lf 1155085) (lf 1155085)) (lf 4228309039) (lf 68727597867093) (lf 16644407416)) (node (lf 7969822190145161576584) (lf 8560262142083443769480) (lf 3522835) (lf 837769590141796398)) (node (lf 97318390292621) (lf 876645) (lf 3539297) (lf 1153018270757289992)) (node (lf 31339772796967) (lf 15906726059) (lf 107215269134382) (lf 1098975076840013872)))) (node (node (node (node (lf 872488965) (lf 134154378543220) (lf 872488965) (lf 872488965)) (lf 1405189058732695606) (lf 7449960495) (lf 13087014996)) (node (node (lf 149536802717708) (lf 1153049060707205182) (lf 149536802717708) (lf 149536802717708)) (lf 141300197630113) (lf 13872496543863466033208) (lf 12214829110)) (node (lf 160535408844834) (lf 132505178595529) (lf 3244331) (lf 837769594571014198)) (node (lf 61027123601455) (lf 7047258181) (lf 3359091) (lf 1153051256375050252))) (node (node (node (lf 2617319431) (lf 1153049058962374692) (lf 2617319431) (lf 2617319431)) (lf 16711622809) (lf 1657386792527921200) (lf 10201169944)) (node (node (lf 10268876947) (lf 1153055660864077932) (lf 10268876947) (lf 10268876947)) (lf 1026930679425286276) (lf 1711436586065756220) (lf 12885917760)) (node (lf 1035927981061849222) (lf 974871) (lf 3375425) (lf 1116998268757999680)) (node (lf 12953460909) (lf 7047274535) (lf 3359103) (lf 140747018305550))) (node (node (node (lf 10268778629) (lf 1153029268558086192) (lf 10268778629) (lf 10268778629)) (lf 68723839311931) (lf 9445818464107210014896) (lf 1080947480969609240)) (node (lf 10330428896601853558792) (lf 114912455614661) (lf 3252619) (lf 16643981396)) (node (lf 1044931881714614408) (lf 8120901657) (lf 3391829) (lf 738678308946083848)) (node (lf 16443187379) (lf 16712016103) (lf 12482797626) (lf 1098969579281874982))) (node (node (node (lf 11610988683) (lf 140751448506424) (lf 11610988683) (lf 11610988683)) (lf 12886466746) (lf 16712114405) (lf 12885426222)) (node (lf 1270046982567772170) (lf 42336231399437) (lf 3424537) (lf 102259682132014)) (node (lf 130303739125901) (lf 1892581) (lf 3309923) (lf 1153049057083326472)) (node (lf 93696104730989123407757334) (lf 68726792478797) (lf 102259682132003) (lf 855785095008075832))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13959954492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 135802505322675) (lf 13429734148749317144652) (lf 107215269298240)) (node (node (lf 9597698182) (lf 140750239547452) (lf 9597698182) (lf 9597698182)) (lf 35738356260913) (lf 974963) (lf 16107044910)) (node (lf 12953329817) (lf 1695823) (lf 3195173) (lf 1116998268757737518)) (node (lf 1062946280693907620) (lf 1925351) (lf 3195245) (lf 738678309214519308))) (node (node (node (lf 2483200005) (lf 1099008062188847212) (lf 2483200005) (lf 2483200005)) (lf 12953526455) (lf 1080995317913796814) (lf 136352529055840)) (node (node (lf 3422724115) (lf 1062977069367787624) (lf 3422724115) (lf 3422724115)) (lf 565315) (lf 9445854497302812229816) (lf 12483035194)) (node (lf 1876133) (lf 942163) (lf 3195187) (lf 9150512902146787754038)) (node (lf 61027123585067) (lf 6778560549) (lf 3408249) (lf 828750301896310798))) (node (node (node (lf 11208302727) (lf 140751448358950) (lf 11208302727) (lf 11208302727)) (lf 33539064487979) (lf 141303419363537) (lf 136349643374616)) (node (lf 1677910035) (lf 4899528711) (lf 210014640652350) (lf 13422788680)) (node (lf 12416508041) (lf 2023575) (lf 3522881) (lf 113258019946574)) (node (lf 11289668611578869858322) (lf 16040911015) (lf 3539327) (lf 1062930883168141332))) (node (node (node (lf 1006739467) (lf 1153049059767681072) (lf 1006739467) (lf 1006739467)) (lf 35738356244527) (lf 111830139851395719213236274) (lf 12886310976)) (node (lf 88520954929289) (lf 128106595131529) (lf 3244301) (lf 136355548954736)) (node (lf 102815948431499) (lf 1558312546783019034) (lf 3318163) (lf 114359947821064)) (node (lf 101167016476820) (lf 16712016073) (lf 13826023502) (lf 96767761154096)))) (node (node (node (node (lf 1597573) (lf 114361961283646) (lf 1597573) (lf 1597573)) (lf 9076626847213796245654) (lf 1080994218402152620) (lf 109964249792584)) (node (node (lf 113259295359110) (lf 17181573180) (lf 113259295359110) (lf 113259295359110)) (lf 1441187619047702576) (lf 16712130791) (lf 105565330604086)) (node (lf 352291) (lf 1504262753983447054) (lf 3326245) (lf 131948912312366)) (node (lf 26941189349415) (lf 1925315) (lf 3162479) (lf 1071944681640542220))) (node (node (node (lf 11074084997) (lf 140753864228980) (lf 11074084997) (lf 11074084997)) (lf 136901614297241) (lf 1974385) (lf 136352529088632)) (node (node (lf 97866602414227) (lf 140753327751276) (lf 97866602414227) (lf 97866602414227)) (lf 46734412161093) (lf 1024123) (lf 109964048269376)) (node (lf 56628540203047) (lf 12544182333624451366932) (lf 3424567) (lf 927843783054819386)) (node (lf 61026049777679) (lf 16443613413) (lf 3187075) (lf 1062937482520002574))) (node (node (node (lf 13355835527) (lf 1153025969620500522) (lf 13355835527) (lf 13355835527)) (lf 67624059232299) (lf 132507057856721) (lf 864774695634190360)) (node (lf 12282175639) (lf 1646665) (lf 17249009856) (lf 16643981388)) (node (lf 15637717129) (lf 5973385289) (lf 3293509) (lf 17181179987)) (node (lf 12550856883) (lf 1908841) (lf 1116999920173121560) (lf 114360216453156))) (node (node (node (lf 9597722763) (lf 1062947375842558002) (lf 9597722763) (lf 9597722763)) (lf 4362592303) (lf 2007157) (lf 1409108)) (node (lf 7969714099905612644488) (lf 7969930299079227113608) (lf 3375377) (lf 11543511116)) (node (lf 1053936882281627786) (lf 2883681) (lf 3473761) (lf 1098966279136378888)) (node (lf 134152767963284) (lf 8255299691) (lf 16643981379) (lf 1044931881311469616)))) (node (node (node (node (lf 1335435) (lf 127557308776552) (lf 1335435) (lf 1335435)) (lf 66524816023607) (lf 1957999) (lf 131954482479180)) (node (node (lf 3288440841) (lf 140753326932028) (lf 3288440841) (lf 3288440841)) (lf 106115691323553) (lf 2039929) (lf 12214599734)) (node (lf 1400995) (lf 114363102445710) (lf 3326247) (lf 837769591349788726)) (node (lf 26941189316623) (lf 1876069) (lf 3482023) (lf 1062926485121630220))) (node (node (node (lf 13221798021) (lf 140748494700580) (lf 13221798021) (lf 13221798021)) (lf 2039993) (lf 62129722695729) (lf 102264782405656)) (node (node (lf 1243006692703223812) (lf 1153052362060709992) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 97926681115941660810297348) (lf 1007675) (lf 12885688384)) (node (lf 10847144912192639614982) (lf 729111) (lf 3244349) (lf 9150512907644345892928)) (node (lf 7583703087) (lf 16443547813) (lf 3416479) (lf 1153011674090078222))) (node (node (node (lf 9740205143286557491204) (lf 1062946276330930224) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12752216242) (lf 141303419314353) (lf 83569326784536)) (node (lf 13745439023113) (lf 12101460469257547055112) (lf 3162371) (lf 13825441870)) (node (lf 15637880969) (lf 8120967257) (lf 3391821) (lf 1152998479547695112)) (node (lf 133603213631667) (lf 13282196222757368004680) (lf 12214255651) (lf 91270203015206))) (node (node (node (lf 5167489035) (lf 855785088431390776) (lf 5167489035) (lf 5167489035)) (lf 106115691405495) (lf 66528306045013) (lf 1409148)) (node (lf 7969822190145161560200) (lf 8560262142083443753096) (lf 3178773) (lf 864791188308672558)) (node (lf 130304007577771) (lf 876647) (lf 3162467) (lf 1062924286098374664)) (node (lf 34638441930791) (lf 16040943787) (lf 131954482479150) (lf 140749300826160)))) (node (node (node (node (lf 2483101701) (lf 17181573280) (lf 2483101701) (lf 2483101701)) (lf 12953526455) (lf 7449731119) (lf 131954482479188)) (node (node (lf 149536802717704) (lf 1153051259730493502) (lf 149536802717704) (lf 149536802717704)) (lf 869299194036617376) (lf 13872496543862660726840) (lf 105565599039546)) (node (lf 1315106069256880132) (lf 14027440328) (lf 3178801) (lf 864791189114060854)) (node (lf 61026184060943) (lf 7047258149) (lf 3391859) (lf 1153055654421626892))) (node (node (node (lf 2617368583) (lf 1153051257985663012) (lf 2617368583) (lf 2617368583)) (lf 1531963) (lf 141303419363565) (lf 113259898847256)) (node (node (lf 1220755) (lf 1153055660998295662) (lf 1220755) (lf 1220755)) (lf 1026930679425286276) (lf 1711436586065690684) (lf 13422461000)) (node (lf 11879637157) (lf 12618104419557378146326) (lf 3408193) (lf 105561438552128)) (node (lf 16174686381) (lf 7449927751) (lf 3383707) (lf 140751448162318))) (node (node (node (lf 13490004101) (lf 1044949474571255856) (lf 13490004101) (lf 13490004101)) (lf 173727132655674) (lf 8892402629997261095088) (lf 1116976278525444120)) (node (lf 10330573011789929414664) (lf 128107132035271) (lf 3293443) (lf 1015892)) (node (lf 1044936279761125512) (lf 16711885001) (lf 3359063) (lf 747685508200841224)) (node (lf 16443138213) (lf 16175145189) (lf 12885426211) (lf 140748629737510))) (node (node (node (lf 11610988677) (lf 1153049060304551992) (lf 11610988677) (lf 11610988677)) (lf 12886466742) (lf 136355885498596) (lf 13422362670)) (node (lf 10805747853) (lf 59928551710733) (lf 3490073) (lf 102260219002926)) (node (lf 97318390243469) (lf 1925349) (lf 3178857) (lf 1153051256106614792)) (node (lf 105015777091735) (lf 62129722662989) (lf 102265520750650) (lf 114361558630456))))))
set_option maxRecDepth 524288 in
private def p15005 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x25ee25784c092f30cf424e497786ca13024bac423062925ce1f5839907aa101c2bbc5770b01171e25784830981138e01680628713138c2e341d1871211fa068c0d103a1239649d88e5118925c619d82d692df120c26149578432255a4b6c2c9062d25ae25784ba9277032410c80e29263120c105490587a623c627a858091bf00c415d457981a615e2465c4750b7f230c465832c8b6f0cbc46489048b63120c2d7c4af098516ae200843883a3074405744fb86a611d419884fb11920cf449d430b85f20c2a2d4c47506d6232c1984503878e04f2125c24b06cd137e26f85028b470eb415e44f789ae13da2d0c4751189167e2b483708b3b0be41844597879e0582104c1cf0411049e20d8275098d049609381250581163e24884a88b0f0b24176458580920d222bec46f07f212ea2bcc0d1003515ce1ab893085ef046417b411f874e047a2a4c39911bd0afe08688f08223044415f4131821a04c20e5c1110395072608881c8839b04440e641c78222071a09ac10d026904ce086813282c7043c0b14165821e059215ac2a705690ade15382b6823b042c08e4331864a0cc2196c325065902ae2a480aa8aab15cc2aa40078b46001a27ac5b109e9152e2d8854a8a6b16c429a45078b62141a2bbc5b10b0d13c62cb84f0867f16ac19f45678b5616a22b0c5b70ac1136e2db84da8aaf16dc2ab45638b7e158a1b3c5bf06cd14ee29d85848aa314ec2a840fd8ace03f2272c56709c90dee2d7837a89af16bc26b45658b5e163a233c5a108cd158e2ce84668ac3167c233437b8aee0dea281c57d06f513d62bc837a86cf158c1b344db8aca0d9a19fc561067d03f628180fc815713d4055400789b6001a4b4c3bd026f043409b48c5890a2312487c22f121d0dce087837291cf045c4734967845a23ba467c117119d10a608b842885730aa415c413d822a04f215dc2a905750af615482bc82e3045c0b8416d822e05b20b7c11702dd076608c81d892cb006c05d80cb01dd258e20088ae86070be418144fd86b213f4071496186b2140446140dd81ba13f627e85ab0ada0da2280c5010ae916962d2849c92bf12bc26884bd07c211bc254495d819e03ca4adc5bd0521154e2d585528a53168c2944959896e09c424584c292af121424f432f864a0cba4aac2c505b1137e003856709bd156619280b1066113ce2a484f2877316fc2ac40e5822e0ee206ec0e5066e03724a9c9090b252546296853c929f24842a045958b2e1652105c4af125d082610483470415253619284750661252e12e828c81e3033c11180f0929316f41474947890612dc26149458436120c24e4943839e088c0f549418936130421884ba927f0d5c47e493d864a0abc196452d8b7e14b249dc5a70939169648485a48abf16fc2af833e8a8f15242a3493983660a4249bc5c30ab7165c2ad493580aa038a499c23301d924c624284b704e224be261892d92160db2495c277053d03c606180f09253015406f492786aa0daa297c5ab0a5d249607089238ada24862d584fc923f100445e48f7891e12341ca45bd91ee16f23fec56906dd1fa63fe828b0fd115c62b98570923b0854148491b8b020f5a48cc47b08fa0e5248bc1b505212456259825d0979244e1b180f09223106c262490f86c623e227dc353064a13ea2a2c5710ae6151247fc35f07c212aa2aec8ff0ab9243606580cd0035242e2b489098b7e16f2483c48b04da130a482c56b06d902ee06080bb003516d62db85b492070c941a683311203232c46148ff8b6e170227dc33101c215742db84fa91fb12f447dc36d118f231c2da48f9819e03c22d6c5710ae616b247bc5bf0a7923d625784bc823f00a408f48f384360d7407143cb895e13121e4c3cb07920d22475c3f7084923962d684ff8ae613fa28dc1f7078223aa288c23f04bd0dd61f9818a86e70fc40d4806d02c501960328086834700fc0d1810b06ea04d41b98377023a239447843758216144428985af0b62141428d811d06ea23c22c8c04b069114e62c8853891e301b40d1816289f313e42c8850a91df1244476c35f07ce12a2475c10b035a04ca474c28504bd239e039816e91cb1464282454f8ace153a471c5150a09142628485a30a6e098246fc43111bd238608583a50239237e1f5840491bb10bc20648db8046046e085811a919b008c090c10b073e0482256c0351199129625283430959160e2d1858291b30a2c0dd44d789ae001a221c3c30886109246bc3bb086a0f4a292c5af0a49140607184e389c61402160c2a905811636145825e89c313842c645158b5e144226ec4dd0a2923560dd851f8a2216bc28f45338a2616c428d44d98a4a1364299825e87730fd40b742bf814e071a01bc2a9006e0ee415f45198b5e1462293c5130b62149a275c56709d5153627385a30a9916262c488d38b4614222bdc04d010d105626e857b06f51046208837f08290236087803f034604d2045c08b0022023245fc8bf1171234601e83bd026922fe45e8431117d04a609480c503dd233e03983f502e1109e14885a90b5615021a0c3f7084d0bde12981d9071a05c2178c2f706820bc2466c2a9076a0b0231fc633010a18fa465c56b119316dc2ae48c78b6e15aa215c33d098510a61fb817081ef10ac1c3842881db03dc1a280ec918b0d7410c849c91870d341b6436986b20da2460c10b023d) (q (ReplayFast.packedGroup 6 0x265c15b49c387ea10321c3c387081925ae3b889c30fed220e25c88b4871b0dfc1c6847e90ff0604208413d82b604f40b0438180660b02103c381145908161038205069116ce50d85b312d5214e4298883086a21fa1c0c381071a103251ac41f010a26c2519c2750c6528c61e7805112ad28be0b38258945b0ebc23f4a2b85262032511c6ad0906288a4c2c98502c128a6139892e8807100c25d439588120e52513c957024626164c28062944b1ab4511c5d10d1528860ef8870943b287435c422b845603ca50ec6e9143a28843704933820e030c4994a2186ae041c36d84750b7e03b436144f989f20a7a50cc5b511920d4423a832d1432136a2dfc2af0b7d287650e8644943f120c0be4a1d8dc21ba424b84cd09060d741058263109e19ca50dc9090b61286617d84ba827b011c09e49518226079a2dec1b50906106c13785bc89eb0a444a881f887f70ffc1fd84f4942f0d7410d849e81db030c0764a1580fe03140824965824a05821a2c34512c902be0ea80cb015d284e08c8115041d28461d682c089b70c9426d4a03898e24de49b89b081db0184076440f87ea103a4abc2311405049e245812692770e7c08e465b85d2196a465c34d1195158e1ae895686530d7449d40ab865202aa193c3270ac5119e1938466823f12bc483410b8216047a2dbc34d0b6d233e25b826912dd1fa60f781e708d611fa3f2c25d119d0a1e3f48285050e1f92507c4cb054928361a1820e921f08cc14f48a98186243a453c8a710be10cc4544a0b884a0c6a504c2a905560d841794a0783860a920b6c16d030d0c1617c8305118528161b182ab0922033c1a4440f82ee103a501c123037a0582500c21b01c127fe09181e88b0f0c742c345a986ae16a24fec3b1058127ee04286d681cb01c407248d1821a23422dec2910b7a131a27cc143042102de27c80b68a5314a446049f988ca07324fbc1cf04fd27d605b84f911b514a6272850c839314dc29481c8838f028c29281c68e73143c27084048e171c2420f87388833106438549f393da27cc139867c93570fc40d289aa93e71a7c4f6c26f13d927c61f5840693df09b433c49ed84d219ea125c43503750926124824a93d700f44ec49e9807a04da047c073011d279e471811c93cb088413f49e387e2058a4f0c43513bf0eec1ea49bd809a26f213dc25304f5277601f81af13b1276e0e084cc93b30f0409a455b885e156a4ebc03f077a04d24eac231046a0422216c3f70859274e245834d041510b61e3842c8a2f14ec28b40f7885e03da4e8c04d011d273e00f88c091cf0fd40bb88e6939b0e8c4cf8589080d26ee1dd839f1376267e01188c08b8b041c08245c3883e13122adc3f308190cce25b899e8613170c2e2855b0ae20c24199836a82db05b40b880710319272e01883ad05ce0af24e4c5950add15860838560909f08c40de82a0848f091c42749c789e615d24c4c3c7131127161ab836c938702543da437186b201541b8892312752706231831308b90c16182856a81c30d7407047db832e1f6a4dfc4b3097926f6037808893770f544dcc53b0a1d26de1cf88c111c604d24dac48b041504b609681fc93670c4c19049b185f20c32467c401096612fa3d9c0950f651d260c288cf031909c6138867904e61a32138c27504e219ea174c35705d100d601a82c08cb324b426342e986a20d7432c42df85d20b7c1a4465b8cb60d643a443058aae0c12492c92506d126be06480e0865f0abc19745a5895e1694261417d893a16b41b540e582fa03924d6c1bd03191e0e16a88148eb31e0c3ac80970f4926ae28c8162935308a424889a0934709dc4d149a588ea12721e2c3c50279266e005806292cf106c26348f1836e106c21d464b80e6006a2e9c2770541174625b8273098515ce038816e8ac3192c4cd89670ae618c4338866f0cee17442e98675064a11d44658483095e230c49f820b0ad215ac2b68909119216d42b384c1066212ec24e849b07420fac06c83bb134a157c33282d104820f542b088f0934b267433343b7876e11fa2b9c6310ce2259c325899b0cde19dc33a8663019215cc19288c30ad215ac2b689090cea16d42b384751196120c25784c111ea157c24d83bf04be0e7416883d50b0614da4d1c2271345259e31886670c96266c4b389a5045219c433786770cd219cc02a8927099615b42a989a304c6082c19c82d7055e19aa4d3c57509e6027a4d2c6670ce219dc33186730916132c11d820b04c6268e0e182a092cf199c4cd89670452124433989a1899623fa4b3c64b0ce219dc331848b12ce082a4cdc99b0ce1239623a88e4933718c44cd866f0cce230c2b489090cee12bc4ce86650cc2267e1398910933b09dc0e7825693370da44ccc569121219dc33184af0916130c4b3c2750cc125061d783f3072913fe27f80e28de312bc24189408c9b11bc4b343898712038a325c64d0c960d64378464d86a60d34326499791821544287499587c6129220ac4150a6d03b611a80ec862b0b2418a49938b7215c41b7499180b203344c3498f85f20d9a4c6c36307c608f4255498b869a0abc2db4989809a04f21a3c987068e12aa2d7c48b0b5d261e1b1823d01e525960668964930b011c0ad49838aa60b6a4b6c31d12d9260619c855305ad125619d80e2879b04ec24a83cc92ff1244255497d8086018a2acc46f0ab1) (ReplayFast.packedGroup 6 0x231c25d47db93122112203c3a30fb6101a2a5c1990a95140e0cc89e28407080c28143a5874a23024f1c1f50a970f0409944d98326278a0f9c54b07a904460f9824109b204424bbc3bd12ed2aae01889fc9553125c22d84d2954f06644f54aa5883616aa54fca9f09a5283622d8322927b0df41bf842480df01bc2bd434f869e24f2079c29701e604224f2ca0d114503ce14b827f04fa073c14b827d04fe27940794a0d915e0c043cd40f3819e040412d8073144e15ec50680f293cb0a5c4f24375884a23ac1ba4a7f878229fa551c5071543007c08d453387d627320d2c3f1034a14ca54fc49104fd14ce4f5853302c512760d9849c925b0d5c49685c68eeb11d43ba4a0b824604f2304ca0b0bef006400a80868beb17dc30481b70be917de0dc81b30bed2746037831313a115de1cc83bb0a9215dc1ea4a9d889626ca540c0291501289e0398a388477132c11d4a0b94160c224afc9a112bd25960de8a26924b0d64492405b8012016a1d6c9650759296652c830895030e9c54049cf90320c04409451f8746273a0ddc1bb0a3e04ca547c6d90dca11d437149118d7a1ad423a86ba915709bc48845e7951e18a22f2c8ab115e10c44584309861217aa2bcc30f0ff90c262f385f3095e1794184841f0ba90c2617c83090af213042b48335866a0daa54dc57509e6026254cc39d12092a5e1af82f2952b06cc48ec26b12392a4e10984a4952315a4484811e85130c941a68288951f11d430e4a2989060d5c25b8a28951b085c14845bf869a16fa504c06107ce28223c1c78310492a2e10d84831349169e4d284750b4e16d448a4a8988ea05f24aac275136916261aa8954880b0fac1d184050b12273a1cac40b07292a1e04987bc9247024c3aa40e181920864070892313892a161318930929f098c4da42338466293a4a0c34d125d0f160ac83c502c124a60648928926b253c49a492980aa0d6c10a81cb8396038a42ec2af10b916f610d85bc8b4b06cc13785a483af124c0eb820c81db03b4334446386b624a208ac1150226056a1ecc48f07b212aa230c48f091a118c4a0846094ef09dc1514a4f8186254218ac31d0629135e49189ae821f043c036803b09ad27e629d83d492270b9415d40a7814e27e245cc8250932200211ec2cf00c503d61b1823d01e9169652782908a5f0974462828e86a30d4423a84830b491326241896686f3107c264437780aa028215fc5671349072e490852e800b0d1407a4003800a000c0fa81cb06f204da0d7c3c107e2069453b408d8a2a14640468377057d032e42381af0f7d02f606580bd12251e2e09f829e8a9b08dc4ca40f1820e03c227cc78b01221d821a1c54d00f503c6067823301e224cc1a184f89107220c45c4a83913612644494a81932e0ad2517ca2f0035108e211831494ff007c4f48a7d91c623024cfc3a3133d29ee0cc84208af30ee44848578949b0d641054911895e2442498c357126124360838a49131e285403e890c931f030c489c23912250fb623e83a909490a261b5898f0ad10a1e526828705121fea0b2c3ed02c91f6e2c488c08f471e8c3f987db0f611e8e3d1819f035e1f523d1c7a503321e8a53cc3a31182141428c83ed057d11b6234846d03d929de09a800302c526be10a89ae926b0d6c49a4a758ad2242419948bb886a10dc45d49c78602273204ec36f138e0272539c865086a22aa538c5071181242e0398170866f0cdc19d82d8919f271448588ce861f0ee4484830e8af315e42604a6f87ea0962253c363094d25de01f8197026913de24581fc817313dc05c496784de259a48bc26b122d0c3e187830d067225da0e6c5691212233c2ba85470a5a15b410d8483019209b40fe84c7052206640e6401d803a0e6418082d5056929b61298428847708ec503494b84ca252a535c23f05010ede1db81ea927f11d449f4a13819e12441178a1286630d34198432d869a0cb2197c34f065d23961a888e494d301cc2bd4a01940215d2533c491131929960618a6386c6033c11780f30922073c0f38a618282083a52fc9090ff9297611684a894b70f6c25544bf895e12fa4afc8ff06be257a52cc01500320aac043831694af08840b043b7876e079a4a8c11912a1295614e81608a97152c2c045358a6a144a068c0bf01a1027e02a809e94a329444004a5387460472528c7f705162032057c0bd015d293e1ab88c485130a1414487e6949b0a1c4014a4b8232045c12a4a49818617124a6c5b10aba25322c8c263053d013e027859082fb120c0be49a586a22692523c93b11c625a2522c4751229290e091816c9403151c147497983720a3a47cc22311f1250e1d388c0918b15141b6417d86ae05f23dcc33712f11dd615787748f2b08d450d477586a20cb2387c7950eea02443dc459d8186250a24ec1b90e1d08ae067822a884f109c24e457986721672297c5410521149e03e857888cb048c0f341f9890a085c24e41cd8436159c490852f0ac6231450088f303f207f423280a7039a149c4684a4183de0ebc3f444bd88ea12f24fbc25b13ee09621c3c37d070d282e1c582ab071e282a51fc31b088e0c5a51ec06f147128ee0bb84109473010c0434a37846206f4152496585ca0b8c4b243ad85760ae401b8031075a0582516c0550ee1286e09181ee80b7261402d81608b470b8c2d1494d86a2253215bc029074e))) (q (q (ReplayFast.packedGroup 6 0x10403280b9112e20dc44784531476213407488990216141428a8519035e050c42240e9953a050c3de884501cf0234282810a8153009405440b9906e0e9c01282cf132e2592047c2eb011e224c4c4889880cb1e643bc8065014b025c42c406580ca0294447845310fd029603287790f32009402082cf112e0c044b2855109da024403d87bd00d6223c406884d153a03cc09f81731132221c42281ad0dd901963bc879900820b3c41b8065112e01a6447818f00d2224c4b985050a3202443de8a9d11ce203444c884d01e60fc444381a702c501a622983a9081e213404883210f7a0c4c0a281a480cb20dc1808a808083065407e819500d221643cc819d052a07cc217888f089e11044498899073a0104273858309ba224c1dd814d028221ec1e988450a0628845414041805e024c3de897d063e05041838311108a066406a802501261ef4021839d025e1d4440680e901d6039c3e483490902019403b836f0ad2242402089e10afe14ec28a85650a46152c4e7824b07de241a020c10d054e0d5416882af0abe010405280b880cb024c3de806500f507ce14a819d0f320654034885903e61414286851909d6223c220889901261ef414c807709b20a5a14cc02501261ef403d806b052f289c42641f3906e0e9c01288c0833b1e640ca8069111e0a540ce8859063e2a1c0a789c0833b0a543cc8069106e225c1808859085e223c18f80930f7a0c4c2998898832b01a442c8ab10f3101a614a819500d102a61a182b480d30a542178069112e223c225889907d6052c41b80a901fb237c44540a9938e1e62034c799052a0674217888f08b2112c44c8069060e0c7a034c3eb11260eec1cc8779025e1d440f9888b006e20dc28f89cd080a26ec282850d0a1e0bfc493835505a6159429d85690ada10841e98483095e28a419f8367015201a407e41f387760e6416a81f30039063e0358067031e213214ac323111d0a4e180888f05ca222a0d2c899034a2112113c1f712d1067644b819588a6223a0c8c2cf063d063e47387bc825f089c0c8812f10b2063c34281b30d6d063e09789a30d0a21640c78887033606540ce87da831f1a1442c818f109a1a5c338826304a620340838293052a190c10c86e31416048c23283e307b203141af8984825f06c40e182970532098c37986850d6e0a3c29f85b50dca252447a812f0dc50a6613f829683270c4c1a041918322064c42c849d0e7606dc382419383220a5c40680f303261ef214bc88712521ada0c9c19108221b8434286b7032628aa0c8c2970322216214bc1bd082106a623e82c08327064c0bb81a8844f089c4b842818d66021433e42298192085449a828c844f0a6411386cb155a221c14089a904521b044068297111e0eb42a1422785322ab444382810dc61a9c4a385c10b6a221c11382970ce212fc08189da897f0fe425f86e4844f089c50341a9835221322a1c9ef0db1064e131819287371b3c1cd86dc832725e42a1859507f206e421c41918dc206dc342418f831e06440c987da88231044377889694fb0e7c53e4ab1812e1de253dc6b108021af214cc971101a0a6442c86e114f6040c3cc4a7b8126025c44787bd0ef20c8c4d982eb113210d44494a2b912e1b9437084010d950a660d8829893b71e640c488590126025c3de8a270ef11bbe37786768de7042440646ef8de61004377497184fa29ea43bc05506b6154c49089708b5b00ac4c2429d84ea16ba14ccaad05390a5614a82988547276c15142958b5a0a5451542998ff621ec14c887694f72ab444345ad8b5a221a4b8c97108c5280e20f80851405299e2658a668543070426582a0941f07045074a5f824606fc0ae47db91321f6c3de449f890a085c24f43e9839e129a16fc2df07d129761ca81bf0246059c0c34577886215da4e7c3c114f526261cc89ce92e7007c0904965860226222d1c0330b45108e18e8422924708c44b24759877625ca27cc75909f20254491475b81261d6a252c2ab0949083e52f811e81a7034c09c820e942f2424093868a92b709b44ad49ff892229724fcc317061127be157888a884f109c0f449af83661c424cac48f091a0e52494c26f0d09170e13789ee8b0f09bc2e14559837e282a2a0c3e106be161a295c22d132913d610a8ab0894f048c4ff84278ab2079a1efc13b02b50e6e15786c486fb0df41ef813c825f11bc25340a783660d7410d826b01921214494829109ea109c29e85410a5a159c49081fd142e26bc097839b0a56029a249c41f092514ae4fc852a926f09b44944493926e171a106c4930419282e1f18a0a956f20a40c18790956b10dc40b4ab387ca255a14ec29d10b20a5c443429d85320a72253c22f0922129a500ca0106dd16b614d8802853b0a7442a41f98b5a07e2252c31b0611118623084a4956309b41ac88c5051929d653a8368940306e4500495b920e08544ad441988361062557c1d504ad2ab635382730d090846248821083a30df40e84a9b837a0a7a4d3c9a706d127c620d89530b55264e4c987e493c72a6c46144f5836609ac27a4949836609bc4a485b0892b0d6c2a98921092a0b5a047c0430626023a4e7c43113e126261d08025056925ce218897290e31fb43b380970f19197e137867e834b01ac0d241ff83fe0d2232dc9cf0f190ba632d82e9069a0d4c32f4251910e21c4128884c918f) (ReplayFast.packedGroup 6 0x164c2cc89090ae20cd44bd41c1817a004437186e70382191c266868914ea1aac0de857283831b9c37181070dba1a2446185691212133419985510d5504ee00889a90382124411883e3063e048c08a892302b60a6423d89ad001e04ec1ca411180fe149a06cc233066502f606c86e501b2004405e81070c920da42b489090906267451240d98222063c24b8231151e09c40e086d9092e2ab406c894d071a02c450d42718d960a0c29f8401155a16ca088c275022212cc1ab836d0ad624c451482710d0509d60888a290d0104460c782830d460d5c1b685691212171c4988483095e17742ed856d0ace15ac2da88c90ae2125c352853308ea10842d4893f0976126c088825f07fa0eec233841484e316d450c82450979063e4ce80108183048c0c640bd802208c414180bd01821b9429181c112561ff44848a22818300440608231050602f413881c112562ab42d885c11192063c36086cb0eea1b62138ca1d0e81063e05e8011092e0a0c14f826304ee14fc0e080c10d0a1b2c1a486d30846036624b8a8f0b660fe452140c1892e2a1414f40bd885e125c2668a3680b709d45014013836e2a92008c0110d3a004434b801101b2125c11884af00260d641b685691212016c34c84cb0542098c10584c509020ce4244848711fe19e41ac836d0ada154c20e85d90bae1a4402a82d915320b5a02dc05b0cf1001e05a80b3000d016e1ac836d0ade16540db841b0b561a4a009c0bd0c69004606086e50536036413880d504620a8426581c10ab20f8c091856512ae016c009818f0022138c17b846484e303042a182708537030406c82310536283c08386428537030406c80bd0a86194432b865d046616ba138c4af0d0a1b843658495046706dc4f840c18466030406c82710d161b7c0e085f30be208c418686d7063e118423786d10b7e1b1a138c6e906d2285c2b44233818203641188649020e283c374848b0dbe1a2c1a6829a8183036424582bf06b208cc526826304ea0db42b588c904e20d6406a82a50462182434186810246213c25380cd03aa030433f42bf891612bc05e86410a2e250214dc41b04ea1962119c231129e0a82066c34f075a262a060c1bd04620f9c14d805b00be13b205ec231020e0304524898f046602f4507807d019a182400d42a584622a6a009c013001a018c1e242198e1e0bfc04a80970f09036606c86e301b21a5c06c82a50c8608642a1835081b3036415282e90d36140c37540d9854a0ba4141847d06fa1a7434a85d90bae120c10584af06da0afc19285a9119611d449f85690ad6036408889090abe16d416883270b8e12ec12f83bf07420fac20a437d86da15b42b3892106f911f615282e908fa192214fc231053d0df62b18a3106510a960de80c3020e08c4152837d099915f620088c706d5063e0c781848af30aac18485f7147d0cfe0f780ad03d10b461ac836d0ad224242e384830ada159c2b585b5119212bc192893f08ea0cc446589a5048a12ec24d80d914320cfc16887588ae708c42e94565891e0d7c52d4551846229da2a1c2750d090a8e49e831a853f0a8c14f453f943a1b32060c07f01821712299c6a70d562a243524523943a1d12123c24710e50d4637186e506a21b6228fc79d09721e7a15fc9c50ada0afc34a4517946618d2281c9550d1113fe3b1876f09721daa276ca4b145d12fe43b856c88c30c74230449d83de15f40c34495898a16bc20d8678843f073c13b821f04121e2c2134493805a07ba230c4cb13420f84230447d8c6a2554319447794521982210c2b308ee0cb21bcc47d03dd0d9610683b6861b021420f88c30ad20ee4484830d06ca0de21f7c08507dd104608c811303d1103e218886285370a6c52a43ef883e15e21bcc48b04ea0de21ecc12303d90f0e11b81ee8767067c04c420d83a608321bec12306fa1fa21d6c46f016207ba1d4c031122501961cc80648387070c333439d846e1562088c28502210d260428492868712542b64341919e19d218fc4cb0a990c4613282670df10c1e47d89be85ff1d6c3ab42d38f86024c43642bd86ba086c52285a70b720cf427f42b580aa1b12100c22f12b907fe10081fe8533263447f818e852f254448c4295855627e2008c01113350a4e0848104834f11140d340fd81fa1f9a125c1a101e622120f9c2cf064506b644280f31015069e1e18192834b10cc0864045808a16120cec19711aa25da0cac3c311d504f60ad83c7027903f607e87a8831f16b40b0417b845a25fa0a6c51711a104be28c81ae821b2a9c0cc88d481fb02543b140eb83322762074c2cf057902e64dc89e0811f00a404740a587ee01aa047c8d3128501ae0ba857280d327241b540418082040c40640658862277a020c04100ca222c0478065111604943cc877900d6029441b879900d21de2035c06511160104035808f85ca223a035c89700ca222c3cc8041024a1de405288370ef20b3c44782e3112602443de8a9d113210c44dd40658082019416780b901d21e6442c808f112e223c1758893073a02a4426806b01261ef4075889909b214742c189e081530ecc1fa817b0825023e1678293074225942a780a90126162c447806b0f7a023c42640e98172052c03240b980ca1e6402082cf106e0e9c05c889701d2216444782eb11262334287853b012627843de889901d711044d940e98f32)) (q (ReplayFast.packedGroup 6 0xda0c6c18d006d09d62058036825704ac01b4185830a00da0b3c167006d09ce08c8113018608e40f34271806e073c11d414d877a0532135c26b1519087610e84a8825f1454097423b824608840f3423381b604462948056801f003c0884231801e297210fc00f1329087600788f68413003c1ca4005801e00120fcc00f068907ae00789188177003c05d401b801e006a0f0c3630951075e32f86ae830f061c01b405b8916016a0e1c359118a24720b7c00f022e192a060c011099d00662ae8774801f003c184801100320304306860b0c0e181423a85bf0c0618240e183148183175418482a9055605bc06086230c3606cc2fb831b052a28fc4b6844b10ba184a060c0c100320d5c1b68569121209bc2d841c3882e24b400c418980d216aa0b7c38f0716109400c80c106ae0dac2b4890902de1324316416f801e004400c80c106ae0dac2b4890909aa0e0c1c7840d072211fc2fa816f1156187a0b7c35706d615a448482a908ea229445e816f1156185a0b7c4a501060c0404e40c18032003c310862f069a05bc315836b018215a20b7c019001e18841a686190c5e0e441c1847f061200dc0d9836d0ad215d448484f302de129418a80830c22262c04f80b10f2a173a0b7c417095e09bc2624019801e004430e86270bce0e441c1847f0c2a006426783090552229415788b3063a183a00cc615001e189c2f3862900220e441c1847f071e189420684d5123d0056169879e801f004400c800f002a18240c4806302de070c0848a2d0bc5070e2bc860883130c24154854082df00642e640c1921222aa040c4af12b5006652c816f018600640408a09064502060df80810181006611c838f00320e0c206844108a2113c2528a39031d05be061823901020e3c1c1841302de062452c416f871e00640b7818a83130e0c1c7841314120c8c1f18081071e00640b785790312052c0c7c363068d06260c48036810328140078019071618241ce80808023004401b418b831600da093c35703f2271201bc0370cdd03b625f8926806f03b401b81c3024e199c338834d0c62230c0c785690ad615b433189091192159c33b84af151619d40e78225084e075c13184c50cc2087c20b841b0ce6078405881eb08de0c5433585bf0cd1078609386670ce203b431888c30ad2242433b84af038600dc0c786630ada159c5458675044a0d342b588c9039e109c0eb82630856248411884630cd103b633b81c3024e199c0768675115208ec0768675038619c41a688a9136a198a076c1c30ce211d433585bf01d900de3328037024e199c1a08670806f1994093866704d200dc33986711402097433b4037885e049c33382690ce20d341b68569121212dc2618489090213144ac85750a8e15ac2da8497038608dc1f1867704ba2454147895f101211e41e9857f0b021454283854b023a1f5c3e68141006e1d8c40282d50cd1075e143813f0411070e0eb81c3046619c41a6836d0ad616d409386670b3a199410e834083af19c409386670cee08cc0e180cf069a0db42b585b5119211bc48a8331016219940e78223084e078433a83b71262098c0eb41e18446073c06781e0847709b4331418f869a0db42ba85470ada24842b489090a5a09b4245818f098d08ce0938108846319c43268902843f19b42c38660824f0a0c2b0812683830d342be4127838619c41a681270ce60dac2b4856b1192087c11841278386049c33489a90cea19c41a681c10ad6232410f84770cc9070e4cc81c1918619c2093c1c10ce2070c49385691212049c33041c1846619c41a68927038215aa119c6710386249c2b482318cc224241998664824f049c33141c3838608cc31841c3847619cc141867106d215a448481c3046209c433b423b8ce608ec33a4233846619ca138c5910b6108ce338834d0466198c24582830386243c33b8263041508ce338834d06d615ac464821f0ce2199453384770ce905360a683d4843b08bc1b180cf0186261c10e846f122a19da10ec1ef029e27fa0f0c49114c2261a0e0c8c9043d06f63e184b90f81063e1ac89b50192085427a84f712b20a4407182610a6a2a9a0b5c359061e167a09dc0550686249a06cc1b101b2229a083ca73116103c642f840f10c1036621a88ac817b12bc47e4011802217cc2f880bd0dd6243406c84cb0275036600886e5017a1bac0c786ad0be217cc48686490dd229d434540118022036405e86e3099617ac2f4890d0275004611880d90022283c26581070275004600880bd0d121b3c25780f10c8e0d641b485690ad615b448485b51242004411880d9017a12bc2f785ed03e20a0c091899d0d5609cc2e884c5067a1224243841d02d6014455982b482d7038c06f821d016214c40f7837b08de100a078c10701e2030c49988f90dba098c028834b06c2230c49786c5073626042b640d982d6063c35386e10d960364342416b84660d6400881c1092208c4304836d0ad215ac48488c90b6a09c434386cd095e0fbc36a818f0db61aa413984c5082e06f40918427019a1b0c16488ed07ce0f340f0829712ae12740b58a39063509c61ac836d0ad616d44648011046209c43408683095e100425d846f11de19fc09180cc84e3063c1ac836d0ade165453a80130d4508ce0e082330bd217ac48686428467070400886090466284c48642338c8a18f4319841b0026) (ReplayFast.packedGroup 6 0x23241a68230827f04fc37443c783661a121b2c4970b5224c4058826306c90f161f3811280b306fc091805902ce06121dbc7f30eda025c3c743af8f961d7404a87a0875b1dbc3d987f486c30d8408943a98f061dc2000c7ed1036205c3f080010f9d079e40c881b08661fb20eac1d503cd017654b811280b3017402c42f385e6044a1cdc18d075e0e6a1d0c0c114a10e761de89b6873706344e18184872b12c423881c087230cd4020438f8246295a164c2c90225004600889f285270044149438b802229ea140c01105010e0e008891086fb004454f437b802217821bac0110bbd0dce008873486a30044358434f80221c7a1a5c0110e6d0d2600886b2868f0044390434580221cfa1a1c0110ca90d060088652866b004426843318022134a13ec01104f90cb6008870886470044380431f80221c0a186c0110e090bc600886f685a30044327428580221aea13dc0110d6d09e600886b884d70044347425f80221ad2125c0110d3d089e008867c83d7004435e41d9802218e20ebc0110e7907260088722838700444fb41ad897220a20d1c4ff08a21d9a0d0c123044207ba0c9c2f102250186030811282fb048c0b0415180221c1a031c40100c504fe12e8040822704fc168867f02a205f409f81130c750546360813f02fa070c1ac86bf0d22230c0a8856a82fb1a8435f813f04d21b041a6852f0d8d04fe00886ae82271b0435f88c30ad2242409f869102262994362411382261b1a0a8c8c90461052e1f18237024607aa09fc11f0d8d04ce0d9826a82130044084411b80fe0c32089c6c1126200440eb40bd88ea24c41ab80bd050a287a075c01109aa0102017c21b02f900ae015802f0319039e24684a3094207640f44001873e235c2bf85810a32141c26c8001024102de09183c2814b00443854093802209e2046c79d0f8202443bf406f8392097a02cc0af00b1018e037885700c61eec04980b680c7018c44a888d112e111c4d9406f802201bc3dd8063112a2a74446406f811a1e5c0378843007e02443bb814b0f2e20d40c5802302aa0544448887901d6141428a822712d222140f881f504f621ba046c80b02261ddc08d806f108621e401e8063112a0294425817f106a023444880e70f7603cc44281a103ee04c4097caa30a25039e07388890b46223208dc15302261ddc0bf88351016018c44a80a5109601bc4218891011b25cc2828515011a234412587ba8227202c0318895014a212c037884302fe20d40aa815111220ef41cf8113110a03cc0d187ba822721e441a81a103ee279c099406f80c622540a18777111a112c09f806f0f76024405bc7970206202a037c3c713a2064c0c54063824601bc42180b7031a018c51e81130eed01be03180b700de0632089c0b7031a215c4468835154e238c19a40b7816e0f041dd8112816f04bc3cb8835023622440a28153108602dc289850711b502de43c8063016e20d208dc11b0eee223441a839f12e6143c29d81ad07ae0b3c5068896835b00444468aa9112d04be08d8777111a20d4008833502ea1414287884b0a7604bc421814511220e7c1dd81bf112e06b41eb849709a506b616782d5111200cc15d411b82aa224441a839f00c604742828143108604bc513884a822722440a2884281d7046c41a40b78a3606b2031c7bb065a215c03180950eed018e1968857066220d444680630072011c42180eb0a26141c08588890b4624ec4484063911a0c8c198802b065a215c41a831f11220d040318113005620d40c380710036028c06a80bb0f8e009c0908027016d0c8e446832d10ae20d4191814911220e7c1d488890216143c29d81f313c10c8e19688570f7620d4421803f01d6144c283810b11120b941914341859e0b941cf89e1111216040148a70865b0cc43dd83410eee05d442583730a3a13740a1832c868301443dd8331106a1ddc446817510960dcc28e88d3066b25cc44885a302162222198c7bb0f2e0cc40c681550f2e0cc40c68143106a22443cb8023108629f44ee433181221dda196c9dd10850c7e22a889683d706fc0b041d383a622dc45a843310cd074e45d8869086210dc435416b844a07ac0e981e8810b02140b541e1845e0782088c01f0221044e0898117030d08461128210863303fc3e9418f8472063a050c0a109e215bc1b7431582da0fdc1f98186861f048c066405980b2006a186c07d00350c260618a4085ff1164227818c82d7107c0b542d386b2135c1b4422984ca08a2150c2c3063109ae4e2854504d50876208821c852f0f74150427f802209fa118c221052d005e00b823085a306cc33f42bf93f61a2a15ac7790f0212e43bf42ab8fda1eac04a8766803300642d8412b82560632154c26f1271031606280bf003505be05f80c502dd0a961ab849900d1078624881e0854308b41ef40f18fda1e3404987aa817b0d5c05e406980d210f206cc0f101b210dc453423b92020cb201bc23b006d003e0078036853f1d2401b429b87b200da14cca5f006d0a5e1f48036852b1e5401b4231846200da10fc21f006d0a3e55b8036850f0dd401b4209841200da0b6c16d006d0a0e50a8036825304a401b4181830200da0bcc179006d05fe0bf80368307060c01b407f80fe00da0b9c173006d05de0bb803682eb05d401b416982d200da03ec07d006d048e091803684ef102401b41bf837e)))) (q (q (ReplayFast.packedGroup 6 0x302011c123000606fc0c3844d103d007601982ba8037096c0034003805a000c217881f046e0cc2001c01b005a01c400181770fda1f3c078829f047e1e3446d850b0a72201c2c687fe800700b403887cf00361e3440c899f0a1614e400d878d007e1d9c04887ab005a206440381050006196c2008261047e242c1bf80348007006c082850d09d6142c29c85050a4a145401680710f9e063401f87670f1a02443d5807310320e8c011807b01261f6400e881702a61ffc00187f9015a028c40d8a7f0a3607c417b880e8147201c2148a6d047e23a4407401d8a1a153c00d878d020a00fc3b38819100e007440984ad103a12e43684093803604143c6803f0ece02443d5804d02dd00fe01680710036063440c87cf0f1a05540a1899f102e1f642828515144e0ef400d87ab007e275c09b81f1014501c600d817301521fb44388819029e2ad2016c01b005a03c40b9801b005a03c40bb881f103204fc3c687cf0046201c224881b07d601c440e84070cb612b40824071874612e439c83a4805b04fc00d878d100e00b43f688e7103205cc3e7807110360fac40f8457102e267c4e681050a1e196c27084ad0a9212e440e40718892207a016c02d0036048c0d8813f031a10fc40f402d827e06c400d8871012600b440d804300e1024e054814f019501c600d81b110e2063404980e9017100b60d88871005a041200dc1750fda201c00d828b0ffe03b440f401b803628f4038801b02ea05e405d8767027e1fb40458087059a01344ba87d902ba207c0868443103502ee0ba87ed01ca206421781e7032a2ad200dc175003601c43d587ed055605e407287cf1032294c28285070a2a148405d87d9007e27744eb81311036205c0ab87ff03ea07dc3fc8a6d101d02ee403814702921ffc55a88d8803701c43d5811701ca20640ba87ed0556065c0cf819b005605e43ec881b101e1f3c0a380470292080c18a813d14a6006c3fc823f03e2071c28240a38f5603c43c680910ece050c3ec81ab04fe203a049c78d0f9e008c11e80a302ce01cc07887ab028605543ec8817007e0e7452381ab03e2024c40740a381aa1f3c3c681170036028c08380bb0f89041e01189f481d321c43e7878d076200c408389cb01d226ec40b4107886a272c40b40ed846e030206cc3cd027d02e63e7881f1026113421f810b074e205c05c881a8197036422f813e813f09540034067871204fa012c35f0595001e12580ed027e07ec01281b9000e06d414d4025819603b409f81b904461a9c1b4856f0b2a15d4279856d0aa615a4484835900aa027c1bb81f30106019c08383d1029a0b5c012807b09ce13a446985391182048c41986fd115609820a6c2c3058a0c5c397410784460d6421d858905b2105c150872e800f088c35383690aea13cc2b689210aa60d64065829b079e0f1402a809f05b60ddc19b82d900ce0a9c01280df058e01ec27386c90bfa001a076c0cb037e053414d87170bfe04e2065c0cb01da041c14d83c5036b08cc19a817a820f0a6c11683c5037e045409c40ed8d4e032c125814d04461bd40d980ed027e06fc049808504de1c6418e885a81db053412582230d4e0d641b585690bf617e42b78595121206d4065c22306b6053414d86a706d615ac46480cb046e048c066871a8197088c125835b0d4e0dac2b588c901da0a4c09f81b90312105c02a89a7010607cc17683cf020e0cd414d822d027e258c3bd887f0286033406586fe820f04fc19a810685271a9c0df82ed079e088c1ad814d05360dac2b588c9046e048c08a80cd06f103b60a6829b01da04fc0df871d0c0204e2076c24b037210bc11180550d4e07cc4d3808301da0a4c15787328527088c1ad836b0ada154c2b5855700aa0c0c16b82c3062e1cc2076c2230d4e06e402a80a100ea035418080ed01620a4a176c22300aa0d6c125839903720bb4353836b014215b4180898287331a9c09f81bf05360f8c111805506b605341b5856d0aa60b6c19b82af09fa084c08a837982721c6a176c22300aa0d6c0dc843d0b32155416d82af0d4905360a6824a8537092c35386ab0446086c2d2867a836b06d420d826f098a12d42de8967087610e4244839907f6246a111c2230d4d08ae05880510401088e31b8223045507861aa85bf055e11bc16d83cf03c1088e0fd82230d4a230c2b588c900c20c3c351422b8c6e092c0a6868d0d4a1a8c06188c30ad623241158223061e0d8214bc12506f20b020b5c13f071205aa0a5c14b027d08061b1820083f7092c346814d829a1ab20e2c46f0529053610786a6824f1214093849f08de11cc14d81c5029a07ea0b5c31d05920bb209cc123052e034411b83e302b604e408d8185031a0fd40b5820887b706fc09f42cb85960bb21ecc2330592044a1ebca9106d10f4e23781a08727048c0668233078a12a217ac2c9062d039e24880e682d70e4c0b542cf8a3e1e6215cc2cf05710aee16782ba82270bd408942ed85da044a177c2ef02250c7618e811285c70b8c08942e585ca044a16ec2dd02250f361f2811287130f84089405f80be044a1afc3db02250b9e173811285d70bac08942e185c2044a165c2cb022508ce1af8112804f009c1194005949e00121a6c36906b2032410a850084f3085408f80c9071104fe19a86e104f20d3409f86a8869b1ba436d88c30ad2242408f86990ad6) (q (ReplayFast.packedGroup 6 0x4ac133868b00622914341412b81da04ac1ab836d0ad6232436886df02bf08d4187807a825724c4076c03106de15a448480c30dd6047c34d810d00620dbc2b585b50186071448a403184f607ac1b7856b11920d4412f8031050a1dd403d403186de15b42a9856912120ee41a88227146a0a741a4826b0062262c11581e080630d8c056803080cf07643218109000204ac045863f00ce1ea43da828b01da1e9a095c109000202b4493856912120d540af8497025618f42e485cb0c6619240d9820b079600141ed87eb0fee121c244841d0562022448287ee82bf0424000815f015a019c0d9863282bf249c2b489090256191c2d8864880cf0424045863f0f4a02a43da403180ce05341ec822f0b1e00c40d4415d80a2028a03dc3db01b201ea0acc16102b6011c11e4155855a0f3c16a83a900ca1db20a7c77101121da2095c26f0c650136026812a829b08cc0b54149902a1fdc3ef87d3104a1ed40cb8029073904fe11f89ec827b10bc0f9400783aa001a09cc139027d028e051813e826f10bc1904059800e016409f4135885e0e6a098c42f072104be0d1813e81cf08fc073411d94ca001a075c42f01d5046612b8006822f0bfc09f410d84e2001a07fc299027d03f610f813e81eb2abc00340f3885e0b7a078c231000d005e0038017027d03be2a6813e81d314ac09f40e5885e0a1a069c209027d032e53780068177292c00340b98386001a057ca3f027d027e2178386812f10bc1034095815e001a048c42f11d5023613b813e8113115409f407388a204fa032c447027d018e222813e809f0f8c09f404d84ea04fa01bc1cf000d00961198024806b042400040338b8607aa00ec255013d004612e8062800b00741718011000a06fc03d4011821200cc01a83810022022400e82e305ca048c01b84ff009a208c41387d112e6143c29d80651056111c49e404d803a0b941718089002204240198037009a04fc18e845b011603f425c80b90fe101360848033008310bc19a403782120cd418e8447011602ea019c03507020e5c1bf807d0022022409188290fa620bc406811d0972142c29c8261047e05c43f1824304fa2042002c037006a0e041c2807d0066004400e82e305ca0b840fc80ef000a03d40ed8331011a209201bc0350022042407f8294806b00d40918089031a06fc00e8321024602240c582dd006e0a8c00e839706fe004417182e505c2048c4858073010e0134027815f03b60234020825706fa20f201bc011006d00d60088035006f041414a8108802302440918089076a0e040c580f1027e007417183f702d2004401b8335019502460918089076a0e040c58091012a05c400582c0812b11ac01b825681230ed41c080f1003a0b8c17284ad020a042419a818f08fd00de0918089076a0e040c5811701e2007417182e104fa09fc0b38253066a05ec23f8469006e088406980c4811b007416e82e10246023413f81ff03d1023604a808d027e022400e82e50246025c12a8335107e10c421b8841106226cc0ba8090812f0cd40088838812b0e7c020c08d012a007417182dd05ca0b8409180e9008201f40ba8087009a057c0728255012e001a020c01d01160c4c046809501120b8c1708123031601cc043800905820dfc0b8823f04ae062c0398087027e03cc027837d008222fc08e850b0a7206b413040e9811a03a41904107847e09f2074c08d012a022400e812301d2001c083817504fa025e19a8096820f0b740c5831b0852002c49e82c081d3023404a8089003a0b9411f8107066a010407485090239041e0ba825a812b0234044801d05c60b94091818d064207b409f80ff012a0c4c19a81d2812b0cd44b5408d8112007417182e502460c74078808b06fe0e5c1da81ed020e023404a845b0632024204ac18d01fe0eba046c1ed011a02540f6844b08b60474061850f021214ec032882c811b025422d808d01fe20a204ac42f031a03fc4b583ad088e2384287853b07aa0eec04a4107820e06340b680ff047e03f41d683af11c2142c29c826109722082083c42f0896116c41e8893110622d43be8405116d03c60448123070206fc0c640918f6e1dcc048879281d30ad416780910379022600e8089063a0ec416e89fd0012002c043840d07e60c6a044c01d05ca0c84229845113fa002400580330112086204ac7b10eda02543f940cb913a2284218889e803b07cc065801c81cb07fc13f401d8246007415c82750319032e0df81f281770afc3d687b10aee1eba05cc1a3097202543d740ad863a04fa054c45b027d027e003809784a2025c04f40a387120c741ec4097812e091a049c119022e292c00382510126025e12182411091024e08c81171496001c12382508097012c043407b846a01840be407194c6001a016c123005900fe0e9845d027d00b627c818500e615ec27c8185000205740d383b7007e1f541e087cb0fce0634227813f02b2084c1e783f9005a10f42cd85471542141428585150a7227ac4f489170a220a7a01fc4f9030a00040ae81a7076e0634227813f005a025c0db87870f1204bc4f5402d824600b427c812314d20612016c1050ebe1d843aa800109f206340c2815d0eba113c0d3813f076e06dc1e088db0a0a145409a803902dd008e54087d28003000440f400384b2001a000c3350246000c0df81870046207c21f8001092e) (ReplayFast.packedGroup 6 0x11bc003835104be16fc00080ad001e001c1a8825f002e00941318019002a0354084800d08de240c058810500ea16fc00080ad06920c141ac836d0ad623242b483b90a5a278c04e89b10616035c06d81a5067203c40fe826a802f005c00383510032005406a8109001a11bc12f89030162041403a85bf000202b41a4830507fa0be411d82b3016a02cc192837b06ea0d641b68569077215ac25983070492136c07d802713c626c41858053077e0ce419384de804f006400a800d08de001c12f83510b7e03540848001015a003a012c019002a003423780d50212240c058811903ba077c07a810500ea08ec05d85bf0566000408d80ad0116003c01c87a113c6009c3d34017800e07aa00ac00704f50036003827b024600540068017003201541ac836d0ada24842a98025042607bc05880df066e0f6c2cb402580320154003802a802b006406a8035001a005c00c83db002a015400380250246045c0ad8213005713f409d80c9069e0abc1a34025804a0034002801901aa0f6c00a805506b20db42ba84f300ea01fc04c823d010600e401580630246040c0a4402b801a006406a807f047a01241ac836d0aea13cc02a80750132020c18d8190804b00340c8801901aa0f6c039802b047a012402180ae802f003400b8015000e003400c80d50212000400283db00aa0d641b6857509e61dc4016812f029e1d843b28075065a0ecc0aa401780320354003800d021200041ed805506b20db42ba84f3002e00b43af814f0ec201d40ce8098802f001c00683db002e00940748382804b001c00c80d5021200040328073005608f402187a3044d005e003800d00320354084800103e20154417876f0152019404480150fea20ac41187dd077606640dd4015803203540238141028e124c11e400f800e0a02006c00d000e12bc0f5400d87b600bc056807b002e0304003802500320d641b685691212003424184c1014a0d2400c8359000e0db42b685670ad224244b782630126120c2b585b507de0c7c2d08475134a0a2425e82f1002a084c122800f006e0d9200bc0ad004a001c1a4801906b2001c1b6856b11920fbc00b831e805f006406a8034804b001c1b983ef06450036003801902a202141a54007800e1b7c006803300320d641b6856b1192001c01786eb0d16009404280310dad00ce00386d08063028c0a6805f055a049416085b7076a02c41e140258b7e0cbc23780b1016d0036003802f0e9a0034019872c801b001c00c800d004a1d2c1a9871304da1d0c00c80c9042a016c0d98747126e05740e54025801a0064064821506b20db42b68921004a038a006c019000e00bc06a874d05d20db42ba8547152a1c52003c02f0032001c0068031135e0202018c00707ae0062006c00700320f5c0038019001a0d4c00c8279004b01440a5400d80321c340d98080800f011400c80d500ce013c11b83db0246052c0ad80470062003405f8007047a0a5c12e813f14d6009408188028063013c11b83db0246052c08a815b008e006406a811b031a2aac012815902120a0a012c04f046e0f6c08a81230296056c023804d08f6063406980fd046600c4012404d80320354094833f047a046c119804d031a023410e40178296013c11b83db0246056c0238115016e03bc19f8393018a123c24680e7002d019e022802f00321cac39483690ad615d4464854702460f6c06086fb0e561c9400c81b3010a0aa4432872704260334056404580320354110803307b604241d04033809e08941ed8115027100be017803300320da42ba8547043601140d985c305210116022802f00ce00cc33c801906d215b42b385690a5a086c1ae80c906e204cc093834c806700cc033801900e2021c0538684810f121400c80c9043609744a58265045214f406c852d025a03fa038c02f0d2d01ae188828c80cf1b94017869d00320d740e6836c805f00bc02283d300320d74372836d0ada159c4a2402f808a00cc24b801901aa0424082802f08ea019c1c6807101720304035896b145a000403dc0ad011501c600c80d50212086c12e82210ff5019e060882e805f0f4c00c802f0db10116019801900ce01c4022805501b20f6c1c740718162006410d835d01aa042437280dd06da01542b486d107722494000833b015a1b5c15f830a80cf02c403380190dca038434e40678162006410d84fb0db20b4c34a40338032014410d8067016200cc37280458032086c058804480cf014400c821b06ba019c372836d0ada1b7c2b3892112c20ca43dc83d30d39019e00c80510436019c1b4834d0ada159c49088f3067a1ee44d2846f03421a52033c01900a21b6415e88e5021a1a5a022c019006613ec36c403381ba0062018c3db009e08dc09184ab00e6063200cc06700661b9400c8031012a09cc0618044806300c41e3803104d2097408383db10a9006637286cb0db21b8c00c89290061006600c807a80b3021c17a40459322052c08d80588067019c019804500e202f436489d30d2502f6019836f0ad6232405e815f0d2902f62b48909008a047c0184071806602f2022c6d10dbe0dbc2b588c902bd00ce019823904e60d8c06180cf092208040388045020e0344108820d02360f24069814107b6063205ec5c3006100ce095816101da00c41368167006602f434a4167818604320b0c0ed06ae00c41b6856b0b6a))) (q (q (ReplayFast.packedGroup 5 0x20400680008007008c044801280030074007825d0022000411c8003003a003c012827f0b86227c06580188007003c000825d02cd000600e800f04ba00b400880250212000441487f7004602240bb80030466006c102827e80630034432402381120232009c36100c200ca007c00f04be09ec4618569121200e4113400f803a00c4011811d0026003c1a2401383d6089c009801c80470074011834305a2004c1a0403382260014179402381aa0424011400f803a0724186800f053a00ac0234023803a008c24b8031802207aa011c28503d612bc0f5806704f60d641b5856b0b6a12ec00e846f04f600340008005102a097c157832b004601441758a9301b9008e00083c500b900763688351003a1b2c1078692803b008c00e81670211008e1a8825d0d96018c1338680803b00040028089001a2054091802280330fb400c4011803a004406080251102200409181011481004600880330062014c38840118066086c00e80310022190c0918308802300c401982170436004432181670d2d00ce13d8031806227142b685670ad616d42b4890906ae00cc01883570026030400e8227004a00b403483cf00e2105c03d88b9110201240848181061100c6344801386de15bc2ca8012803b00c4060803f04f60074109828504be27142b68567010611d44d2889b090a01bc43a803704d500fe01f825f04f612cc022847500e5011625981d7070601ca01fc213007d00c60298030807f0974022805b0b76151c110806a80630884018803f046a194201fc0310df212bc016895a8063084c016836f0aea151c14882210b85007600e815303c6079400e83ab046e074423f8157046a11b4084808500fa0eac060896b00960194000401d803a07944ea8104803b08dc0f1801d009a03040c3803f03a200c200ec237018207741108175003a29ac00d405d81120172029c02d0056014a023c953008d014e023895300a50246432883b0ef6051453f884680bb021c00282c900b902361648086800f179400340118022001a044c13d000d021e09b8006810b04d40034083872a001a040c131000d01fe075800680f70a94003406980d2001a039c1c1000d01c60c480068027004c00340678716001a032c0f3000d018e500800680bf1064003405b9326001a02ac0e5000d014e4558006809f027c003404d812e001a024c853000d011e2d58006808b1f9400340438ab6001a020c8f1000d00e6199800680671bc400340318122001a017c0f7000d00b60dc80068057106c003402787fe001a012c401000d006646e8006802f10e400340158876001a007c1b7000d00360208007802a006406a8109001a) (ReplayFast.packedGroup 4 0x5c1b388470b26050c00a4021918220ea00ec003010e048c41d808f1145005e127824d06ce042c2c985051356005a00cc003010e0044091883b114600a44478753036222bc00e8021003205d4428810b0a0a142c28a85190a72002c127824d06ce13bc2c9801500a2050c04d8a79108d00560d88193079e051400a81af108d00460018011010e00c2000c001057d008e000805e803b279400e40218602007200dc0770039006617d801c80270bf400e400f842a003a005c00104c10016013801c8007007400d801900120b240068003009e00840c0817700aa002c009807700f2042441287d30fc620b409083f10a0a146401581628007002400d800d003200140018828800b007401180050602000c40a402380061e4200dc0190012006c0068021801e00b43fb80038006042200dc00900ea0064164817f02ea002e0078001003a001401680130212002c028805d00fe0304372828f102a20943a787d30fc60dbc04e8027054e008417d82b712e615a42ba803b00da14140888519021e059406380b301f20924055401980020f3c372836f0ade1654020868a801300d400c82c906c2002403082ee8017003c000802d01421b92004c0190592004c00c8a110012002c02c4019806a000436f801d00021b9406181c50b7d0046016800e8003)) (q (ReplayFast.packedGroup 2 0x22c400382e702a602443bd887d001e007c01e8056802b004c0088003010e048c00a818b137a00043df4015810e10b40a280068027002c00180870762010c01188b08017000c0438011024620ec44787530362228c1d3802900320fe40c181770f36214400d8013003a147429b80210a0a1454005824f049a) (ReplayFast.packedGroup 1 0x60224004808b000200343df4003801a004c00580110006021c0918015108e22bc002883b0362294c28684e5005e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15005 : (runProg 6 (evenMask 217) (s15005,get4 s15005 0) p15005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h40 h63 h64 h78 h79 h84 h87 h90 h94 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s15005 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7361 u16 16) u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1393,Z2748,(R Z4546 u126 126)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z7765 u64 64),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R (R (R Z1624 u79 79) u87 87) u127 127),Z2999,(R (R (R (R Z5227 u15 15) u79 79) u87 87) u102 102)⟩,⟨(R u110 (R u78 Z710 78) 110),Z1962,Z3439,(R (R Z5543 u87 87) u102 102)⟩,⟨Z1134,(R u113 Z2508 113),Z3794,(R Z6883 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7388 u16 16),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u90 (R u84 Z1441 84) 90),Z2810,(R Z4684 u106 106)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z7816 u64 64),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,(R Z1673 u94 94),Z3079,(R (R Z5259 u15 15) u79 79)⟩,⟨(R (R Z908 u22 22) u26 26),(R (R (R Z2099 u72 72) u102 102) u112 112),Z3546,(R Z5666 u106 106)⟩,⟨Z1159,(R u49 Z2528 49),Z3840,(R Z7053 u16 16)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7487 u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1467,Z2869,(R (R (R Z4931 u15 15) u79 79) u106 106)⟩,⟨(R u78 Z496 78),(R (R Z1782 u102 102) u106 106),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R (R Z5280 u15 15) u79 79) u112 112)⟩,⟨(R u84 Z1018 84),(R u107 Z2228 107),Z3616,(R (R Z5828 u102 102) u112 112)⟩,⟨Z1242,(R u49 Z2588 49),Z3882,(R Z7169 u64 64)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z7674 u40 40),(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R (R Z1544 u14 14) u22 22) u26 26),Z2891,(R (R (R (R Z5208 u15 15) u22 22) u79 79) u87 87)⟩,⟨(R Z588 u16 16),Z1874,Z3328,(R (R (R Z5303 u15 15) u79 79) u112 112)⟩,⟨(R u84 Z1041 84),(R u107 Z2277 107),Z3719,(R Z6767 u16 16)⟩,⟨(R u90 Z1343 90),Z2671,(R (R Z4215 u15 15) u79 79),(R (R Z7326 u16 16) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7365 u16 16) u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1407,Z2764,Z4576⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z7778 u94 94),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z1630,(R u63 (R u43 Z3016 43) 63),(R (R (R Z5232 u15 15) u79 79) u87 87)⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R (R Z2017 u40 40) u47 47),Z3491,(R (R Z5549 u87 87) u126 126)⟩,⟨(R Z1145 u94 94),(R u113 Z2512 113),Z3813,(R Z6918 u16 16)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7394 u16 16) u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1446,(R (R Z2837 u87 87) u127 127),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R u1 Z417 1),(R Z7834 u40 40),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u113 (R u65 Z1714 65) 113),Z3102,(R (R Z5264 u15 15) u79 79)⟩,⟨(R u90 Z926 90),(R u45 (R u43 Z2115 43) 45),Z3557,(R Z5695 u106 106)⟩,⟨Z1164,(R u113 Z2549 113),Z3860,(R (R Z7059 u16 16) u94 94)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7587 u64 64),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1472,Z2875,(R (R (R Z4935 u15 15) u79 79) u126 126)⟩,⟨(R u43 Z522 43),(R u107 Z1815 107),(R u63 (R Z3237 u47 47) 63),(R (R (R (R Z5286 u15 15) u79 79) u102 102) u106 106)⟩,⟨(R u84 Z1025 84),(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3620,(R (R Z5854 u106 106) u112 112)⟩,⟨(R Z1276 u26 26),(R u113 Z2616 113),(R (R Z4053 u15 15) u79 79),(R (R Z7264 u64 64) u94 94)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z7684 u64 64),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u63 Z1576 63),(R u113 Z2921 113),(R (R (R Z5213 u15 15) u22 22) u79 79)⟩,⟨Z602,Z1880,Z3376,(R (R (R Z5308 u15 15) u79 79) u126 126)⟩,⟨Z1077,(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),Z3758,(R Z6774 u16 16)⟩,⟨(R (R u90 Z1355 90) u94 94),Z2675,(R (R (R Z4234 u15 15) u79 79) u112 112),(R Z7335 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7376 u16 16) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1411,(R (R Z2784 u102 102) u126 126),Z4612⟩,⟨⟨(R u8 Z354 8),(R Z7787 u94 94),(R u8 Z354 8),(R u8 Z354 8)⟩,(R (R Z1650 u16 16) u64 64),(R u107 Z3035 107),(R (R Z5249 u15 15) u79 79)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2029,Z3498,(R (R Z5578 u87 87) u112 112)⟩,⟨Z1151,(R u113 Z2518 113),Z3823,(R (R Z6931 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7433 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u90 (R u84 Z1450 84) 90),Z2841,(R (R (R Z4922 u15 15) u22 22) u79 79)⟩,⟨⟨Z459,(R (R Z7841 u40 40) u64 64),Z459,Z459⟩,Z1743,(R u45 Z3111 45),(R (R (R Z5269 u15 15) u79 79) u102 102)⟩,⟨(R Z957 u20 20),(R Z2178 u46 46),Z3581,(R Z5736 u126 126)⟩,⟨Z1201,(R u113 Z2554 113),Z3868,(R Z7065 u16 16)⟩⟩,⟨⟨⟨Z141,(R (R Z7622 u40 40) u64 64),Z141,Z141⟩,Z1477,Z2880,(R (R Z4974 u87 87) u112 112)⟩,⟨(R u107 Z554 107),Z1840,(R (R (R Z3314 u112 112) u126 126) u127 127),(R (R (R (R Z5290 u15 15) u79 79) u102 102) u126 126)⟩,⟨(R u84 Z1032 84),(R u43 Z2245 43),Z3641,(R (R Z6597 u64 64) u94 94)⟩,⟨(R u90 Z1283 90),Z2640,(R (R (R Z4193 u15 15) u22 22) u79 79),(R Z7305 u16 16)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7704 u64 64) u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u63 Z1585 63),Z2952,(R (R (R (R Z5217 u15 15) u22 22) u79 79) u112 112)⟩,⟨Z614,Z1886,Z3395,(R (R (R Z5494 u22 22) u106 106) u112 112)⟩,⟨(R Z1094 u87 87),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z3762,(R (R Z6778 u16 16) u64 64)⟩,⟨Z1360,(R u49 Z2694 49),(R (R (R Z4246 u15 15) u79 79) u126 126),(R Z7339 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7384 u16 16) u40 40),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1423,(R u63 Z2795 63),(R Z4640 u102 102)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z7795 u64 64) u94 94),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,Z1661,Z3067,(R (R Z5254 u15 15) u79 79)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z2047 u111 111),Z3517,Z5656⟩,⟨Z1155,(R u49 Z2523 49),Z3831,(R (R Z7008 u64 64) u94 94)⟩⟩,⟨⟨⟨Z88,(R Z7467 u64 64),Z88,Z88⟩,(R u90 Z1455 90),(R (R Z2864 u40 40) u64 64),(R (R Z4927 u15 15) u79 79)⟩,⟨⟨(R Z481 u14 14),(R Z7848 u64 64),(R Z481 u14 14),(R Z481 u14 14)⟩,(R (R Z1778 u102 102) u106 106),Z3176,(R (R Z5273 u15 15) u79 79)⟩,⟨(R u84 Z970 84),(R u43 Z2222 43),Z3602,(R Z5772 u126 126)⟩,⟨(R u8 Z1221 8),(R u113 Z2558 113),Z3878,(R Z7117 u64 64)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z7659 u64 64) u94 94),(R u84 Z175 84),(R u84 Z175 84)⟩,(R (R (R Z1516 u77 77) u94 94) u125 125),Z2885,(R (R Z5042 u106 106) u112 112)⟩,⟨Z568,(R Z1862 u40 40),Z3318,(R (R (R (R Z5298 u15 15) u79 79) u106 106) u112 112)⟩,⟨(R u84 Z1036 84),(R u43 Z2249 43),Z3680,(R Z6732 u16 16)⟩,⟨Z1306,Z2659,(R (R Z4207 u15 15) u79 79),(R (R Z7314 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u8 Z260 8),(R Z7737 u94 94),(R u8 Z260 8),(R u8 Z260 8)⟩,(R (R Z1619 u79 79) u87 87),Z2963,(R (R (R Z5223 u15 15) u79 79) u87 87)⟩,⟨(R u45 Z637 45),(R u45 Z1892 45),Z3417,(R (R Z5527 u87 87) u112 112)⟩,⟨Z1127,(R u49 Z2496 49),Z3767,(R (R Z6855 u64 64) u94 94)⟩,⟨Z1383,Z2734,Z4469,(R (R Z7347 u16 16) u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7362 u16 16) u94 94),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1397,Z2751,Z4556⟩,⟨⟨Z300,(R Z7767 u64 64),Z300,Z300⟩,Z1625,(R u63 (R u43 Z3005 43) 63),(R (R (R (R Z5229 u15 15) u79 79) u87 87) u106 106)⟩,⟨(R u110 (R u78 Z712 78) 110),(R (R Z1964 u40 40) u46 46),Z3447,(R (R Z5545 u87 87) u106 106)⟩,⟨Z1137,(R u113 Z2509 113),Z3795,(R Z6885 u16 16)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7390 u16 16),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u90 Z1442 90),Z2816,(R (R Z4688 u106 106) u126 126)⟩,⟨⟨Z406,(R (R Z7822 u40 40) u64 64),Z406,Z406⟩,(R Z1674 u94 94),Z3085,(R (R (R Z5260 u15 15) u79 79) u102 102)⟩,⟨(R u90 (R u84 Z920 84) 90),(R (R (R Z2101 u72 72) u102 102) u112 112),Z3551,(R Z5667 u112 112)⟩,⟨Z1160,(R u49 Z2529 49),Z3854,(R Z7054 u16 16)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7535 u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1468,Z2871,(R (R (R Z4932 u15 15) u79 79) u112 112)⟩,⟨(R u90 (R u78 Z497 78) 90),Z1784,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z5281 u15 15) u79 79)⟩,⟨(R u84 Z1021 84),(R u107 Z2229 107),Z3617,(R (R (R Z5830 u102 102) u112 112) u126 126)⟩,⟨(R u84 Z1245 84),(R u113 Z2602 113),Z3884,(R Z7172 u64 64)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z7675 u40 40),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1572,Z2892,(R (R (R Z5210 u15 15) u22 22) u79 79)⟩,⟨(R Z590 u16 16),Z1875,Z3339,(R (R (R Z5304 u15 15) u79 79) u112 112)⟩,⟨(R Z1065 u22 22),(R u107 Z2278 107),Z3733,(R (R Z6770 u16 16) u94 94)⟩,⟨(R u90 Z1348 90),(R u84 Z2672 84),(R (R Z4220 u15 15) u79 79),(R (R Z7331 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7366 u16 16) u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1408,Z2773,Z4580⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z7781 u64 64) u94 94),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,Z1636,(R u63 (R u43 Z3018 43) 63),(R (R (R (R Z5233 u15 15) u79 79) u87 87) u126 126)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z2018 u40 40) u47 47),Z3493,(R (R Z5570 u87 87) u126 126)⟩,⟨(R Z1146 u94 94),(R u113 Z2513 113),Z3816,(R Z6920 u16 16)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7395 u16 16),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z1447 84),(R (R Z2838 u87 87) u127 127),Z4712⟩,⟨⟨Z429,(R (R Z7836 u40 40) u64 64),Z429,Z429⟩,(R u113 (R u65 Z1720 65) 113),Z3103,(R (R Z5265 u15 15) u79 79)⟩,⟨(R u90 Z927 90),Z2175,Z3561,(R Z5699 u112 112)⟩,⟨Z1165,(R u113 Z2550 113),Z3861,(R (R Z7062 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7601 u94 94),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1473,Z2876,(R (R Z4960 u22 22) u106 106)⟩,⟨(R u107 Z542 107),(R u107 Z1818 107),Z3308,(R (R (R (R Z5287 u15 15) u79 79) u102 102) u112 112)⟩,⟨(R u84 Z1027 84),Z2242,Z3633,(R (R (R Z5855 u106 106) u112 112) u126 126)⟩,⟨(R Z1278 u26 26),(R u113 Z2617 113),(R (R Z4055 u15 15) u79 79),(R Z7295 u16 16)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7686 u64 64),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1577,(R u113 Z2928 113),(R (R (R (R Z5214 u15 15) u22 22) u79 79) u102 102)⟩,⟨Z609,Z1882,Z3378,(R (R (R Z5310 u15 15) u79 79) u126 126)⟩,⟨Z1078,(R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47),Z3759,(R Z6775 u16 16)⟩,⟨(R (R u90 Z1356 90) u94 94),(R u49 Z2682 49),(R (R (R Z4236 u15 15) u79 79) u112 112),(R Z7336 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7377 u16 16) u40 40),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1413,(R (R Z2785 u102 102) u126 126),(R Z4616 u126 126)⟩,⟨⟨(R u8 Z356 8),(R (R Z7790 u64 64) u94 94),(R u8 Z356 8),(R u8 Z356 8)⟩,Z1657,(R u107 Z3041 107),(R (R (R Z5250 u15 15) u79 79) u102 102)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2032,Z3500,(R (R (R Z5579 u87 87) u112 112) u126 126)⟩,⟨Z1152,(R u113 Z2519 113),Z3826,(R Z6945 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7455 u40 40) u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u90 Z1451 90),Z2844,(R (R (R Z4923 u15 15) u79 79) u87 87)⟩,⟨⟨Z463,(R (R Z7842 u40 40) u64 64),Z463,Z463⟩,Z1748,(R u45 Z3115 45),(R (R Z5270 u15 15) u79 79)⟩,⟨(R Z958 u20 20),(R u43 Z2212 43),Z3598,(R (R Z5741 u106 106) u126 126)⟩,⟨(R u8 Z1209 8),(R u113 Z2555 113),Z3873,(R Z7066 u16 16)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z7651 u64 64),(R u8 Z146 8),(R u8 Z146 8)⟩,Z1503,Z2882,(R Z5016 u112 112)⟩,⟨(R u107 Z558 107),Z1847,(R (R Z3315 u112 112) u127 127),(R (R (R Z5293 u15 15) u79 79) u112 112)⟩,⟨(R u84 Z1033 84),(R u43 Z2246 43),Z3654,(R (R Z6669 u40 40) u64 64)⟩,⟨(R u90 Z1284 90),(R Z2650 u20 20),(R (R (R Z4195 u15 15) u22 22) u79 79),(R (R Z7306 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7711 u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u63 Z1587 63),Z2957,(R (R (R Z5218 u15 15) u22 22) u79 79)⟩,⟨Z615,Z1887,Z3399,(R (R Z5499 u22 22) u112 112)⟩,⟨Z1122,(R u49 Z2490 49),Z3763,(R Z6792 u64 64)⟩,⟨Z1361,(R u113 Z2708 113),(R (R (R Z4248 u15 15) u79 79) u126 126),(R Z7340 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7385 u16 16) u40 40),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1432,(R u63 Z2796 63),(R (R Z4644 u102 102) u126 126)⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R (R Z7796 u64 64) u94 94),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,Z1670,(R Z3073 u64 64),(R (R Z5255 u15 15) u79 79)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R Z2048 u101 101) u111 111),Z3519,(R Z5657 u106 106)⟩,⟨Z1156,(R u49 Z2524 49),Z3832,(R (R Z7026 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7478 u40 40) u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u84 Z1457 84),(R (R Z2865 u40 40) u64 64),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨(R u78 Z486 78),(R Z7850 u64 64),(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R Z1779 u102 102) u106 106),(R (R Z3179 u46 46) u64 64),(R (R Z5274 u15 15) u79 79)⟩,⟨(R u84 Z971 84),(R u43 Z2223 43),Z3613,(R Z5779 u112 112)⟩,⟨(R (R Z1223 u20 20) u22 22),(R u49 Z2576 49),Z3879,(R Z7141 u94 94)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z7661 u40 40),(R u84 Z177 84),(R u84 Z177 84)⟩,(R (R (R Z1517 u77 77) u94 94) u125 125),Z2886,(R Z5044 u106 106)⟩,⟨Z579,(R Z1863 u40 40),Z3321,(R (R (R Z5299 u15 15) u79 79) u106 106)⟩,⟨(R u84 Z1037 84),(R u43 Z2251 43),Z3684,(R Z6747 u64 64)⟩,⟨(R u90 Z1336 90),Z2662,(R (R Z4209 u15 15) u79 79),(R Z7317 u16 16)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z7740 u64 64) u94 94),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,(R (R Z1621 u79 79) u127 127),(R u90 Z2976 90),(R (R (R Z5224 u15 15) u79 79) u87 87)⟩,⟨(R u45 Z638 45),Z1949,Z3433,(R Z5529 u87 87)⟩,⟨Z1128,(R u49 Z2505 49),Z3769,(R (R Z6873 u40 40) u64 64)⟩,⟨Z1384,Z2737,Z4471,(R (R Z7353 u16 16) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7363 u16 16) u94 94),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1398,(R Z2756 u22 22),(R Z4560 u102 102)⟩,⟨⟨(R u8 Z310 8),(R Z7772 u94 94),(R u8 Z310 8),(R u8 Z310 8)⟩,Z1626,(R u43 Z3009 43),(R (R (R (R Z5230 u15 15) u79 79) u87 87) u112 112)⟩,⟨(R (R u78 (R Z718 u77 77) 78) u94 94),(R (R Z1967 u40 40) u46 46),Z3488,(R (R Z5546 u87 87) u112 112)⟩,⟨(R Z1142 u94 94),(R u113 Z2510 113),Z3800,(R Z6900 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7391 u16 16) u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u90 Z1443 90),(R (R Z2835 u87 87) u127 127),(R Z4696 u112 112)⟩,⟨⟨(R u1 Z408 1),(R Z7832 u64 64),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1677 u94 94),Z3100,(R (R (R Z5262 u15 15) u79 79) u106 106)⟩,⟨(R u90 (R u84 Z923 84) 90),(R u45 (R u43 Z2103 43) 45),Z3553,(R Z5684 u102 102)⟩,⟨Z1161,(R u49 Z2531 49),Z3858,(R Z7056 u16 16)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7538 u64 64) u94 94),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1469,Z2872,(R (R Z4933 u15 15) u79 79)⟩,⟨(R u90 (R u78 Z502 78) 90),(R u43 Z1789 43),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z5282 u15 15) u79 79)⟩,⟨(R u84 Z1022 84),(R u107 Z2230 107),Z3618,(R (R Z5833 u102 102) u126 126)⟩,⟨Z1254,(R u113 Z2605 113),Z3885,(R (R Z7182 u16 16) u40 40)⟩⟩,⟨⟨⟨Z194,(R (R Z7677 u40 40) u64 64),Z194,Z194⟩,Z1573,(R u49 Z2902 49),(R (R (R Z5211 u15 15) u22 22) u79 79)⟩,⟨(R Z591 u16 16),Z1876,Z3357,(R (R (R (R Z5305 u15 15) u79 79) u112 112) u126 126)⟩,⟨(R Z1067 u22 22),(R u45 Z2309 45),Z3735,(R Z6772 u16 16)⟩,⟨(R u90 Z1349 90),(R u84 Z2673 84),(R (R (R Z4224 u15 15) u79 79) u102 102),(R Z7333 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1409,(R (R Z2781 u102 102) u126 126),(R Z4584 u126 126)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z7783 u40 40) u94 94),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,(R (R Z1648 u16 16) u64 64),(R u107 Z3028 107),(R (R Z5247 u15 15) u79 79)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z2020 u40 40) u47 47),Z3495,(R (R (R Z5572 u87 87) u106 106) u112 112)⟩,⟨(R Z1147 u94 94),(R u113 Z2515 113),Z3817,(R (R Z6926 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7396 u16 16) u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1448 84),(R (R Z2839 u87 87) u127 127),(R Z4716 u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z7837 u40 40),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1731,Z3104,(R (R (R Z5266 u15 15) u79 79) u126 126)⟩,⟨Z936,(R Z2176 u46 46),Z3572,(R (R Z5700 u112 112) u126 126)⟩,⟨Z1166,(R u113 Z2551 113),Z3863,(R Z7063 u16 16)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7604 u64 64) u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1474,Z2877,(R (R Z4961 u22 22) u112 112)⟩,⟨(R u107 Z547 107),(R u107 Z1828 107),(R (R (R Z3311 u112 112) u126 126) u127 127),(R (R (R Z5288 u15 15) u79 79) u102 102)⟩,⟨(R u84 Z1029 84),(R u43 Z2243 43),Z3635,(R (R Z5866 u112 112) u126 126)⟩,⟨(R Z1279 u26 26),Z2626,(R (R Z4056 u15 15) u79 79),(R (R Z7298 u16 16) u94 94)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7687 u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u63 Z1579 63),(R u113 Z2934 113),(R (R (R Z5215 u15 15) u22 22) u79 79)⟩,⟨Z612,Z1884,Z3380,(R (R (R Z5423 u22 22) u87 87) u102 102)⟩,⟨(R Z1090 u87 87),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3760,(R Z6776 u16 16)⟩,⟨(R (R u90 Z1358 90) u94 94),(R u49 Z2688 49),(R (R Z4241 u15 15) u79 79),(R (R Z7337 u16 16) u40 40)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7382 u16 16) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1419,(R (R Z2786 u102 102) u126 126),(R (R Z4632 u102 102) u112 112)⟩,⟨⟨(R u8 Z359 8),(R Z7791 u94 94),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1658,(R u107 Z3045 107),(R (R (R Z5252 u15 15) u79 79) u106 106)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z2043 u101 101) u111 111),Z3501,(R (R Z5584 u87 87) u126 126)⟩,⟨Z1153,(R u113 Z2521 113),Z3829,(R Z6981 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7457 u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u90 (R u84 Z1453 84) 90),Z2847,(R (R Z4925 u15 15) u79 79)⟩,⟨⟨Z474,(R Z7845 u64 64),Z474,Z474⟩,Z1754,(R u63 (R u45 Z3117 45) 63),(R (R (R Z5271 u15 15) u79 79) u106 106)⟩,⟨(R Z959 u20 20),(R u43 Z2213 43),Z3599,(R Z5761 u102 102)⟩,⟨Z1210,(R u113 Z2556 113),Z3874,(R (R Z7067 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z7652 u94 94),(R u8 Z159 8),(R u8 Z159 8)⟩,(R (R Z1514 u94 94) u125 125),Z2883,(R Z5019 u126 126)⟩,⟨Z565,Z1853,(R (R Z3316 u112 112) u126 126),(R (R Z5294 u15 15) u79 79)⟩,⟨(R u84 Z1034 84),(R u43 Z2247 43),Z3658,(R Z6715 u16 16)⟩,⟨(R u90 Z1286 90),(R Z2651 u20 20),(R (R (R Z4200 u15 15) u79 79) u87 87),(R Z7308 u16 16)⟩⟩,⟨⟨⟨Z247,(R Z7732 u64 64),Z247,Z247⟩,(R u63 Z1590 63),Z2958,(R (R (R Z5219 u15 15) u22 22) u79 79)⟩,⟨Z616,Z1888,Z3410,(R Z5521 u87 87)⟩,⟨Z1124,(R u49 Z2491 49),Z3764,(R Z6828 u64 64)⟩,⟨Z1362,(R u113 Z2714 113),(R Z4384 u87 87),(R Z7341 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7386 u16 16) u40 40),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1435 u20 20) u26 26),(R u63 Z2802 63),(R (R Z4676 u106 106) u112 112)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z7811 u64 64),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,Z1671,(R Z3075 u64 64),(R (R (R Z5256 u15 15) u79 79) u126 126)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z2081,Z3521,(R Z5661 u126 126)⟩,⟨Z1157,(R u49 Z2525 49),Z3833,(R Z7033 u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7482 u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u84 Z1459 84),(R (R Z2866 u40 40) u64 64),(R (R (R Z4929 u15 15) u79 79) u102 102)⟩,⟨⟨(R u90 Z488 90),(R Z7851 u64 64),(R u90 Z488 90),(R u90 Z488 90)⟩,(R Z1780 u102 102),(R (R Z3181 u46 46) u64 64),(R (R (R Z5275 u15 15) u79 79) u126 126)⟩,⟨(R Z988 u87 87),(R u43 Z2224 43),Z3614,(R Z5780 u112 112)⟩,⟨(R u84 Z1238 84),(R u49 Z2579 49),Z3880,(R (R Z7144 u64 64) u94 94)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z7672 u64 64),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1523,Z2888,(R Z5047 u112 112)⟩,⟨(R Z586 u16 16),Z1864,Z3322,(R (R (R Z5300 u15 15) u79 79) u106 106)⟩,⟨(R u84 Z1038 84),(R u43 Z2252 43),Z3708,(R Z6764 u16 16)⟩,⟨(R u90 Z1337 90),(R u84 Z2663 84),(R (R Z4211 u15 15) u79 79),(R Z7318 u16 16)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R (R Z7758 u40 40) u64 64),(R u78 Z281 78),(R u78 Z281 78)⟩,(R (R (R Z1622 u79 79) u87 87) u127 127),(R u90 Z2987 90),(R (R (R Z5225 u15 15) u79 79) u87 87)⟩,⟨(R (R Z639 u14 14) u15 15),Z1950,Z3434,(R (R Z5534 u87 87) u102 102)⟩,⟨Z1131,(R u113 Z2506 113),Z3773,(R Z6877 u64 64)⟩,⟨Z1385,Z2742,(R Z4521 u102 102),(R Z7354 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1399,(R Z2757 u22 22),(R Z4568 u106 106)⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z7775 u64 64) u94 94),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,Z1627,(R u63 (R u43 Z3011 43) 63),(R (R (R Z5231 u15 15) u79 79) u87 87)⟩,⟨(R u78 Z815 78),Z1996,Z3489,(R Z5548 u87 87)⟩,⟨(R Z1143 u94 94),(R u113 Z2511 113),Z3811,(R Z6917 u16 16)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7393 u16 16),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1444 84),(R Z2836 u87 87),(R Z4700 u112 112)⟩,⟨⟨(R u1 Z414 1),(R Z7833 u40 40),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u49 (R u1 Z1688 1) 49),Z3101,(R (R (R Z5263 u15 15) u79 79) u112 112)⟩,⟨(R u90 (R u84 Z924 84) 90),(R u45 (R u43 Z2114 43) 45),Z3555,Z5690⟩,⟨Z1163,(R u49 Z2532 49),Z3859,(R Z7058 u16 16)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7556 u40 40) u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1471,Z2874,(R (R Z4934 u15 15) u79 79)⟩,⟨(R u43 Z516 43),(R u43 Z1793 43),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R (R Z5283 u15 15) u79 79) u126 126)⟩,⟨(R u84 Z1023 84),(R u107 Z2240 107),Z3619,(R (R Z5845 u112 112) u126 126)⟩,⟨(R Z1275 u26 26),(R u113 Z2614 113),Z3886,(R Z7261 u94 94)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7681 u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1574,Z2916,(R (R (R Z5212 u15 15) u22 22) u79 79)⟩,⟨Z596,Z1879,Z3375,(R (R Z5307 u15 15) u79 79)⟩,⟨Z1076,(R (R (R u45 Z2312 45) u46 46) u47 47),Z3756,(R (R Z6773 u16 16) u40 40)⟩,⟨(R (R u90 Z1354 90) u94 94),(R u84 Z2674 84),(R (R Z4228 u15 15) u79 79),(R (R Z7334 u16 16) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7371 u16 16) u40 40),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1410,(R Z2783 u102 102),(R Z4604 u112 112)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R (R Z7786 u40 40) u64 64) u94 94),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R (R Z1649 u16 16) u64 64),(R u107 Z3033 107),(R (R Z5248 u15 15) u79 79)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z2021 u40 40) u47 47),Z3496,(R (R Z5577 u87 87) u112 112)⟩,⟨Z1149,(R u113 Z2516 113),Z3818,(R Z6929 u16 16)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7397 u16 16) u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1449,Z2840,(R Z4724 u126 126)⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (R Z7839 u40 40) u64 64),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,Z1742,(R u63 (R u45 Z3108 45) 63),(R (R Z5268 u15 15) u79 79)⟩,⟨Z954,(R Z2177 u46 46),Z3575,(R Z5725 u102 102)⟩,⟨Z1167,(R u113 Z2553 113),Z3866,(R Z7064 u16 16)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7611 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1475,Z2878,(R Z4969 u87 87)⟩,⟨(R u107 Z548 107),Z1837,(R (R (R Z3313 u112 112) u126 126) u127 127),(R (R (R Z5289 u15 15) u79 79) u102 102)⟩,⟨(R u84 Z1031 84),(R u43 Z2244 43),Z3639,(R (R Z6289 u16 16) u64 64)⟩,⟨(R u90 Z1281 90),Z2628,Z4112,(R (R Z7301 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7701 u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u63 Z1581 63),Z2946,(R (R (R (R Z5216 u15 15) u22 22) u79 79) u106 106)⟩,⟨Z613,Z1885,Z3392,(R (R (R Z5483 u22 22) u102 102) u112 112)⟩,⟨(R Z1091 u87 87),(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),Z3761,(R Z6777 u16 16)⟩,⟨(R (R u90 Z1359 90) u94 94),(R u49 Z2692 49),(R (R Z4243 u15 15) u79 79),(R Z7338 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7383 u16 16) u40 40),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1420,Z2787,(R Z4636 u102 102)⟩,⟨⟨(R u8 Z365 8),(R (R Z7793 u64 64) u94 94),(R u8 Z365 8),(R u8 Z365 8)⟩,Z1659,Z3052,(R (R (R Z5253 u15 15) u79 79) u112 112)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z2044 u101 101) u111 111),Z3506,(R Z5655 u102 102)⟩,⟨Z1154,Z2522,Z3830,(R Z7005 u94 94)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7460 u64 64) u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 (R u84 Z1454 84) 90),Z2853,(R (R Z4926 u15 15) u79 79)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z7847 u64 64),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1755,(R u63 (R u45 Z3121 45) 63),(R (R (R Z5272 u15 15) u79 79) u112 112)⟩,⟨(R Z960 u20 20),(R u43 Z2214 43),Z3601,Z5771⟩,⟨(R u8 Z1211 8),(R u113 Z2557 113),Z3875,(R Z7081 u64 64)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z7656 u94 94),(R Z165 u20 20),(R Z165 u20 20)⟩,(R (R (R Z1515 u77 77) u94 94) u125 125),Z2884,(R (R Z5031 u102 102) u112 112)⟩,⟨Z567,(R Z1859 u40 40),Z3317,(R (R (R Z5296 u15 15) u79 79) u126 126)⟩,⟨(R u84 Z1035 84),(R u43 Z2248 43),Z3672,(R Z6730 u64 64)⟩,⟨Z1293,(R Z2652 u20 20),(R (R Z4205 u15 15) u79 79),(R (R Z7311 u16 16) u94 94)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z7733 u94 94),(R u8 Z251 8),(R u8 Z251 8)⟩,Z1599,Z2960,(R (R (R (R Z5220 u15 15) u22 22) u79 79) u126 126)⟩,⟨Z617,Z1889,Z3412,(R Z5522 u87 87)⟩,⟨Z1125,(R u49 Z2495 49),Z3765,(R Z6852 u94 94)⟩,⟨Z1365,(R u113 Z2720 113),(R Z4408 u87 87),(R (R Z7342 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u90 Z1440 90),(R u63 Z2807 63),(R Z4680 u106 106)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z7814 u64 64),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,(R Z1672 u94 94),(R Z3077 u64 64),(R (R Z5258 u15 15) u79 79)⟩,⟨(R (R Z906 u20 20) u22 22),(R (R (R Z2097 u72 72) u102 102) u112 112),Z3545,(R Z5664 u102 102)⟩,⟨Z1158,(R u49 Z2526 49),Z3835,(R Z7036 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7485 u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1466,Z2868,(R (R Z4930 u15 15) u79 79)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z7852 u64 64),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,(R Z1781 u106 106),(R (R Z3182 u46 46) u64 64),(R (R (R Z5279 u15 15) u79 79) u106 106)⟩,⟨(R u84 Z1016 84),(R (R u43 Z2225 43) u47 47),Z3615,(R (R Z5781 u112 112) u126 126)⟩,⟨(R u84 Z1240 84),(R u49 Z2587 49),Z3881,(R (R Z7162 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z7673 u40 40),(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R (R Z1540 u14 14) u22 22) u26 26),Z2889,(R Z5048 u112 112)⟩,⟨(R Z587 u16 16),Z1869,Z3325,(R (R (R (R Z5301 u15 15) u79 79) u106 106) u126 126)⟩,⟨(R u84 Z1039 84),(R u107 Z2276 107),Z3716,(R Z6765 u16 16)⟩,⟨(R u90 Z1342 90),(R u84 Z2667 84),(R (R Z4213 u15 15) u79 79),(R (R Z7319 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z7762 u64 64),(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R Z2993 u106 106) u126 126),(R (R (R Z5226 u15 15) u79 79) u87 87)⟩,⟨(R u78 Z708 78),Z1953,Z3437,(R (R Z5536 u87 87) u106 106)⟩,⟨Z1133,(R u113 Z2507 113),Z3793,(R Z6880 u64 64)⟩,⟨Z1392,Z2746,(R Z4522 u102 102),(R (R Z7356 u16 16) u40 40)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15005 ok15005)
