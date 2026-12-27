import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s40634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 134153170223166) (lf 57349)) (node (lf 1351843) (lf 927848737702264884) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 1008916274136809500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 778288) (lf 7449944167) (lf 7449944167))) (node (node (lf 40134926016521) (lf 3539287) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 1144052856904466556) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 7379472340983537303592) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 129751499767816) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789811215) (lf 79169333723152) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 7822338300747308433424) (lf 1482805) (lf 1482805)) (node (lf 2023647) (lf 9372080991117006307372) (lf 2023647) (lf 2023647)) (node (lf 9298262528114529304756) (lf 9932505108) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 116560313360516) (lf 107215269134364) (lf 116560313360516) (lf 116560313360516)) (node (lf 16845889707) (lf 1008916274136809496) (lf 16845889707) (lf 16845889707)) (node (lf 778319) (lf 9372081008709192351820) (lf 778319) (lf 778319)) (node (lf 141304224555201) (lf 11006246948) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1597587) (lf 3326259) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 900825489529700416) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 1144037459110920220) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 15973638254) (lf 1908841) (lf 1908841))) (node (node (lf 900812294115631238) (lf 3342691) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 59926672416811) (lf 774698303697944592) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101190289) (lf 9298023796645367906344) (lf 15101190289) (lf 15101190289)) (node (lf 1958095) (lf 1071944681640542220) (lf 1958095) (lf 1958095))) (node (node (lf 7600770206283894702214) (lf 1134986279256612880) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322573461) (lf 113254932381720) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 8265060178308352278580) (lf 15101272277) (lf 15101272277)) (node (lf 17114833147) (lf 1098968479770247204) (lf 17114833147) (lf 17114833147))) (node (node (lf 10330573011789929414664) (lf 774708756708950046) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575583) (lf 756691601501437980) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441441) (lf 950360685572194312) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211529) (lf 828753594659766310) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 918844288233209928) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 9297933719155262193694) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 720654014831771656) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 6346436645261274316816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 679955) (lf 7379508371979579588652) (lf 679955) (lf 679955)) (node (lf 7852679219) (lf 101164465455116) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 105557411520536) (lf 9731940489) (lf 9731940489)) (node (lf 4228177943) (lf 864783491727163416) (lf 4228177943) (lf 4228177943)) (node (lf 1810643) (lf 8265042170506912530496) (lf 1810643) (lf 1810643)) (node (lf 141304224768245) (lf 855785095008075832) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1279038238836817932) (lf 1144021518340046878) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389089) (lf 927833887449874460) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925351) (lf 1098994317085540366) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 129753781469226) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3539277) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 1008919579315667022) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906480331) (lf 9371810767442782191646) (lf 15906480331) (lf 15906480331)) (node (lf 68726792233005) (lf 747672308155727880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 3506557) (lf 95117487743115) (lf 95117487743115)) (node (lf 130854635749518) (lf 7084360451406527102992) (lf 130854635749518) (lf 130854635749518)) (node (lf 9002984002601856041108) (lf 8265042159511796252716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566517) (lf 10738581518) (lf 8389566517) (lf 8389566517))) (node (node (lf 15944596496389) (lf 139651063988248) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953542169) (lf 864790088797028376) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 9371954901322555981888) (lf 8389402717) (lf 8389402717)) (node (lf 1720444884026638398) (lf 1098986071956291652) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 8191210140627843104910) (lf 864785690951942188) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 918833285130780700) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 134154579869812) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 140753058463792) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 130855037943876) (lf 1106053)) (node (lf 1351717) (lf 954870335466537012) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 954875276826345500) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 14161428530) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736873683535806474) (lf 774698303697911824) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12322920488879339913230) (lf 8264916056523206393896) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298226494919463764140) (lf 1153049057083326472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593089371192508422) (lf 878296495001272336) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64324987412517) (lf 9298113855443775946768) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002143725928598) (lf 7822284277342989189172) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139654554599654) (lf 9002839851673342902292) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 2080563219) (lf 116553869975580) (lf 2080563219) (lf 2080563219)) (node (lf 137451705614506) (lf 1008918473160097816) (lf 137451705614506) (lf 137451705614506)) (node (lf 1827023) (lf 9298167932724164952142) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 101166076067876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 954868679756480547) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101460469257547055112) (lf 7084306415907579953182) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047028777) (lf 2097247) (lf 7047028777) (lf 7047028777))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 26941055082509) (lf 918813493921284112) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758963857) (lf 7822320299542938452008) (lf 13758963857) (lf 13758963857)) (node (lf 16040960233) (lf 1153011673955860492) (lf 16040960233) (lf 16040960233))) (node (node (lf 26939175854089) (lf 86863767650328) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 139646432673816) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 8265069185507607035956) (lf 778333) (lf 778333)) (node (lf 17114816755) (lf 1062940782262845478) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330573028832560971784) (lf 864780749256523806) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117023) (lf 900806791724777500) (lf 140200686117023) (lf 140200686117023)) (node (lf 876645) (lf 140746615840776) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 7010591501604692099110) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174537) (lf 1135017070347386952) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 7527082316872943042590) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 666607514862911496) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932939) (lf 3424633) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040419495) (lf 7527028265980833103888) (lf 16040419495) (lf 16040419495)) (node (lf 1728659) (lf 8264952087519248678956) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 127552744914956) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 109964249595928) (lf 3422724115) (lf 3422724115)) (node (lf 1396149973103722518) (lf 1008898681950502936) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 2056415) (lf 7822338327135587500096) (lf 2056415) (lf 2056415)) (node (lf 141304224653533) (lf 1098979474886524984) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164980977407000588) (lf 900827139132686376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624272032) (lf 1144006672784883740) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990891) (lf 116008409235476) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 11945787440) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 1008922877850550356) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871693) (lf 8265060166213724373022) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484331) (lf 93467615510536) (lf 16980484331) (lf 16980484331))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416572945) (lf 7822230214356251344912) (lf 35737416572945) (lf 35737416572945)) (node (lf 729111) (lf 7822338316140471222316) (lf 729111) (lf 729111)) (node (lf 68727329169461) (lf 93468018163726) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 107213658325020) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543145) (lf 954862082686615576) (lf 4362543145) (lf 4362543145)) (node (lf 6241820701) (lf 8265096218100487585864) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 140753058922600) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123705863954577) (lf 954857689941966892) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681079912863791333380) (lf 1135006070465789980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 14966620196) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 17181327410) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 17181769832) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 1008913530995081268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 954876376337989660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 1062965522885083192) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234443) (lf 918813493921251344) (lf 11611234443) (lf 11611234443)) (node (lf 13893214409) (lf 7822230227550390878248) (lf 13893214409) (lf 13893214409)) (node (lf 1648386740300103782) (lf 81373255860236) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 87420906365063) (lf 864780748316999696) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 9372080975723843518480) (lf 64325255864341) (lf 64325255864341)) (node (lf 729173) (lf 7527172400960118521908) (lf 729173) (lf 729173)) (node (lf 206715971371064) (lf 17181081620) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 188423) (lf 123156241842204) (lf 188423) (lf 188423)) (node (lf 1126004372394033306) (lf 1135020364117164056) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1585320401457348696) (lf 9371954912317672259668) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260675) (lf 107763145932836) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 1008911880586788928) (lf 11342766215) (lf 11342766215)) (node (lf 15638012101) (lf 9297915704756752678942) (lf 15638012101) (lf 15638012101)) (node (lf 128108608430249) (lf 1098994320709419076) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403029131) (lf 3244397) (lf 10403029131) (lf 10403029131)) (node (lf 11068532857727317475340) (lf 1143993478645252112) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1843401) (lf 8265060171711282511912) (lf 1843401) (lf 1843401)) (node (lf 1958121) (lf 1153012773467504652) (lf 1958121) (lf 1958121))) (node (node (lf 1225005488064790536) (lf 94560953065496) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1098977826827436180) (lf 864777994168942616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761883) (lf 9298113875234985246772) (lf 761883) (lf 761883)) (node (lf 2056427) (lf 11409817642) (lf 2056427) (lf 2056427))) (node (node (lf 1946378251) (lf 927848736225869854) (lf 1946378251) (lf 1946378251)) (node (lf 17114325151) (lf 1008893184392282140) (lf 17114325151) (lf 17114325151)) (node (lf 942187) (lf 950360685840629772) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 129753513033766) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 954875284275494988) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 9297969747952281223198) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 1044923083607834632) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 3539321) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819161231) (lf 9371702673355143708688) (lf 12819161231) (lf 12819161231)) (node (lf 102762974726248130400632900) (lf 7527136367765052981292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 17181016076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 116559171977240) (lf 10403094675) (lf 10403094675)) (node (lf 3825639449) (lf 864785690750451736) (lf 3825639449) (lf 3825639449)) (node (lf 1728667) (lf 7822347334334842257472) (lf 1728667) (lf 1728667)) (node (lf 1153060609606975708) (lf 15570567272) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10551960982613777399830) (lf 954870334661230632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441873568) (lf 918828887084204060) (lf 140750441873568) (lf 140750441873568)) (node (lf 1597603) (lf 1062965520469164052) (lf 1597603) (lf 1597603)) (node (lf 3490073) (lf 12751192112) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271623) (lf 3473749) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160357) (lf 1144030862041055299) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906611405) (lf 8265096195010743402526) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639725) (lf 140746615554056) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369129474381414416) (lf 7379562399781945344016) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1777875) (lf 8265069181109560524844) (lf 1777875) (lf 1777875)) (node (lf 139104664461525) (lf 17181032462) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980840614172431630340) (lf 107213926793244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532881064) (lf 900825483422728216) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101305045) (lf 9372081006510169096264) (lf 15101305045) (lf 15101305045)) (node (lf 17249067261) (lf 140753864228980) (lf 17249067261) (lf 17249067261))) (node (node (lf 123156108132496) (lf 1135001672419213347) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377215173) (lf 927847081589604380) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 950360687585460262) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 129754720993336) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3162419) (lf 17181818990) (lf 1204363)) (node (lf 125905692598437) (lf 1144013272338382900) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 1008922871206674460) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 14161576004) (lf 16040911015) (lf 16040911015))) (node (node (lf 756683911430455428) (lf 3195235) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15771984011) (lf 1134986279256260624) (lf 15771984011) (lf 15771984011)) (node (lf 15101190345) (lf 7527136365566029725736) (lf 15101190345) (lf 15101190345)) (node (lf 17114718439) (lf 828750301762093068) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480971) (lf 918813493921603600) (lf 10671480971) (lf 10671480971)) (node (lf 101716973740181) (lf 98959536390168) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288921) (lf 9298059832039456702516) (lf 6510288921) (lf 6510288921)) (node (lf 8523849851) (lf 11007164452) (lf 8523849851) (lf 8523849851))) (node (node (lf 31337759301641) (lf 139648916504604) (lf 31337759301641) (lf 31337759301641)) (node (lf 69823350956063) (lf 1144030862041055256) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818520) (lf 950340894362599432) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326211) (lf 17181212708) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 1135014321366990912) (lf 1384489) (lf 1384489)) (node (lf 15638012041) (lf 7527046288075924013086) (lf 15638012041) (lf 15638012041)) (node (lf 15638012073) (lf 630578717843881992) (lf 15638012073) (lf 15638012073))) (node (node (lf 13624270987) (lf 3211631) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 7822131135164449013776) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008919579920498832) (lf 9298167911833444024360) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2105581) (lf 9395634188) (lf 2105581) (lf 2105581))) (node (node (lf 88520417992841) (lf 98959536447512) (lf 88520417992841) (lf 88520417992841)) (node (lf 4228325415) (lf 1134993975837704216) (lf 4228325415) (lf 4228325415)) (node (lf 1007691) (lf 9372080995515052818484) (lf 1007691) (lf 1007691)) (node (lf 1711436586065756252) (lf 129753110380592) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10671579275) (lf 1134993975837745182) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028280) (lf 810740295393411100) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 950349690858405902) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 11408900138) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 1144026466477916236) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285601153036) (lf 7600923336363444011038) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941613) (lf 6789140484234552836104) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104465014505614) (lf 7822194185559232315408) (lf 104465014505614) (lf 104465014505614)) (node (lf 134704738771093) (lf 9298023798844391161900) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679221) (lf 9003074034455920082956) (lf 7852679221) (lf 7852679221))) (node (node (lf 7748434236364146507923) (lf 138549404860440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532537) (lf 954857684640038936) (lf 532537) (lf 532537)) (node (lf 9224371956932425629850) (lf 8265096213702441074752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 2097312) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282391) (lf 1135014319756378152) (lf 105014166282391) (lf 105014166282391)) (node (lf 614467) (lf 1135001672419213340) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1310803) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 15972810800) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133315338245) (lf 3408215) (lf 40133315338245) (lf 40133315338245)) (node (lf 1044936279962468516) (lf 1135030264486920288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886822541) (lf 9371954882630858309662) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 1153022668803866632) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 79167186206736) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11289920812058490978322) (lf 9298023783451228373008) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777815) (lf 9298113870836938735660) (lf 1777815) (lf 1777815)) (node (lf 1135041812513980628) (lf 1098966279941685268) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 98966046916740) (lf 107214463729692) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532881064) (lf 1008911876090232856) (lf 105565532881064) (lf 105565532881064)) (node (lf 16980353237) (lf 9298113888429124780108) (lf 16980353237) (lf 16980353237)) (node (lf 17249067201) (lf 8560036937906308562980) (lf 17249067201) (lf 17249067201))) (node (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 125907840311429) (lf 1144019866924613660) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 101160640249904) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 1153025970560024632) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 17181425726) (lf 90117)) (node (lf 1368227) (lf 954862082686615587) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1135017065582231580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1826864) (lf 7047274567) (lf 7047274567))) (node (node (lf 40134926082057) (lf 3359067) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342096881098178570) (lf 79166716444688) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 12322920488879339946054) (lf 7527046293573482151976) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127590573) (lf 130851011411976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789794827) (lf 107212047613968) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579237) (lf 8265060158517142978576) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023623) (lf 7379562419573154644020) (lf 2023623) (lf 2023623)) (node (lf 1135041811574325428) (lf 140747420860436) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237015) (lf 109964249595932) (lf 1237015) (lf 1237015)) (node (lf 12013887643) (lf 1135017065582231576) (lf 12013887643) (lf 12013887643)) (node (lf 1040479) (lf 8265096221399022469198) (lf 1040479) (lf 1040479)) (node (lf 17248821441) (lf 1044925280483147812) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 900827140743299136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166948361) (lf 1144052852273938460) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274569) (lf 16376291444) (lf 7047274569) (lf 7047274569))) (node (node (lf 900812294115631236) (lf 3178857) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 24741897609229) (lf 810727101253779472) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695889) (lf 9371810772940340330536) (lf 1695889) (lf 1695889)) (node (lf 17114718443) (lf 140748226920460) (lf 17114718443) (lf 17114718443))) (node (node (lf 1187857) (lf 1135014318145765392) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 116553869918232) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368585) (lf 9298077846437966217268) (lf 14564368585) (lf 14564368585)) (node (lf 16980599027) (lf 140748495519780) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573028832560988180) (lf 774706001822973982) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114341567) (lf 774706000279355420) (lf 17114341567) (lf 17114341567)) (node (lf 17248821409) (lf 14161084424) (lf 17248821409) (lf 17248821409)) (node (lf 3227913) (lf 11140464678) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061863) (lf 927851487487967304) (lf 31339370061863) (lf 31339370061863)) (node (lf 7181279307) (lf 9371720695450234617886) (lf 7181279307) (lf 7181279307)) (node (lf 8255299691) (lf 78074452492296) (lf 8255299691) (lf 8255299691))) (node (node (lf 15944059559947) (lf 3252619) (lf 15944059559947) (lf 15944059559947)) (node (lf 129753983254668) (lf 6641584550441164013584) (lf 129753983254668) (lf 129753983254668)) (node (lf 1745107) (lf 7527082324569524437036) (lf 1745107) (lf 1745107)) (node (lf 8255332403) (lf 1153022669072302092) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 105564055535640) (lf 10805715085) (lf 10805715085)) (node (lf 1396149973103820838) (lf 900812289282998296) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 1810635) (lf 9298059838636526469184) (lf 1810635) (lf 1810635)) (node (lf 139105067245805) (lf 1044936279357980728) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164980977407000588) (lf 774711505823563816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197744825) (lf 954855485616750620) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 116009215361044) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 130853293113386) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 1135020368882270286) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980237) (lf 7822320294045380313118) (lf 13758980237) (lf 13758980237)) (node (lf 13429788191944845590604) (lf 6789149491433807593480) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 112709673787531) (lf 3539325) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416605737) (lf 7379508356586416799760) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 9298059827641410191404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564565) (lf 882793497424855054) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004497941) (lf 89620801110044) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 900818886352863256) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 9372081002112122585152) (lf 6510321693) (lf 6510321693)) (node (lf 141304358985975) (lf 140750643003460) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 8191210140627843072142) (lf 900814494413422636) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 927840484519739420) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 17181179987) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 101167015591986) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 17181474884) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 1008905279020367907) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912811079) (lf 1008918473160097820) (lf 6912811079) (lf 6912811079)) (node (lf 6912794663) (lf 12348710968) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454791) (lf 3408225) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417387) (lf 810727101253746704) (lf 1417387) (lf 1417387)) (node (lf 16040714383) (lf 9297933724652820332584) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 720654015100207116) (lf 1957999) (lf 1957999))) (node (node (lf 9961593097067841052678) (lf 810727101253836816) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 64324987412501) (lf 9371900831738748370960) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 8265006135112823734324) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 1153022669609173012) (lf 7852597305) (lf 7852597305))) (node (node (lf 188435) (lf 116559171977244) (lf 188435) (lf 188435)) (node (lf 137451705614490) (lf 1135019264605519896) (lf 137451705614490) (lf 137451705614490)) (node (lf 2089183) (lf 9371954909019137376334) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 7010591500505180471332) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 954868685058244672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527523827993837576) (lf 7527028273677414498334) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13282128667113555558440) (lf 2097375) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885804043) (lf 3342697) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416805) (lf 954842291477118992) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843405) (lf 8265042157312772997160) (lf 1843405) (lf 1843405)) (node (lf 17248936173) (lf 6567788564747913576460) (lf 17248936173) (lf 17248936173))) (node (node (lf 26939175837705) (lf 86865915133976) (lf 26939175837705) (lf 26939175837705)) (node (lf 828761849185206420) (lf 756691601501437976) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 761939) (lf 9298086853637220974644) (lf 761939) (lf 761939)) (node (lf 17114816747) (lf 1071947981517602854) (lf 17114816747) (lf 17114816747))) (node (node (lf 1269787) (lf 878307491057238046) (lf 1269787) (lf 1269787)) (node (lf 1564831) (lf 918821190502694940) (lf 1564831) (lf 1564831)) (node (lf 942181) (lf 950340894631034892) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 8560118003799113007142) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 1144024269602144328) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197963) (lf 7600869293167915466782) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 87970057420808) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559941) (lf 3449251) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819193999) (lf 7822176171160722800656) (lf 12819193999) (lf 12819193999)) (node (lf 1744981) (lf 9297969755648862617644) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 129751768203276) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422740499) (lf 112155286593560) (lf 3422740499) (lf 3422740499)) (node (lf 1396149972701069334) (lf 1134999473395925016) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1826971) (lf 8265060184905422045248) (lf 1826971) (lf 1826971)) (node (lf 139104664527069) (lf 140749837697080) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1279072873654419468) (lf 927848736896958504) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 140750441922744) (lf 810742494416699420) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 950360686377500692) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 12348489776) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 1135023667417153620) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832738501) (lf 9298077834343338311710) (lf 14832738501) (lf 14832738501)) (node (lf 15906726093) (lf 828737101985349640) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132547092496) (lf 8264952072126085890064) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 679959) (lf 8265060173910305767468) (lf 679959) (lf 679959)) (node (lf 139104664576213) (lf 9529851918) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29139004465157) (lf 94560953065500) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543129) (lf 1008905279020367896) (lf 4362543129) (lf 4362543129)) (node (lf 8389369933) (lf 9371900862525073948744) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 1099008062188847212) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 123708011454623) (lf 954870334929666092) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115941660810297348) (lf 1144013269854748700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 950363985986175012) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 104465953177656) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 130857722298476) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 1135006073083625524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 1008919572671741980) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1071972722139840568) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772000427) (lf 927820693310210064) (lf 15772000427) (lf 15772000427)) (node (lf 15101190349) (lf 8264952085320225423400) (lf 15101190349) (lf 15101190349)) (node (lf 1648378493627318350) (lf 1153002877862707212) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 9731956871) (lf 864770297789153296) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 86863432089624) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 7600959377255090946100) (lf 5973385241) (lf 5973385241)) (node (lf 1693417238545760312) (lf 9002893894868871446548) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10671546515) (lf 123158389325852) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 1144027563506122776) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 9372081013107238862932) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3285391) (lf 127554355527716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 1008913531800387648) (lf 15503532199) (lf 15503532199)) (node (lf 13490495625) (lf 6641602572536254922782) (lf 13490495625) (lf 13490495625)) (node (lf 15638241481) (lf 140753059340392) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 3309933) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 6346391609265000529936) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101141137) (lf 8265096200508301541416) (lf 15101141137) (lf 15101141137)) (node (lf 2105583) (lf 6789167508031340363788) (lf 2105583) (lf 2105583))) (node (node (lf 79724190736521) (lf 94568939094040) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098979476296204436) (lf 918821190502694936) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 680011) (lf 9371900851529957670964) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 101165807632432) (lf 2072701) (lf 2072701))) (node (node (lf 2080595987) (lf 954852741804097566) (lf 2080595987) (lf 2080595987)) (node (lf 1581121) (lf 1134993975837704220) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 14161117196) (lf 942147) (lf 942147)) (node (lf 3162383) (lf 130853024677926) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 1008918479804039244) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 9371756724247253647390) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 140748226887688) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583335) (lf 6641602564839673528336) (lf 16040583335) (lf 16040583335)) (node (lf 102762089264516544363790356) (lf 7600923344060025405484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 1153025967607234572) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 116561319460888) (lf 12013707411) (lf 12013707411)) (node (lf 466997) (lf 900814488306286616) (lf 466997) (lf 466997)) (node (lf 2056395) (lf 8265069192104676802624) (lf 2056395) (lf 2056395)) (node (lf 1153060609606910172) (lf 15839002732) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10551960982613777399822) (lf 1008898686447255592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1597507) (lf 927836086473162780) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 10738098224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522841) (lf 13153894448) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133315338247) (lf 3490133) (lf 40133315338247) (lf 40133315338247)) (node (lf 128104447385737) (lf 1144030866671910996) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832738445) (lf 9298113863140357341214) (lf 14832738445) (lf 14832738445)) (node (lf 130307900154029) (lf 101164197019656) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046280383705464964) (lf 89619861889040) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369129474381381648) (lf 7527136352371890192400) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1827033) (lf 9298086849239174463532) (lf 1827033) (lf 1827033)) (node (lf 139104664461493) (lf 738678309751390228) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83418980840616371454885892) (lf 98959536447516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12886417588) (lf 918839882200645656) (lf 12886417588) (lf 12886417588)) (node (lf 15101305037) (lf 7822347340931912024140) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002337) (lf 747687701318516772) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 123158188531870) (lf 1135001672419401772) (lf 123158188531870) (lf 123158188531870)) (node (lf 117111478853765) (lf 954868679756480540) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 14161330214) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 130854232637496) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335435) (lf 3195187) (lf 17181868148) (lf 1335435)) (node (lf 99517145063557) (lf 1144013269854871604) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 1135023662652096540) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 15570985064) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 3228003) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 1143993478645219344) (lf 1417261) (lf 1417261)) (node (lf 1695945) (lf 7600923341861002149928) (lf 1695945) (lf 1695945)) (node (lf 1958119) (lf 10738565132) (lf 1958119) (lf 1958119))) (node (node (lf 113810124955787) (lf 918841536031588368) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702591025331) (lf 105557411463192) (lf 134702591025331) (lf 134702591025331)) (node (lf 729161) (lf 9371846808334429126708) (lf 729161) (lf 729161)) (node (lf 8389615723) (lf 882795697656070180) (lf 8389615723) (lf 8389615723))) (node (node (lf 31337759285257) (lf 139651063988252) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 1135030259721961496) (lf 8523341855) (lf 8523341855)) (node (lf 15101304993) (lf 116009215262728) (lf 15101304993) (lf 15101304993)) (node (lf 3350935) (lf 1153049058962374692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 1144019866924613667) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 7600833264370896437278) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 6789032397843495747592) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 95119165653132) (lf 8264852992934283558928) (lf 95119165653132) (lf 95119165653132)) (node (lf 696403) (lf 9371954888128416448552) (lf 696403) (lf 696403)) (node (lf 2105577) (lf 140746883989516) (lf 2105577) (lf 2105577))) (node (node (lf 9731956873) (lf 98966985670680) (lf 9731956873) (lf 9731956873)) (node (lf 4228325399) (lf 1144001175226662936) (lf 4228325399) (lf 4228325399)) (node (lf 614427) (lf 7527172407557188288576) (lf 614427) (lf 614427)) (node (lf 1711436586065690716) (lf 17181179952) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1302683) (lf 1134996726899245086) (lf 1302683) (lf 1302683)) (node (lf 175926223028272) (lf 864783491727163420) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 950360685974847502) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 101166478721066) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617434119) (lf 3440973) (lf 2617434119) (lf 2617434119)) (node (lf 31339370061833) (lf 1144026463994478659) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939107644646129676) (lf 7822284265248361283614) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478797) (lf 90169080578056) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81000834017453136398098442) (lf 3416479) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130854635782310) (lf 8264916043329066860560) (lf 130854635782310) (lf 130854635782310)) (node (lf 9003002018649834406084) (lf 9371810775139363586092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329415253) (lf 1153052355886694412) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220629) (lf 138546787147800) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 1008900880973791256) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 9298113881832055013440) (lf 1810525) (lf 1810525)) (node (lf 69827243663423) (lf 140750240350270) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 105014032031895) (lf 810742501865848876) (lf 105014032031895) (lf 105014032031895)) (node (lf 1614019) (lf 1144008871808172060) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1728672) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 16375513136) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133852209157) (lf 3424599) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044928033423917192) (lf 1144037461594194016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629901) (lf 9372080983420424912926) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484301) (lf 104462731952136) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 79169333690384) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 9371810759746200797200) (lf 12148170899) (lf 12148170899)) (node (lf 1728711) (lf 9371900847131911159852) (lf 1728711) (lf 1728711)) (node (lf 1135041812513980596) (lf 140748226986004) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 116558232961156) (lf 105557411520540) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819259563) (lf 1135012667535654936) (lf 12819259563) (lf 12819259563)) (node (lf 16980353229) (lf 9371900864724097204300) (lf 16980353229) (lf 16980353229)) (node (lf 141304358772929) (lf 6789167521225479897124) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 319523) (lf 900818886352986164) (lf 319523) (lf 319523)) (node (lf 125908377182341) (lf 918844280247222300) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 116010825220144) (lf 16443547813) (lf 16443547813)) (node (lf 3227943) (lf 1153029269094957112) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 127556503011396) (lf 90119)) (node (lf 1400995) (lf 954862087988478004) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1144024264971190300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 134154579509296) (lf 7047274535) (lf 7047274535))) (node (node (lf 79790579942186610048679940) (lf 3391835) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1342130966025822242) (lf 711647907975200784) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 12322848423038629232654) (lf 7600833269868454576168) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 130307497500845) (lf 17180983304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789794823) (lf 711647910458277904) (lf 43432789794823) (lf 43432789794823)) (node (lf 64325255864371) (lf 9371864802941729341456) (lf 64325255864371) (lf 64325255864371)) (node (lf 1630359) (lf 7527136372163099492404) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 97866467393556) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080579607) (lf 112163272884252) (lf 2080579607) (lf 2080579607)) (node (lf 16845791403) (lf 1144024264971190296) (lf 16845791403) (lf 16845791403)) (node (lf 778271) (lf 9298113889528636407886) (lf 778271) (lf 778271)) (node (lf 1157564759124213952) (lf 140748494602276) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 918841539252813888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 6346436652957855711262) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274537) (lf 2097235) (lf 7047274537) (lf 7047274537))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 864770297587531792) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101173961) (lf 7527172394363048755240) (lf 15101173961) (lf 15101173961)) (node (lf 17114718439) (lf 6789140486433576091660) (lf 17114718439) (lf 17114718439))) (node (node (lf 9346855575561) (lf 1143993478645571600) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 123151744991256) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272265) (lf 9371864822732938641460) (lf 15101272265) (lf 15101272265)) (node (lf 16980599019) (lf 11141382182) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252196339615170568) (lf 878296495940796446) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953575583) (lf 810734797835190300) (lf 12953575583) (lf 12953575583)) (node (lf 9445746397716005191840) (lf 855758701561626632) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293449) (lf 1044926379994775590) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 954873085252239432) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167996939) (lf 7084360459103108497438) (lf 5167996939) (lf 5167996939)) (node (lf 7449960523) (lf 1152999579059339272) (lf 7449960523) (lf 7449960523))) (node (node (lf 42332338626571) (lf 3375481) (lf 42332338626571) (lf 42332338626571)) (node (lf 12819194023) (lf 7084306408210998558736) (lf 12819194023) (lf 12819194023)) (node (lf 1728707) (lf 7600869300864496861228) (lf 1728707) (lf 1728707)) (node (lf 13651140117478999998514) (lf 104463000387596) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 10805715081) (lf 105557613084696) (lf 10805715081) (lf 10805715081)) (node (lf 1396149973103820822) (lf 918826688060915736) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 2056413) (lf 9371846814931498893376) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 1062950677867495480) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1279072873654468628) (lf 878296496611885096) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 141300197744801) (lf 1008898681950502940) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892547) (lf 950349691261059092) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 134151828045866) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 1144027568137027662) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871749) (lf 9371846796239801221150) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590572) (lf 91268592222216) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055115281) (lf 7527082309176361648144) (lf 26941055115281) (lf 26941055115281)) (node (lf 778329) (lf 9371846803936382615596) (lf 778329) (lf 778329)) (node (lf 7852564533) (lf 1062937482520002574) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190542357) (lf 107212987154460) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 918833285130780696) (lf 3825639465) (lf 3825639465)) (node (lf 6241820749) (lf 7822338331533634011208) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388927) (lf 1062977066146562152) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140077751713934) (lf 900827139401121836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55530505183301) (lf 954862082686615580) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564549) (lf 950350791846445092) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 129754318340146) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 129757942218856) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 1008905283517022260) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4899528711) (lf 1135019264605519900) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 14161477688) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499207) (lf 3440993) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611234443) (lf 864770297587499024) (lf 11611234443) (lf 11611234443)) (node (lf 131405532717199) (lf 9371720700947792756776) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438324303) (lf 78074720927756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87420906365067) (lf 810727102260609040) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 9298167898639304491024) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 9298023803242437673012) (lf 6510288981) (lf 6510288981)) (node (lf 7047159865) (lf 129752305074196) (lf 7047159865) (lf 7047159865))) (node (node (lf 2080563207) (lf 116553870237724) (lf 2080563207) (lf 2080563207)) (node (lf 137451705548954) (lf 1144026463994478616) (lf 137451705548954) (lf 137451705548954)) (node (lf 1826975) (lf 9372081009808703979598) (lf 1826975) (lf 1826975)) (node (lf 3227907) (lf 8560118002699601379364) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3244351) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 954868679756505152) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534344) (lf 7822176178857304195102) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638257865) (lf 140750239719486) (lf 15638257865) (lf 15638257865))) (node (node (lf 5033287691) (lf 3178861) (lf 5033287691) (lf 5033287691)) (node (lf 59926672416781) (lf 1008885487810871312) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101173905) (lf 9298059825442386935848) (lf 15101173905) (lf 15101173905)) (node (lf 1958125) (lf 91268860657676) (lf 1958125) (lf 1958125))) (node (node (lf 1224988445433233416) (lf 107212987154456) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1098979476296319140) (lf 774706000279355416) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 761931) (lf 9371873829932193398836) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 140748629737510) (lf 2089211) (lf 2089211))) (node (node (lf 2080612379) (lf 900827138461597726) (lf 2080612379) (lf 2080612379)) (node (lf 2089151) (lf 927828389891653660) (lf 2089151) (lf 2089151)) (node (lf 876647) (lf 950350790235832332) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 107763280150566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 927853686511222860) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 7822230222052832739358) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 828750301493657608) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 3473785) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583339) (lf 8264898028930557345808) (lf 16040583339) (lf 16040583339)) (node (lf 51132995510293) (lf 9371756731943835041836) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 130851279847436) (lf 16577880243) (lf 16577880243))) (node (node (lf 82814444134824463330082835) (lf 112163272884248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 1144006672784883736) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 9298077853035035983936) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 12751994942) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 954855485616750627) (lf 1302559) (lf 1302559)) (node (lf 140750441922720) (lf 864785690750451740) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990851) (lf 14161182740) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 1044936275599491120) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1144030862041055267) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480325) (lf 9371864810638310735902) (lf 15906480325) (lf 15906480325)) (node (lf 15906726061) (lf 9127198728) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369129474381414440) (lf 9297969740255699828752) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 581655) (lf 9298077842039919706156) (lf 581655) (lf 581655)) (node (lf 139104664576181) (lf 140747018207246) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801187861) (lf 94568939094044) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 1135006070465789976) (lf 3825541145) (lf 3825541145)) (node (lf 6241755165) (lf 9298167929425630068808) (lf 6241755165) (lf 6241755165)) (node (lf 9445881518900173848766) (lf 140753327358060) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123708011454609) (lf 1008900885470511148) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115943859833552900) (lf 900825483422728220) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1044951123033391140) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 107764488110136) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 134156257230956) (lf 1204359)) (node (lf 99517413531813) (lf 1135014320561684532) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503777927) (lf 1135020364117164060) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 140749837066296) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261111941) (lf 3539297) (lf 110512261111941) (lf 110512261111941)) (node (lf 1400971) (lf 954842291477086224) (lf 1400971) (lf 1400971)) (node (lf 1695949) (lf 9371756729744811786280) (lf 1695949) (lf 1695949)) (node (lf 17114718443) (lf 738678309214519308) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671497359) (lf 878307490117713936) (lf 10671497359) (lf 10671497359)) (node (lf 11363716797751741415444) (lf 92361661317144) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6510288969) (lf 7822320306140008218676) (lf 6510288969) (lf 6510288969)) (node (lf 206715166064696) (lf 747687708834709540) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 10671546503) (lf 138549404860444) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 1008922871206674456) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 9372081019704308629600) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 129753378816036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 15503515783) (lf 1135012667535654947) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 7084324430306089467934) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241449) (lf 1099008065611399276) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624254603) (lf 3342701) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 6641539514444890226704) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646737) (lf 9298113868637915480104) (lf 1646737) (lf 1646737)) (node (lf 17248919785) (lf 93467883945996) (lf 17248919785) (lf 17248919785))) (node (node (lf 88520417992845) (lf 94562496643096) (lf 88520417992845) (lf 88520417992845)) (node (lf 4228325427) (lf 954849988058529816) (lf 4228325427) (lf 4228325427)) (node (lf 1007699) (lf 9298167918430513791028) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347548) (lf 1310768) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2080595979) (lf 954870333990141982) (lf 2080595979) (lf 2080595979)) (node (lf 35738356228145) (lf 1144001175226662940) (lf 35738356228145) (lf 35738356228145)) (node (lf 106994141370981130044981282) (lf 14966423564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293455) (lf 17181229094) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3539273) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 1135019269370642508) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285601153092) (lf 7379562407478526738462) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15772246187) (lf 6125057697579801018376) (lf 15772246187) (lf 15772246187))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040386703) (lf 7084324422609508073488) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726248130400632852) (lf 7822284272944942678060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566579) (lf 1153029266142167052) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013723795) (lf 123158389325848) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 918828887084204056) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 9298086860234290741312) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703836) (lf 15973220462) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960982613777367054) (lf 1008913530189774888) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 954857684640038940) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 101165807951928) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 15570108464) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852209159) (lf 3539285) (lf 40133852209159) (lf 40133852209159)) (node (lf 128105521160329) (lf 1135030259721961507) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906480269) (lf 9371900839435329765406) (lf 15906480269) (lf 15906480269)) (node (lf 16980484325) (lf 7010591485112017682440) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891648401546) (lf 13086515228) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215908654132547092496) (lf 7822284257551779889168) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777863) (lf 9371873825534146887724) (lf 1777863) (lf 1777863)) (node (lf 139104664330421) (lf 10738630676) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283283) (lf 98966985670684) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416614568) (lf 927847081589604376) (lf 12416614568) (lf 12416614568)) (node (lf 16980386013) (lf 9371873843126332932172) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002305) (lf 6789149506826970382372) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1008911880453079184) (lf 1144021519279570988) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377247941) (lf 1008911876090232860) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1044951123167608870) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 134152767569976) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597579) (lf 3227955) (lf 1153052359242137662) (lf 1597579)) (node (lf 125906229469349) (lf 1144021519816441908) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 1144030862041055260) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 15839420524) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 3260771) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131685) (lf 711647907975233552) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893181585) (lf 7822284270745919422504) (lf 13893181585) (lf 13893181585)) (node (lf 17114718415) (lf 1044923083876270092) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671480967) (lf 1008885487811190800) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 109955994845208) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 7600977391653600460852) (lf 5973286937) (lf 5973286937)) (node (lf 8523833459) (lf 1062939682751217700) (lf 8523833459) (lf 8523833459))) (node (node (lf 48932092846089) (lf 878294296917508126) (lf 48932092846089) (lf 48932092846089)) (node (lf 1432213955031851038) (lf 1144037459110920216) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 141302345474209) (lf 950350789967396872) (lf 141302345474209) (lf 141302345474209)) (node (lf 3547567) (lf 1153051257985663012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 1144019866924638272) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 7822194193255813709854) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 76974940848136) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3342703) (lf 13624500363) (lf 13624500363)) (node (lf 129753983303844) (lf 9297870661063897497616) (lf 129753983303844) (lf 129753983303844)) (node (lf 680003) (lf 9372080988917983051816) (lf 680003) (lf 680003)) (node (lf 140753462198504) (lf 97865930522636) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10805715087) (lf 98960543219736) (lf 10805715087) (lf 10805715087)) (node (lf 4228276263) (lf 774711497837576216) (lf 4228276263) (lf 4228276263)) (node (lf 1007643) (lf 7600959383852160712768) (lf 1007643) (lf 1007643)) (node (lf 14020088513050675347548) (lf 11946688562) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269907) (lf 1134993975838007326) (lf 1269907) (lf 1269907)) (node (lf 1441187619047669808) (lf 900812289282998300) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 1004403881503293454) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 107763548586026) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 4765048839) (lf 4765048839)) (node (lf 57728186064937) (lf 1144026468625399884) (lf 57728186064937) (lf 57728186064937)) (node (lf 12249124504285601103884) (lf 8265006123018195828766) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792478765) (lf 8560027915313891016712) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130853293572238) (lf 9297933711458680799248) (lf 130853293572238) (lf 130853293572238)) (node (lf 8117540287063797563540) (lf 7527172396562072010796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566565) (lf 1153055654421626892) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944596496403) (lf 138551552344088) (lf 15944596496403) (lf 15944596496403)) (node (lf 466985) (lf 1135001672419213336) (lf 466985) (lf 466985)) (node (lf 6510321749) (lf 9371900858127027437632) (lf 6510321749) (lf 6510321749)) (node (lf 1720444884832075870) (lf 1062957274937262148) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 8191075032088930599054) (lf 878300894926897196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630403) (lf 864790088797028380) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1826976) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 2097200) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3473751) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 1144037463741677664) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854107422429315212) (lf 6641602578033813061672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 107761266884616) (lf 16980484269) (lf 16980484269))) (node (node (lf 17043571204107) (lf 107212047581200) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308936883) (lf 7822320286348798918672) (lf 16308936883) (lf 16308936883)) (node (lf 2023635) (lf 9298167914032467279916) (lf 2023635) (lf 2023635)) (node (lf 1135041812513849524) (lf 90169885884436) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 116560313360530) (lf 105564055535644) (lf 116560313360530) (lf 116560313360530)) (node (lf 12819259547) (lf 1144019866924613656) (lf 12819259547) (lf 12819259547)) (node (lf 1135030266232471756) (lf 9298167931624653324364) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17249050849) (lf 93469494558756) (lf 17249050849) (lf 17249050849))) (node (node (lf 352291) (lf 918833290969448500) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 927851479636181020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 679984) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 1153049060304551992) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 129755526299716) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 954862082686738484) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 927853678659469340) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 17180549168) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736873683535806474) (lf 756683904919994384) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12322920488879339945998) (lf 7822194198753371848744) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127393965) (lf 1153025967338799112) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961376916589078724614) (lf 878294295977984016) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 29140480991253) (lf 8265096187314162008080) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 7600923348458071916596) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 101165002326036) (lf 17114783975) (lf 17114783975))) (node (node (lf 204823) (lf 113262784528412) (lf 204823) (lf 204823)) (node (lf 104465551409306) (lf 954875276826345496) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843423) (lf 9371900865823608832078) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 97867541135396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 8412490009117514285188) (lf 927848738507571264) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532535098123534404) (lf 6641584558137745408030) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047258185) (lf 2097363) (lf 7047258185) (lf 7047258185))) (node (node (lf 1006739467) (lf 3228009) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 900799095143366672) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679561) (lf 7600959370658021179432) (lf 1679561) (lf 1679561)) (node (lf 17114718415) (lf 90169349013516) (lf 17114718415) (lf 17114718415))) (node (node (lf 26939175854093) (lf 13086457880) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 138546786828312) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866671304) (lf 7822347327737772490804) (lf 123159866671304) (lf 123159866671304)) (node (lf 2072827) (lf 1044926383753330726) (lf 2072827) (lf 2072827))) (node (node (lf 10330573028832560988168) (lf 878300893987373086) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114341567) (lf 864777994168942620) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 1062965519663857672) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 97867675353126) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 1008916280780783688) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214667) (lf 7379508364282998194206) (lf 5302214667) (lf 5302214667)) (node (lf 7449960491) (lf 6051198663690790535176) (lf 7449960491) (lf 7449960491))) (node (node (lf 24740957888523) (lf 3408249) (lf 24740957888523) (lf 24740957888523)) (node (lf 11476983951) (lf 7379454313390888255504) (lf 11476983951) (lf 11476983951)) (node (lf 1990867) (lf 7822230229749414133804) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 107215269134360) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1396146674166186006) (lf 954855485616750616) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1810587) (lf 7600977398250670227520) (lf 1810587) (lf 1810587)) (node (lf 141304224719069) (lf 1071957877122252856) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1279072873654468620) (lf 864783498371137576) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 141300197695649) (lf 1134999473395925020) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892515) (lf 950350790772703252) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 17181261866) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 1008922875703066708) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713566560397) (lf 7822338308443889827870) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 8560036922513145774088) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605713) (lf 7600869285471334072336) (lf 35737416605713) (lf 35737416605713)) (node (lf 729159) (lf 7600977387255553949740) (lf 729159) (lf 729159)) (node (lf 7852433461) (lf 140748226936846) (lf 7852433461) (lf 7852433461))) (node (node (lf 46730922074117) (lf 92369915805724) (lf 46730922074117) (lf 46730922074117)) (node (lf 3825639449) (lf 927840484519739416) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 9371864833728054919240) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106334) (lf 1071984265401319528) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 106113677910161) (lf 927848737165393964) (lf 106113677910161) (lf 106113677910161)) (node (lf 42336097181701) (lf 1008905279020367900) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564517) (lf 14161313828) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 134152364916786) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 130857453863016) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1008905279020490804) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302181895) (lf 1144026463994478620) (lf 5302181895) (lf 5302181895)) (node (lf 16577798375) (lf 1044951124375568440) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111943) (lf 3473761) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772000427) (lf 900799095143333904) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 7084360464600666636328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438291535) (lf 1152999579327774732) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731956875) (lf 864770297587589136) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 9371954874934276915216) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 9371810779537410097204) (lf 5973385289) (lf 5973385289)) (node (lf 206715971502168) (lf 134150351650836) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 253975) (lf 116561319460892) (lf 253975) (lf 253975)) (node (lf 137450900242586) (lf 954876376337989656) (lf 137450900242586) (lf 137450900242586)) (node (lf 1843297) (lf 9298167936022699835476) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 1153022670682914852) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 954870336271843392) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12101532535098123517960) (lf 8264898036627138740254) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638257833) (lf 140751649882174) (lf 15638257833) (lf 15638257833))) (node (node (lf 9597722763) (lf 3195245) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 1134986279256293392) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679505) (lf 7822338313941447966760) (lf 1679505) (lf 1679505)) (node (lf 17248936169) (lf 8707610877302113878028) (lf 17248936169) (lf 17248936169))) (node (node (lf 1225005488064806924) (lf 107213658325016) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1098979476296319124) (lf 810734797835190296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1007709) (lf 8265096207105371308084) (lf 1007709) (lf 1007709)) (node (lf 2056435) (lf 828755800662409258) (lf 2056435) (lf 2056435))) (node (node (lf 1946378259) (lf 918841536971112478) (lf 1946378259) (lf 1946378259)) (node (lf 17114325151) (lf 954849988058529820) (lf 17114325151) (lf 17114325151)) (node (lf 843843) (lf 950357387305697292) (lf 843843) (lf 843843)) (node (lf 3293453) (lf 127554489745446) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061861) (lf 954875282128011340) (lf 31339370061861) (lf 31339370061861)) (node (lf 1679437) (lf 8264952079822667284510) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 10738532360) (lf 16846282987) (lf 16846282987))) (node (node (lf 42333143965709) (lf 3506553) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040419471) (lf 9297915697060171284496) (lf 16040419471) (lf 16040419471)) (node (lf 64327135043605) (lf 7379562415175108132908) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 134149814779916) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 113262784528408) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 810742494416699416) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 9371864829330008408128) (lf 2056403) (lf 2056403)) (node (lf 1153060609606975724) (lf 13154648132) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10551960965571011592206) (lf 954855485616971816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231119008) (lf 900814488306286620) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990819) (lf 950363984912433172) (lf 1990819) (lf 1990819)) (node (lf 3473689) (lf 140749836845104) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 1144030864524427348) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758931085) (lf 9371873817837565493278) (lf 13758931085) (lf 13758931085)) (node (lf 139104127639757) (lf 1044909887320358920) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369121227708629008) (lf 9371756716550672252944) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12617996333166321254422) (lf 9371864818334892130348) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 134706483601589) (lf 129751902421006) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83417800140907063963435012) (lf 94562496643100) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288703145) (lf 1144013269854748696) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369885) (lf 9371954905720602493000) (lf 8389369885) (lf 8389369885)) (node (lf 9408965512754617893054) (lf 140753461575790) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 105563922088080) (lf 1008913530458210348) (lf 105563922088080) (lf 105563922088080)) (node (lf 117111747322053) (lf 918839882200645660) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 140751649669156) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 127555697705016) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3326257) (lf 17181802604) (lf 1597575)) (node (lf 95119098552453) (lf 1144013269854748707) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486430125394151096454) (lf 1144027563506122780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 14161526846) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261177481) (lf 3162467) (lf 110512261177481) (lf 110512261177481)) (node (lf 1925291) (lf 1008885487810838544) (lf 1925291) (lf 1925291)) (node (lf 13893214353) (lf 7379562412976084877352) (lf 13893214353) (lf 13893214353)) (node (lf 1958123) (lf 87970325856268) (lf 1958123) (lf 1958123))) (node (node (lf 13892722831) (lf 900827137522073616) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740197) (lf 94560953008152) (lf 101716973740197) (lf 101716973740197)) (node (lf 794713) (lf 8265042163909842763828) (lf 794713) (lf 794713)) (node (lf 2056315) (lf 90170691289124) (lf 2056315) (lf 2056315))) (node (node (lf 86871553228934) (lf 138551552344092) (lf 86871553228934) (lf 86871553228934)) (node (lf 8523358271) (lf 1135023662652096536) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818524) (lf 639585919447449608) (lf 193520556818524) (lf 193520556818524)) (node (lf 3318163) (lf 134151425392676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 1035920284480454790) (lf 1135012667535679552) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270217) (lf 7379472335485979164702) (lf 14564270217) (lf 14564270217)) (node (lf 128108474212521) (lf 720652915320127496) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476787339) (lf 3162479) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 7084261372214724771856) (lf 130303739125901) (lf 130303739125901)) (node (lf 1843345) (lf 9371900844932887904296) (lf 1843345) (lf 1843345)) (node (lf 1941737) (lf 828739301008605196) (lf 1941737) (lf 1941737))) (node (node (lf 9731956877) (lf 107213926793240) (lf 9731956877) (lf 9731956877)) (node (lf 3825623079) (lf 1008893184392282136) (lf 3825623079) (lf 3825623079)) (node (lf 679963) (lf 9371954894725486215220) (lf 679963) (lf 679963)) (node (lf 1711436586065756268) (lf 127554087092272) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671579283) (lf 1008913529518686238) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047669808) (lf 774711497837576220) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 1098994316951322636) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 828755793683021866) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999397) (lf 1144026463994478627) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249052438445024641036) (lf 7527136360068471586846) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9224444023324234301610) (lf 738665108900970504) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583311) (lf 7379472327789397770256) (lf 16040583311) (lf 16040583311)) (node (lf 102762974708232082422267924) (lf 8265006130714777223212) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679253) (lf 1153049057351761932) (lf 7852679253) (lf 7852679253))) (node (node (lf 12013756563) (lf 138546786885656) (lf 12013756563) (lf 12013756563)) (node (lf 4362543129) (lf 927836086473162776) (lf 4362543129) (lf 4362543129)) (node (lf 2056347) (lf 9371873836529263165504) (lf 2056347) (lf 2056347)) (node (lf 1153060609204256988) (lf 16375873652) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88521357582479) (lf 1134999476013858856) (lf 88521357582479) (lf 88521357582479)) (node (lf 581699) (lf 1008900880973791260) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 122607895838776) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 15838576688) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 13745036271621) (lf 13745036271621)) (node (lf 828755251310133384) (lf 1135030259721961539) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121509793800333) (lf 9298167906335885885470) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 8560117987306438590472) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 139651063988259) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 8265006115321614434320) (lf 1466419) (lf 1466419)) (node (lf 2023641) (lf 8265096202707324796972) (lf 2023641) (lf 2023641)) (node (lf 134705544077493) (lf 882793497827508244) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 98960543219740) (lf 117110136283269) (lf 117110136283269)) (node (lf 12886417576) (lf 954868679756480536) (lf 12886417576) (lf 12886417576)) (node (lf 14832804045) (lf 8265096220299510841420) (lf 14832804045) (lf 14832804045)) (node (lf 17249067233) (lf 91270471270436) (lf 17249067233) (lf 17249067233))) (node (node (lf 123158188531856) (lf 864790088797028387) (lf 123158188531856) (lf 123158188531856)) (node (lf 117111747289221) (lf 1135012667535654940) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 14161362986) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 17181376568) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335443) (lf 3277107) (lf 1153055657777070142) (lf 1335443)) (node (lf 99517413499013) (lf 900825483422728227) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 1135030259721961500) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 15839518828) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900812293645844612) (lf 3309923) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941055131661) (lf 756683904920027152) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843407) (lf 8265006128515753967656) (lf 1843407) (lf 1843407)) (node (lf 2089199) (lf 1062937482385784844) (lf 2089199) (lf 2089199))) (node (node (lf 13892837519) (lf 1008913528579162128) (lf 13892837519) (lf 13892837519)) (node (lf 134702322573477) (lf 112155286536216) (lf 134702322573477) (lf 134702322573477)) (node (lf 729113) (lf 7822338320538517733428) (lf 729113) (lf 729113)) (node (lf 8523833451) (lf 1071946882005975076) (lf 8523833451) (lf 8523833451))) (node (node (lf 10330428896601853558792) (lf 774706000279396382) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581247) (lf 1144052852273938456) (lf 1581247) (lf 1581247)) (node (lf 15101272225) (lf 950357387037261832) (lf 15101272225) (lf 15101272225)) (node (lf 3178761) (lf 93469628776486) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 1144021520621748288) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 8264916051025648255006) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 1152998479547695112) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129753983303820) (lf 9371657637358869921808) (lf 129753983303820) (lf 129753983303820)) (node (lf 942163) (lf 7084360466799689891884) (lf 942163) (lf 942163)) (node (lf 1990771) (lf 8707664920497642422284) (lf 1990771) (lf 1990771))) (node (node (lf 88520417976457) (lf 107214463729688) (lf 88520417976457) (lf 88520417976457)) (node (lf 3422871575) (lf 810740295393411096) (lf 3422871575) (lf 3422871575)) (node (lf 104576584825608356753915930) (lf 7822320312737077985344) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711436585663037532) (lf 12349341752) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1269899) (lf 1135014319085289502) (lf 1269899) (lf 1269899)) (node (lf 175926222979120) (lf 918826688060915740) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876131) (lf 14161133582) (lf 1876131) (lf 1876131)) (node (lf 3391763) (lf 127554758180906) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 954876383787122766) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980293) (lf 9298023791147809767454) (lf 13758980293) (lf 13758980293)) (node (lf 68726792429613) (lf 1153011673687425032) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81000834017453136398098436) (lf 3473789) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130854635782286) (lf 9371720687753653223440) (lf 130854635782286) (lf 130854635782286)) (node (lf 9003002018649834406036) (lf 7822320301741961707564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 87970460073998) (lf 8389566549) (lf 8389566549))) (node (node (lf 46731190509587) (lf 139648916504600) (lf 46731190509587) (lf 46731190509587)) (node (lf 466969) (lf 1144008871808172056) (lf 466969) (lf 466969)) (node (lf 6510321741) (lf 9298167925027583557696) (lf 6510321741) (lf 6510321741)) (node (lf 1720444884831944766) (lf 1071964474192019524) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 8191210140627843104918) (lf 864785690750451747) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 900818886352863260) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 116011631378500) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 140750642249776) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3490135) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279962452104) (lf 1144052852273938467) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1695823) (lf 7084324435803647606824) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 127552476479496) (lf 15906480301) (lf 15906480301))) (node (node (lf 43431850270731) (lf 89619861569552) (lf 43431850270731) (lf 43431850270731)) (node (lf 1089970077883973778) (lf 9298059812248247402512) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728663) (lf 9371954890327439704108) (lf 1728663) (lf 1728663)) (node (lf 1103514964915290292) (lf 93468420816916) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087049461892) (lf 105557613084700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819194011) (lf 954873077803057176) (lf 12819194011) (lf 12819194011)) (node (lf 794719) (lf 9371954907919625748556) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 828752495148138532) (lf 17249050817) (lf 17249050817))) (node (node (lf 417827) (lf 918841538447507508) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 954873077803057180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1728560) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 129755123646526) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p40634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x271428b85630b2a2224448888d11ce224c465882511ca233c3e69159072606ec8cd81e1030613fc0ca8193167a045408c835f231640c40d38ac10046056c0b286d300fe321c64083f309c145662c1875f0e2e06ec8cd83a103060e2c59e82f706be0d127a0cc7f072e31fc1ac837707563d021a1c359072e160c28b856322b1052e1a1834902960be28d5c58d03760e8408a81e0a34b1e048d251a98b1a0ebc81951a78ee646962ba85a4a3471c6489050d982b6059486c8c86a343058c0e2519f80fe06828cec5f10449466e2c6919aa3071c648c1902c8a031404283919b874240ca8ccc8e711ca449a8cbc5630b21465608a81f6a32743dc6125191898643628c7c591030a22540e887eb90761faa8c6c345104f232c413518b8ac614642c891898346461e446918591961f3289ec8e72279460e1c49120a303236c46c873aa2ff1c648b9517d8aea45ee3938750a2f313bc3e488e710ed45de17b838aa2eb20c441b88e711261f8444881d10a62165287ad0f503a145ce1cb911da23a449a878d0f111c945c641883b6a2df16348b7515b872e456a8b7c3ab2065456e2c1856322b545062c583a903be155c3b4472ba2821f82394c72b0e52174a8b6c04302f2006407b516b898e1ca4368516991ce1f8481b51678b161cb41d7876ea2cb130c2bb84de89b7130c26f43ef87de136a8b1c0c1038d45860608146a2bf130c26d515d912622428adc51922b344e42ca5157830e068a8aac1c522a743f43e550eb835a061487581d0a2a341040d140a38b160ec434f876c8143028400480a2a29f15d43a8514d86ae0ee28a5c7e111ce20c41dd5149819e3b428a3c165220b12ec88251458d2a1a642e951438afe40bc44488e70fc240b28a0c8e7111144f62c1913ca27f165444488e7227b23943af513b8ade447a887c5130976443a415c83b105544e61dc91379122224c41b5135911244ce47388e4a263239c4729120a25f04940e1512d8e4e44ae2bd867b0ea544a638c91278b060e5c3af512583761634819838b03260bfa891c889205d44862c1839b0ebd447e1cc910aa23b2394473911b90620ee288cc8db11b1445e46e886f09a94456439889311c21ce2889c0cf00fe38da888c86d109f236c427486f919621ba887c4d50346443643688db0f95442e2c1871921da236446d88e90ebd44261d68768a20f1f8447388890b29441626a886f11961f640e251038e72165482cd05911b144063698738a1ff224c3f450fd91b61f5a87dc71121f3224444988cea1ef0e5481b90f5877243ce3f090f191ce20c2877c39506b23d02876c7190e7143ae0e287e111ce1f52107c039041d43a62bb83ef09b9439e1b5851f034d1fde04387f711a61e7a30ec61d0c361422035c2030c3a01aa872c04301ed438e348839705d9438614785d2a1bf233c86ec8930fa122d605980ee81f30bac45a87ee81eb03d400580f8a1b717e437d428781560a1a86cc57109bd435e1ea845307d9119e2ac80b508ce03da86ad08f0fd9434e103831b0d960bfa422c8871089434685187eca19f03dc866c46908f61562865c153008605e2864c3d5099e0faa860c0ab2181431e3f788b505d940961039024a18b18fc33250c3814e049c06a50c183f20a7414150bf8a461422336c66d0ba501ae0358236a17b204c453c8c3114d42ee0df81bd004542e61cf83868f5723543d547878f0e001a85bc12705d542d60de838a8f171e2c00350b3918622c2858d09b05e510161ed8479080942be29184de9033234c40c50ad834e1e763ce87d2a15718fc30086650b6a22b446988968e9f1d3c2a28756a1530f6c20250a780d61422841c64103fa420a852c7ab116b2354408479b8f3622d2851c8d30fed420e054845321060a22850c201009a17f411447fb915a199a3c7c78f0ff5427e2da879b1141200632082848f1320043c4880f05d94276176909b8fee234c40750998d961bea84bc0a9053e0a0a84ac2010d9617ec115800d05fd207e3fc880391aa200a3c9c793103d424e84787a8a1230f6c02685fd08011f1e1ed804d0bfa100a3cbc7970f8d423e4698800a11b1fe440dc8d510351ebe44387aea1171eb4844c8c31081421e100804d0bfa089a842c8b10fe3230c3f8489b8f1e226c2da50838cce200446988aca10307f402c822ea0ff239c3f0507d8bea1d3283dc4ef0fca232c43d50798d960c7c37f507780aa18141175075817a1562839c3bd20e323244658834a0df22fc429506d8b0e130c2908508a0d7091c11d8e5ca0d30e3c833c7310e5e174a832c1b900451946328864f0ab1418e445906191b621b282fc56909a6070c82ec86f11961f622c9c5630386164c82dc7d720b3236c44550578882115a82ac44b091d414e14582dea0a31c9c827c28b07194136396876aa09715c42ba8c72a0931c9c3aa5047859e0e32822ce611cd6092c73750438b0a147c0c2836b03aa069c820c7e111ce1f2281fc75f07131fa444988ee870f0e242ab8386a07b18043238692a077064c0db81e4a0730d8c1dc466f8cde1a042e950378b0a06b429450358ce21a0c2e950338376077a818c51f06be1c42294c3952059139625d84e50a521352817c57f0a1a15742ca502d831e0742815c55f08ad40a62af90278afe164628c8590816b02c405a8558a04b054c17f502383f2083a810c04301e1) (q (ReplayFast.packedGroup 6 0x19ec3a651718af61d320a5c14b22e230fc2d08c350afe26944d0858b0e4e0d541d685171baa224444988cf0e221b4c3b8876b0ed21d3c34a86751389465641a83bea2e30ebc2c587271f16141c3b88768a15f068c0d3815b02c605940418cbf19aa333c822c4c30af21bd48574fa99126233c38a4f8b837639d62c691952065268e5db8888904b20944739170933f144c8da48a19f4a098482246258af61d4a0a5c7270b42052c66d8cff188606ec1d5838b0a2e15fc6ea888911ce20944488893119e0bdc1b4888d11961f3438a91ef16bd052e2d0858323e20da40a58625187e145c6ea8891111a224c4658837119e1f3438887150da607cc1df8b2d0b42097c1298f3f1bb63c640d48379210e0c8c18b8165237e138c61e46258e4e06ec1c5820705ee0e5c2d083690b060ddc3128b5b0a3e061c1a2882511ce20c446287c9077a208638a825f034d18961b485171baa22444498837119e0ef438a825f048e094c73a8fa91f16018c11b803f0b6e089a0a5c3930b420da42c183ab133e268c61f85171baa222444888e7112620944728837119e1d7c81c83bd0e221c5438e871f0bb2189412385b5029622844178820a3e3160c3938cd7186a145c0dd8b5106da465c4448891111a0eac473889311960e2c41288cf0f9a0bdc38a91ef830e0d1c12681a6a3db19ec2bd8754a3d705940e250f58b0a43d28f4d0ed23cf1c448e3d1c711b1479688c8832a3c715bc8f0c1632342454c0d1503f8b0640fa8efc36702c61b848e5c51f2395477628f856f0976059436f84d523b7320438851038976059488151d982ee05d401151d78af21d528eac0cf0385474e3bf83caa3a3155423e51cf8de21bac2e951cd8a2e40bc37390faa27f15fc2b08719227d472e0d190df0e2147260b685690dce44128e3c8db118d47163ee889311c1470e2b48165030a443a8e0c6e10e7140fe81f81d0a377162c3ba91baa37f15142a3838aa37312ec881c6df09a943ce2b7851f0dbe451a646c1d121e60ef2645d0f1077532260ad81c4990f033c0e34c8581f64582640d061118d30962bf85170ac2440a5dbc8e710492cf689988c49583102443bc8e710ee13ba4e2c7050e0e174a4e1c53d224121b63698710907320ec41c486991da1fa645f88688b432edc43685a1190230940d6818f13862b044e28c89167a0d7c64687e9190a322c290856f190e464e0b290d98dbe443a646c77b0f0232348c18c8a990b0d7c4e28c890b0e063c0d685850fd2322c86c9183119632343f2902d039e0e4c0808c850d4e41323f4c35f0a3e063c2ba87e9191a1c848c981a30fa2224c4678c83a06231f6369917a8fd30d7c28f818f035a16141cd902d0fc21fa447388930f9223bc0d191210e2e464a4e2c18f035a161428b85630b2a222447387e1205a073c1c9839b02023234642858b0d4e1de482649c3990230940c781ad0b0a270c4e281ed19122cf428b85630b2a0d7c4448891111a462c47388931196056c0b181650fc2209446787cd18fa321c81681cf0e22069c1c9839b01f61b4c0378c8d0b161cb464184f72371320e396858b0986137c2708547210e0e2c1c6833305ee0bec17e8297052a0f1c1a3904d0ed208b435285070a06174c03683fb87f6008a640c1e703d62b046448b3d0afe145c2b18595030e0d7c4458891111a462c46d88931196056c0b287d710b2233c3e68c870e22069c26186d300fe320429190e909c2320c1f080cf205740ac8dec53b038d46ee3908768a36f01fc0d3519382c6059463e8c8718ff1bd42bc87508b4321b463f8359232646dc56091bb191216842928c8101422cf41bb807f1cf146ee2c781f6a36f21b48c98bb718fe46dc612850b09ee0d640f48b3d06ee32240c3857f068637548c58c8d11122244446816511ce224c4658c8710ee233c3e685230e2a439c640841f09de38543599166a32731fc1ac8bb7232631fc1ac8bb72376322459e8377030e46f464591bf21b2232c41a83b9072e1ddc64650d98a3e23243e6871103461b4c36f90d90986321a8dfcc7f0b1a0d641d58ff9072e323439691b0a37b1df463f83590b1a1c9c1d58ff9072e46c464651bb8b1a31fc1ac886d176e15fc2c783431baa32344488893106e0ee41c981bb0d3e459c2839195a32a07928d8c69f0ed521b65db886d184a063c8d891b718fe46ec6448521167a321c1af81650ad2443c36986df191615d43c0917aa37746dc63f850b09ee13cc0d685850ac6165444488e70fc240b41c9839b191a1cb48dcc7790ed146de285818f0b0a0d6481b87e111ce1f244448dd51912148459e8c87236b05940d151b1976e06b47a08c7f236232242c391a51916460c646877b0b4a12dc2b98ac1190646ce07a80cf1d45460e2c2839b230546c65db8f4118fe06b42c285170ac6165444488e70fc240b41c9839b191a1de41e651af8dc21c427a0c35921ed375628b85630b2921b65db8f4109f2142c8d78c890a4a14846408b3d190e061c1af84bb0ad205940d187cb11b621b4269919b167a061c1af81a30fa2224c46787c911ce21dc1bb8dd509de106c38a51af89f2466c63f8343235d3d065db8f41235f32348d6d1a90a0e456634f91669e833d048d68c89235e239c41288e522b20e4c3c183cca35f1f24462919b030613fc59e851f06be40c40d186d321b146b62c1858d1386) (ReplayFast.packedGroup 6 0x232c425487b9196232242cc8db10f5053646d814c905f236c42c482391b6208a362c8e70d8914fe473853e8f3320bc3cc4887905e22f2442c82f1155211e41788468823221c20847b5910e1ed23d2c8870f491f1645d87c49103234c440478791a61e1a441c8d3116d1ece46987b28d8b230436245b5913a16d2440c8970b6921fe44f85b490fb22642da453f910614fa43dc8850a7d13be43e84ee90f32204277484b90f613ba424c87f09dd1efe43c84ee882321242084799909610420a6c7bf0299001e3cc80068f231e44003478d8f1a001a8fec18f03a316140e8415586361b2c0aa82fe87df148c2bb83ee8ec3160c3b045298b0a14a28d3c72123f946962c591a6a12b161c8d250798bf641e282ac31f212941362c5904c8b13162482a422b840208aa114c20104510ff61ed83fc88070f6c20146d1898e1b420acc4c902b108961008224844f080411342238402088a11bc203046d16962c385a489c7130c27144dd89861372270c4c309c111361ef844c87ff0f6c1ff440187b6100220bc3dd082d123e2c4848e8edf162c3b747678b161d9a3b5c58b0ed50bfe10382fe83c716340f141dd8b1a0772819c58d2065077e2c681de83c316340f047698b161da23b6c58b0ed945ae382916aa077163481d41e58b1a0792935c1cf0a761212934c18724cf14642c8c57f034e461c2c85265830e498e28c902f215b42b444a5261967a1c4292fc03b01311f46253849b0fa2334292ec145014149660c38348a4a31bc43759144a48f19a44e247578cea1bcc3ab523986220c4c7c4522d830e443a61ac6e9186942ce2b791029083199c859884090a71ba44295197835a460a42fc8e11126217a61ac4bb0ade30d288bc87311c1213e20490570852213c42c5103835a0712640c7190ade1ce261ac73902da445a472d111084d22462bf85911122224c46788cc8f9b15fc8cb442b810610aa088c11109620ddc08885a116a20db46678083096e12ac56a80a101ea33440678e3a82973204389411199ae052c0fb85a116a215fc8cb88911126233c46684b5199d043608681110045052e5a8857f232e16844488893119e223446587cd119a333c28f836d029623940d3807d096a2b52472c183030a46a461a48d98a3e15bc88148cd8a3e0db492348538ade44122cac57f0b291f5e2bf90fb0b291f4682b8cd289bf145c928414b829633642d08cdb0b062d441b6851f23ba335426f85210a46335c6679239232d137e66d88e5029633645a885a106da477466a85710986147c2b784b715aa01f42158ccf0fa21c4436984df07de056c668819f019e1f2c46d87d703951f4626187190ade231c46788db112623643e8819f02b64962215c4c30a3e0db4314921f0e2a13b446688cf117e224c42987d10856067c1f0815b09b9487e28f836d010618a490f81a691cb2d4428f85a106da336c0a58cd90e32160c2b78cd70f0a465c444888b1122239c46d889311ca2164467875d0e2a1a2c916525b86ee3d2a92cd10109bd495e38c856f0dc2494292ac7190ade494e28886df24a31c44463924f91b6236439c524d918e1c3a925c585030a0742924c891112620dc1b483bea33b08048ce50f182b6136a1dbd0f1076d491e3148714a48b1c9439185d2a487151c2ab875490a3232c42848558cea490a41dc83507711f4e3e98429107621523efc83b0fbd490e33485d2a48306b481652098e424822884c7710e42442291fc721076247f291ec6ed0de64512901c5870aea480a91dc715227a2312884c58b22112076461881ca47318a47d45237819e38fa91ac67b0e9d3ea67d48890a467030422c523190c62132917c0e90045134e25d84d2a45b188431486bd199e129c32c84b50936334456a8cd32457033c22084589d0f3a1c3e650af82c615a4373910e829716848578369029548a62c385a5244f12dc0f7414b829643dc85752258ad2488e0b2910e991b16146465221a1fa20ca8ffc649138942be8ff90aea43f3ea43e851eb8ad247aa3f0c8e70fc240b28eac56d23a94876100832ca20f158c0d68585220e14a290dc16d038948061969201065d44160b69104a15f052c2d090af06d243da3cac007110e1e52909c727242548662b181ad231f16148c75217830a068a90ac5851baa45a44445213875a47f2908c07d034d40b62c2839b2059483e1ae8710a41b222c905c8db0fae071a904c39323f942be66b85170ac6052c2c285a10b2a223446587cd215e2d42903c629236148060248226a15f06141b690aea3630d7438a5195a0de1f3a743c8cb2329052e0a58e87186a168490091b11565480625b814a90e7224c43951b185d212c424f84ab186e30ec61c808123e6033c42a81310f7b20ec3de486391ce218a743d1ff0b420d548ff8727075648140f4877d1d0e0ddc2d084b10142480473c4e879512161c2d0877d236212c456f80a115ae0e5c0418e86a40b15d42c3903309f2480e3be85a4a40301f40408b52835300ec077419f835213a40cf51ff8b422d441b6851f0e4e47fc46788930fa2061c85751ff8aea1c44369877d0ea147f62c591b0a3f714f429781c4a3f30d148fbc30b038947d625d851102da1b9c2b484d487df130c1f750e9898643a28f9c6290a3602048f8c4090859208641083bea36b0e5c1dc51378afe375489b9038a3631dc48d8474d8af6))) (q (ReplayFast.packedGroup 6 0x1024882529f8aba14341f192a0a4ef4a7c26a4cdb83ca336608c811d0045335e33d8cd299ab1c2c7a248d588122352669c6d32091334622284432501333e33d857b20911fee44087fa979b1c649274b518e56165256ac5fd2151223e3f4888e8fa313b4242442787c210f2088cb51084e2b5495e8bcd0fa2044466c931b0aea12c43be8ccf0b4a01fc29084ab093e33546688cd30ad2033c65fc3e3109d04463e88b51084e2b545e692bd022215bc66b8cd50a4215c425884ab093e16946678cd101ea334c3bb86bb00fe14740678cdb109e38dc96a83e120d632fc8af84dd01360c9c1948ea180c609e266bcbcd16a2109c56a8cd7199e01fc0c3927699af12c43e849e1a1fa070a3e8cbcd19ae2d4428c842715aa1f3444691851d4227845a88bcd084e2b5466b87cd111a21ec445931f19aa1f442bc85190a46129c66892eb25c527865a88bcd084e2b5466b87cd111a461498f8cd50fa215e428c89e10a463a823e8cb5119ae14642138ad5179a1f3444691850fa23a866678e9d80fe4ad23e8ccd719b22d445e6842715aa1f34445882f0ac64af40888239083218e49908cd101ea033c3e88e9d1d46176c35c86b30f0a3a7c75087590cb6180431588a311061a42991c503091d4b8e06792e2a6432d445e68cd70f9a223443d931f19aa49c41f7531f99ae2f345a8931d8f9a22348c2927f830e49fa98dc51f16a14c661f08456a62f1a2c3ae5315808e1002989c6cf20494c462c18187109223bc3ae4869890621a43ae530f830a04040d0930da30a4b02985c0af01e54c2628381dea4eb49d426a530190a210a295ec42703ee2f3456a84ab19a2033c07a93011da110be28e86d309c60f8421792bd08514c1e27681a6a60b12c40fb53038cb21af2980c4270b4607da97fc04101354bae1f0915f0da61bd497552fd90da136a97dc45925f321743ed52f780be026a46ac10111a94bd604d92f3802a05e2978c72d0ed14bbe3f487e6a5db05a488752eba5ce32fa974c47501e54b9e1b38710a5c715b487e882f25c54b962b6851f030e0d7c8e581a30da61f2c8af90fd105e0f84971c1c30a76115a970c04301dd4b7e8fa86e723b54b7614a838ca5b741fc89989c3938640b296cc3670dce05a48e552d58a3e4b5296bc7190ade1b7c88a88d8a5ab0d9c92b52d38c0218fc2eb862b0cce4b4644b88a4a59f1c643ae52cd870a1562965d121167a40c286fd2b521be4ae2964c1bb03c94b1e0b2835f251d4b1600c8178a587170c37c5111885e444426852c18fca219c46a52bfa56a437c81852bd89da1c2c0d352bb8026026a878c6d321e11236328848d08994ae61af8714a56f0f8c95552b5830e0d7c0d352b388121212958c87d11490ffe02083fea55f02bc07b52ad830a06b40e752ab8aba1b7c954d02f20c61342953c5630b2a06b4444907f039d4a961f184d308aa4a8e42e8870a543134c94fd061253b222c2ca48e58aca0f8c47284d2a5370d7c0d152998326008a94bc7190ebd4a562aa848ea52747ec39c52918dea138a381c5f908011bf638185bb0df94a3e289928d8dbe159c945d1db09a94a2607c9022a50f14ec242528583260562934d1110851109e5a8835f084e2f3425b8b5119ae158c934442796a20d7c213528389c6424419950978cb21d3a213c4b7084d27860ad816309b61bd465f49df8ada05944cf83e3212d109e5e68b5119ae4a0c0c387330f9a22348c28851111620bc44488630ac6147c4f089df133e068c66a815b02c605840ae8579197e1bd425a84a3095e138c6678cd319a20f8403a840920ae1104064842708aa120c3ca88b311554a0e5a8818716a22f3466c8cd70f9a22348c2887b111620bc44485630afe147c0d1816102ba218c28f89e113be40c438a86dd0daa12d46678075083e10943118877094612bc2998cd319a2115c22a8483019218fc940c79510fd49fe1af899ea4fb107c43b527b8bde100293cc52309b549de28f816511b249d688681a0a4e702cc07b52718da640c2937c6d309c549b63c387c0a4d71b7c81851efa3de069a928c04d0bfa08aa8f7d185234146d63908768a34322342cc518b8a3e16628bac7210ecd451e9288766a20b110424150eb88aa14e439d50d780961002862c22b04fd425e88684d2a10711842ac411182222f3283bc35b24d141ae01e804109b9417e369815b09c1375632c873a91cf1b4c32c873491b70d6c8f748d58b0249aa26fc56109bd234e2b49104919715fc8c548c98afe45d2461c58521d523062b49146917f12ec82f45938afe164a45ec359236922ee2b791a0916f0a9c841420f8bd2083a457c57f1ba922ae2eb90c4850f07ec143489f8bc2435a44ec24520d522661269076912707f484b480183fa20020e9c58503a516662bf859885f307fc17c422f83f608ba141c1fd05050a260fe8288850b07f414243e987aa0fa21f5c3d507d50fb61ea83ec89af12ec26b420d83f20832109c1f9042512162c0848489ab12ec26a44d1897613422cbc57f0b2d1d7e2c1875e839f16140e741d58b0a07523aec5830eb912262c084888907160424144878b02121a108c1f90421082e0fc820a9093224c42447dd91261f723c6c8c30f191e8e46187a290fb235443e478b91aa1e2a41fc8d5107d1f0e46a87c28fdf23543f7489791aa22ba42ec8bf10b91eee45f87ba9097) (q (ReplayFast.packedGroup 6 0x147c4f4522d9b1e2e6c373922ca78b02ac14153c38a6214bc81f53c1873e413a9dfc28b057520ae41588f0a51b144494653bd830e472a9d8c6e70dc22e5a9b5c4251ec546368c688eaa69f200c4084edf8dbe144438840c982e603243ca4e419d1639040958edea247158c28b932ea207158c88148c9872a063c46483b893d3158437086c5a6de16520c0c111224606045ac86c5269e07b456c84b119be01fc28e81eb187a27a467d92410fca4da68c292b4a69f33e40f58c3d035a1e0c9d8938507824e2a3a6c35123c51b165ac934f19ee1b1461e81e726d21d340f3818706be4dac66393b782c6232a9b5c35f030e2b642b185950e4e2234895918519d203d49b593af819e3b0a9d0c7690ed61c14923914527371bcc3a753818f36199a3a6ccf915b233dc2b1934f16b2061c2ca91df111a331c8c2936b0e994da60f38ad90ac60f1c3bc877f0b2a33ec67c92d5198e1d36446918510f6061c1af92b92062484431086d326d11b1667b8b590d8a1d3467c921319f644561cd92188e9b06b48c18cfb0e9a4862820c16327351b163bc877f274233ea0c0d123022206040f586c5165a06b48208b5f09622d4c28785850976063c92087e5222a212a820c78303d62cb4288818f0b0a12ec82087e5109644542588b52a51f0d742d051158812127c5ab5041831e07443a6c39327151b16088818103d6448c36284b10a2607ac3a69041186e061c1af89df095630e2499d15503411d3625887830a2605940f58569275e310c61b8721030e0d7c88789df0da61d3461c46c5822224cc36250d991b21c6436f9114926705942b4904112651b163c181650ad21b14499d0d918811b160c281650ad20d7c88786df271a34020c0d12302224d3c362928f030224cc5ad537da27a2222499c93316be4df4369872b24822cb49c08b4f0e4e0e840dd838b27070c6c1e553818ad205b493b537d92662d7c2b4874f0cb219ec5aa902f1112222c83f882f24822cb40f38a89019e117422c83e308822d4c24d8b56926724cc49b872126fa1c14923874f270245143798b4f2706418e83191f483034a3c3629123277a4eda0bec181001a05f29dec1650ad2044498e818706be49fc88787c90f961b4c83f90fd105e490461f874f03ce196433d8adb19d6033c0e1853b08b14eee0c393b982ca232a9dbd123251e1b1408881650ad24c744f789ed19fe061c1af927f0e42443c3e486d3176e1d3c33a924723761d9c1c99145068a0bdc8b5528f8d8a4d3c8918111251e2d6c5ae902f111a21ec9c2834d0dbe1c429dac187119543660c3835f21b11b16088877f0d894ece36f87388d8b4d3c8918569097604449478931126a2d6c5ae857f205e1de4444888b111a2d7c899911910f64aac36f87190ebe1d743878711241e1cd419d83350c02176c31f884b0d8a220420d88a30c554a3e0c3835f02ca4a3c4658cfc93d31e042ba89e913d647fe39083a323fe45ea9d8d18319f549d6005809aa25f06140d6851302ca15a493a84d510d621d483f87df225e073a84bc6d3212d4a9628792a4a75f06b40b2856922aa49fa820d27f20824902061c16306a2232a003c0cf01860fa44238006a75b011407753ab8466047c17053a9816e008a9d3c5eb0e9d4e9608f848ea747427c0388006a74306b48c1839b243233f2891c111224607b40f58aa117462c5c5ea84bb0a2612c45e7807f030a161495a87c910ee4e7e204849f17a54d763c19384a6a71a7c3b5512382224d745eb8bd5162e4d3c0c3912326a62e8c3bf83a1205e223496c918517964dac1e55123962e2f545eb835f030e15740e681f10246448c390877f12e225b41d191bb0ed61c1492391450e9e1bcc36992ed17954e7636586fea7370d440d1521186da48429b5c34d06de4dac0d35399a5b622229cbc3df0ab14e5636f8c24a72717ec37c539188361c4a9c7c779271b0e8c9c5c69f20994e261cd913ea70f1b24365838aa70b0e7c1e553838aba1652395c72b205d0e261c48760a7030e9c3b5537f8a0e07929bec3a723751f860c2816906a2068c88787c90a621f829bdc829104e43fc9bac8eb138518de022822a8c6318c431b85d28f331e64003512397aa4dd48915379a6de40ba8ffc7530be646ec8ff876aa6ef17cc37f5375a26641fc9a989c317b54dce2f993718c92174a9b7d0f920614db687d902ea6bb4d745ea536b80fa16829aed35d17b14da69ac85a0a6cf1cb41c546538ca6174a9b2c29707194d8e0e681f0a6c30404096535f8202073a9acc88d230a22245db81870346069c0ad806f26b14d7658b8bd726b740bc446887b24d54d66197827d26af0bdc9aac22d068d4d4e55081e717454d461288fcea69f4d3c5ac851919ed4d3e289850d16b54d360c392d8a0ef01f483b534b908e1fd29a4c5f508014d1e0d681d0a68b105c284534382da3c429a0c10125654a8e26892a308b94cfe2b2905725461342926d24d09a14cf626a924da0c2493299dc16d1e1d212642488cea673212c47553378faa41fc43187d18fa2073a905d20b10c94cd6370901aa667170c37d53318ac6145c996532fa0b61652996c8cf265745742ca53298d921bea993c67b0cea1002992c0af01dd4c8643d8710a63f1a7c98dc72d0edd4bae446887b25c70d4c3885293a1fa446494952bd8a721162950d04703c9491e33a9246a20b) (ReplayFast.packedGroup 6 0x61c1cd937b068a0bdc1c581ab205a45443f2830b26414dde26b86111e060d349bb86e10ac21f5a9bbc7e118354d360228f18a5bf06dc0c981dea4ef157493b5285a6960fa2916c1b7250947860c9919aa3931c448e3873e9e071f8426b8b250fc2135c9a68c188fc3135c1a687e1035a184496f91c9031e3c0c0b181a322a21f2c1cd906123ea3642781c18f173a2e542b4816d1e05472696f84d70c221f840d6834d2392063c8f081630e9a48b42b48d8ea3c32e544298b9aa3930e8c96f87e109ae0dbc1a6877526ee156c30881ad23c247245ca51e1831e06b48f053b18746469a96fd3b125be1f842b184d70c2206b42ca8889111641fc83091f5248247f49048b98a7634b7c2b184d70c220d349d887d6a5bf1f841a691f9830a4eda84bc28b057d3c0e0d6839b24821f8c3f290fd20c2209c8fc84d48b2714342b480cf0b2a164c445853b105e418422c909709a9001e06580068fc34fd41b787e1078e509c781877528353c0e1a684d725be18443bf8f02a85b21d43ce927ea78f18ac04391bd8f4a22a26c2c187276d1f8626b93f5069a36143f091bca67700ec07844878882121a8ded1bd0c222e5459a85630b2a223443d923f27621c423f0c4d70fc14b7e30892de9b0b135c9fa836f1eb236148dec1631e213616308834d1b0a4f1c781cb9724ae2e626c2c611069a1f845ca8b350ac6079c2ca8a951116223487e882f10f61c44369917b0e9e15ec32c8b87019e46f422c47e18c220d3496f44d7a7ea0dbc1a6941707820f1c0f58f0309ae1f846c285752676507459a533b82c6061ca1d4d858dfa361499d54118dce3c3a99dcb3527624cea6c2c51f030e41040b187cb20c247d4a088c728fc307b40d687e1285a1bf40c7943d0a3e41048f187c90f9641fc83081cf23ea2c24080904d0d4e3612a1ed3b1203550ee8bd94358da6472a800c67d0ea51f863f094350e661b8437e933b200150d60d681ed286a0e6c92087e320c247d45cb85750e4e1d4c54a867b0cfa2e1c07a80cf1d8950d65cc901f8a2247223f0c18f035a07b41d9851f2082058c8f191510f960e6c87e906123ea364c585857522f61c9c3a985f30dfe1b2c1c3828b030203340e044d79e060d341b7941707820f1c0f5943509ae1f8439986e10dfa063c80f8b2927e6307280fc39b203d135e5898baf176a147c0c386e702d2160c88784d70aca2ea42528baa8fc350ec3f08b2716462ca42ba8511287a45eaa1dc6d30dce45f460d47e18a3e063c2c2943b0aea45eca1f81690fc2443c26b8565180a1294607543f8aea147c60e943d8e4e1d4c2f986ff0d960e2c0d5902d26421f92a1dcc230fc2306aa1acf03069a0dbca0b83c1078e07aca1686fd266a2ecc5938c1b0b0a147c0c386e702d2443c26b85651806129460653f382d24fca781c34d06de505c1e083c703da07ac7818b19174a061c5519437286950e61458386a86f1a2c34f8beb07360e240ea81010d422f8aa1ad369209a2faaa14c72707154da61cd851f26f60d2411682e101f612c40ea8bdf0fca01fc9b44f0386de505c1e083c703d63c0c5b48b2f271650a2a19c18f039e040482694318d4e2d9aa17c5530ed550a60c785850a2212ec5b792410fca212c2588b6308124ff624f8b669e070dbca0b83c1078e07ac0c38f03189a07b457494290fc643f40d687e5230a3a7468a84a527f950b62ba9376a85706f417f5429835a49040e78d33020241343538d269e0705942b4834d06de505c1e3851f03d6068c88787c90f961b4c36f907f21fa3c0c8be8c509e070dbc9fa941707820f1c0f681ad039e070c7818aed248215d49bb8aee9e07049c7815377a3761c84382875126ee1d4aa13c1631de9509636782fea533065494c5423822a0782a10c1650a26507e0d69150a83b05b42b486e72515506e37e93b11ead4a2e288928aa78f15a40b693c6a0032e641cd9000a833144428d8b7ea82f1e0ca0ac39f079945063bd9140a8271c843a854118dc23c3aa07c3a5022a078a8a0d40f0b4a13dc27c91409093212438a540f8a8e15141d49309281b0ea43b4540b875213dc3b44ac18b022b02a04c6df23b5501e34f86bca80b04a479d414b8a22052c26a52238ad2061c91154038ade1c643ae868b1bab375435e5401835a492a9ffc67d0e9d4ff668f93fb819e15b40e34e9d8a3e3a729fcc11f03c1476e8ed84d0a7ef11342ac52a38aca0f8c95153f586de05f29f9c567221d4c3e204930ea7e3198439d53ef89f216929f6c6e10dbe34ba9f5c67d05854f969f293ed27d63ee29f6c29d05523ad29f5c2a31d714f967c093e51ef94fa614e82ab1f814f9e1528fd6a7cb0a7c75353e380924f862fd822a8c23145c30844d78976135c435887520c221dc3ce88c7034a107c38953918cfa0af28a8c18522a2492a272c07f24cd135e25d84e509ae4f840d287c90f3a21dc4689390a7c310742128877118a1c4a987c07f261d4f7e2978594a26b44d42ca46118a22147c5ca460f8c22183c28453dd905e11629d3c5ed274d4f6e0fe829d041d4f6680d8fe906123e629bed37d0b294f5e2fb82b9045546268c49028a7a74f4c63953d5873634ca9e9c39b1b254f461e18f58a79f1594373928aa79b0f8c2695117a22e43b29e5c7190dc24b2a9e4c6e124c31c64930875ea78f4a2c9e386e716d94f1e36f928a93d3)))) (q (q (ReplayFast.packedGroup 6 0x473c1b7845d16d60e7c80e940f1e9a2844506919b037614040ca81e10232008c012887d070e4f5c50390d309b521f608f8d29141e282c11c82cf058e3d548b38f250c1234dc19e868d1e7a0bfc86986bf1eae1b7443e909f0ff21fd4117821100e23c641378e4ea8871bec2fc84dca883136c8af8153287f012c0bc540f879a13e48cd91cfa39e313a9ebc5450a8e0e3280ec36f203a0e7c22e8a0d14222bac0dc8c4f078e473e8e787791a6d4c4614582bca39f0e6c7a6501d86de11745068a11073e2bac0dc8c4f203a1f2483f91cf1a6a15e45f3924123fe34da0dcc1e70371473e1cf836f271634dc1cf836f1422283422e940f03ce2f9c8cb8c4e87130e6c1c49240a03b0dbc5b5834d030e147c0d1815b15d60e7c5088a0d08ba4f5ca138d37203a1a5c34d86a11a5250fc98891cf1a6950fe20484b51a2d473e2bc91cea623147c38c93110a6e378c8c1943ea39f473c8bd501d86de11745068a11073e2dac0c3834d0a3e068c0ad94271a6e40747b7839b287f079c627543d896a424259ec7190e222cf43ae5329a48a4ca2a13c69f284d4f5e1b78b6b030e0d3428f81a302b60e7c5088a0d08ba1a2c9eb8d37284f1db43b584f70e0e151426e84db0bf21ca2a07cf5b0736313c0dcc1b902194f5e1b78b6b069a061c28f81a715d60e7c11c83cd03ce2f9c627839b15d60d341d981e7189e49043f2882706920154304822f21463f4440782f2a6db00240785313819e04b26d2c581030e147c204807f1d3a36948bc51478a4643a20dcc3a5022a503c0f081b909f2151c832c043008e1372693c08b0226051a086d2df0219321e3909247228d281e1c69313070d043608687e1a5be078c0f0819520c906e696f940f022a06540f08147037202440114797821e044c01146a38122022c01144d7808a4f5a22ec7e109ae0dbc3cb834d0d4634bc22e8d3523ba2f9a501c73501a24af2221c2f911320d1a208c5330882110c43b887f00ae10423cbc6a30a324db4501888d10f640c43cb92b894071f841b7845d1a62158481386a28f2f0dbc3f0936d08ba34c436a86dd0f2e345450184a71a3d280e3f0836f1a2a117469886a30a3208e46438a031a661de425a8ae91da2033c5f24a038ac2165444491331a2a281c50187190eba1804315849b1146349c3468880990f1a8c1b787e1030e0d3428c845d1a6215842ca888d230a068c0d38029111620bc87e8be502ba1f841b78be50182345422e8d310ac2281c50186a3096a2ba4038849b1a4e415c1f5883d190e06c43c347978fc20dbc22e936d1a621b7436a85610d46061c5038a030a320d3431194271a3e1654444888b111a20bc8c280c98ac214642bf9267034600a420f8075084a21dc29984c108ae115432d887f0f2e0322a13c519069a16544469185034e01fc2578ae8a6db1a8c817888d10f649ac351845d0fc20dbc1a6818727722fa294ec62b110a1fd2351c36f08ba1f8426b834d16d62da45b686110dbe4db22c9c1e7281d11761b787e10d462c6426b8b6b16d21574308834d0efe4a74545902f11162234393882f10f644ac3888b650da6033c2c9874f099e11729e8c1f126ef1dfca0a529d8efe0dbc3f086a316322da426b8b6b27622dbc91a8b2f0e57063c0d6839b0e56074291ac1e724570e841e651bb87c6157482b910f905e4a72351c7e109ae0dbc3518be70fc20dbc26b86a32376443c62751bb8fc20dbc26b86a31a5e0d34a10839b276234da887c77f09ae1f841b786a31a5e05942b48187097618441a691bb247e34dc2c1887726ee2bac93f910f0f961b4c41792351a2e126c694874f0cb219ec9158d20a46b135c3f0836f0d4634bc1a68165030e15a488786d30efe18444ef92351a414dde20383a5096a079c08a8d1703c210242aa8d290d42123a8ddc7c9133d43e61d081bb0715331e0dd81e092f313e4282843c8d471a8c369836f0fc225e45f28a05a06243e43e646a38efe0dbc3f08979030e281c5018519069a08e43518be50ac61f344658889111622340b0815d176e20bc43d91850e2a069c39381bb074245ec8df874f0af60bdc32c8d1f068e181402a822f27821fe4663878b01a6111422c46a386de1f844bc8c4d06de25e43f0818717ca445469987210efe28145048519069a1f3490c888d072621ec8c291bb0ed61c540d391ff0d461884037874f0a8e27141c685f7059209ea868c185277125e60c393790dc61b5c36987e106de0d3411c93b912f243441a68187277212ec28c857f205e498c444888d20fe2edc899887710f6270c1eb80570e2a180c20f8973174a1c9c0dd83a107160bdc1a3822f0ff21ff443e84110e3e1a343ae50d1869a061c9dc8bea92f30e8c4bc89750eea46ec923874e9e07177481190d1045d1f8678187e1069a473222ec65908b91e6630187988fc31f84990c3c127a14a8679e8ef5060e3c623f0d37709ae184478187e1069a2c8c99092a1183a509c477915d0b31509e0c3872703760e2c17b9427068e08b44c4898d287a1654446887b230a1c4438a92b50db21b9430288990ff221f438f875d0d161a34170811f182150f62af8c0928771dfc895542790522edc8ae88c50b2a1c442ad941b8da61dfc3a852a1a6ee46ec28387210eea1dac99081bb25414fd616781e4a6431f8426b9377164618441a68baf0e4e4c849d88c1ca643) (q (ReplayFast.packedGroup 6 0xf8495c8411905e15fc2ec8605082218ac22a88a30cb62202688c51900fe16648c392b498fb0dbc4ff8aa293f7061c4f0843f0a320d3411c87cd119622348c281a70886278421f8519069a061c3e6888d230a069c74e8a0510f64ae44448bb727ba44cc43189ff03e2232c0ad83c7078211741b7823918fa27ec68880cf23554ac625c848b89161af28d5c36f1a2227840f883c7078246ac95880fb023e121c68952b1837640ec22d80f51d7604a474751ab8d16381c829917981ea3b42703c11f097127ee4fd85d903761b4c2bb916522f613dc27c8d1903ca1b549788d1b0e321d74300811f1a261a346e9d2b10c5531f6446887b0a324ae431090310da6061c8c281a700de068c0ad8889176e148c82384e1237e4f5c1f983f105ee0d1c116827b051608aa50dc04909c5285e024804d09b927fe4f0843f0a3227f41b7834d0472286c50b92b5230a22343e689fe9437061c46589fe942f048c22189ff974a12fe0f391aa888700a40c385190afe0d3450287cd02ba22244468bb710f61c542ec84431096180c02b841f278d110e1a693dd076612fc4ff82f3102620743c7844293ff374c1e38e0693fb278421f845d09960dbc1a68239039a145c8bc818f13fa15844ff8c7d23fe165450d8a171112222c446907f105e21ec8c287110e2a473c0d386dd0daa00a45f581ad02ba073c9c693991a36188c06484af1a494e660918053142e286c20c849d010e34b49fe879ea71b2bbc0f8940498fb27fc4f0843f06de284e8ff8b6e93ff45e49c649fd86de27f44f0843f16da47fc69c917908ba0d344ff87cd17d127fe5098a15031e22348c291cf02b60e8ca1349fd93fa31f44ff8c7d06de278421f91ff0f9a2faa8ffc18f0a2e0e6c9e18a1898fb11742bc818f22f2278421f851706de0d345b7839b143a4f0c2ca4a1d911a21ec63e871094334e642ca49ff93c210fc22e8579031e45e428b81cd0afe132c1b7834d1112223483f8bb7230a4f748e781a728260e4c1cd8a1d143245ec39386eb0de21d4c1e686690ba61a6c11982e1027a07c24fed17913c210fc28b845d13fa157c8ff859513fe2232a09c0292496075429b81ad036a06cc029884b02e60f5c93651ff88ba15e48bc836f127624fc8ff49ff8af221ec81886d3282527f63909179225645e422e857906de27f44ff91fe990f1d4c6438750a7fb040c3c35177835645da823c87b230a411a874c52307de43a4369815b27794f760fd81ff068d4e268478284a6c74f74445517993c210fc22e836f0a2e45e43bf877916da4e245b75179869a1dfc3bc91791a7244545f45179831e145c26585610b2a2224445888d20fe44cc417887b230a468c81892b9034e286c50b86dd0daa2fac0d681cf22f22bbc25784b51a4a346c972c623019145e603f81011a36126c6964c4b8ac21652573c7c502e5278622e917903da07ac2b8852106de27840ad84dd07c22b9c55a8ba5165e147c25884ab093e311c624943318952b9e22e85710a4227840ad84dd07b645e40f683c707820dbc1a68ae7035606b48168b191546061c972936317d540b61038205070d2b9e1a6836f08ba45e41e381ed0ae214844f0815b09ba0f8426d85f9078240b43f1882f27fa2a8c25884ab093e2b94848840115ce15b4220845708aa011c069865905862b4a9fec7e5230a1f8c417818f096250dc28d8e2d236e4ff2716c7e70fd21f942c28e2ca86f2f7c255849f1a22344c9b4c0cf0ada415a816d02d26d150ce03f80cf0ada213a4f0c45d22f20f1c0f681eb07820dbc1a689e0a5cb15c48ff872d203a0e2a716c1010812212c299848493c338b4972943716de2a2c58c84ab035a2d944f09432a86f063c28f81a30f9241fc9b481ad17d62a8ca1b904ca6d3063c0e7936902024e2c577540f8d4e41329b4c49f271634b2972cab5174a2cbc25884ab093e061c28f8c471892312c0d180cf0ada160420487c90f9621dc87e8537038527863f180cf0ada2782716c58325ca063c1cd8e2d26d22c64258849f24822d8c5b387e50a36102442553698736063c28f9151035a2a8c9b1d43726d14b962908571156a2e9459784ab1892033c97251cf8a3e068a8bcc45d21e314842b887830b49411e28f903121e2068a80ec5210ae251043659025288536a68cb8b2e9a531b2c507c5f30df514068af943f09b5116e14593c1284a0e1a21fd01d073e0dbc5b5845d069a140469a85790e4e21f41e391a722f61d4c69b86d30cb2061c28f84c3257e472c818807f02b623144638d1720fe44cc4178523138613748748c4f07c234842c681bb17ce1564067856d087e116a43ec77f07991406280901d073e0dbc22e887d078e048c5f381f10376283c39782ff070e0a2c14a8cc9019a3f748018fe91da20cf40778fb500760b1c74281291de1283e5f38123071a0e2c9e0829521a633240668ed101de03d40218047141b15dc2714a0b837607c243ec501078e40741cf836f08ba005400c800d037a21f4627903b023e34a45058d370e5a411c8264a0b8e32283c7ee8a0b11d623743ae868b1419283e2c0812316d6061c28f8d17013601fc74e84091b5245e2506c71917ce15bc31c8dd49417048c5b581870a3e0d3443d91850e22069c74e86d30256345c1f780f11da121f6280901d02464d8a280c39f06de0f3428091e1239d14061b7839f079a) (ReplayFast.packedGroup 6 0x53ae008801d01de12bc07b437f86fe1562a74c7270ea5539e3938558a6c7157c2209363205d53961ed83df0af619ec23e54e3888639bc7c1823f1f4953862ae920d205d537e06981c0a9bb085413f54db86d6473aa6cc28b057a0c7c1c354d78ae21372460c28b04420aea39fc5131181193e306864f0ba51cde39b852f0e7d5356297853d231d534e059838ca9a30ccc2f994cf86561b2c37c54cd85f60e2aa65d1ff1945101602385f508091a5e34d86970ba5532651f8a3323fe26aaa63cd5d1ab247fc62d54c5993a1b7c65054c3863a0e2aa60c2d304f952fe32b85d2a137016484d489983f6226270fc14101dd380e00780f69bd3387c70182ab1bd131f60228c7ca97b17c4a5dc045044d52e68478284a96b1b0417c4db59b6a52d46f454b784a60aa42d054b58552380aa59c7a3100946ee28d91baa96317c413994af807e089aa47c26d291d52b63d287f2a9570e545d154a98fda529e40c82f8a8970a7ca25454b8a96152482754a59766307c8ff8c22a9470c6426d54a1851a008aa4fc619046d527621c809ca937171411a8022a933184c11b549780c6017c16e54958cfa1d52a49cc5b07c63152a48d0d5042522de2f088b6a91f184ca46c063046d522e3208288a9130c5c1c554878c7e199aa42d1ff1741520e09280530109520609181f0a8c7518c6ee547f8f5e0352a3ec05528dd51ee0558288a8f3191c14442858c8e0a1294ec5dd0c024a7410654778c0218aaa3ac12301e151ce02c946ea8e3016411753898c824e243f6546f8c1208baa36c64728b551ae02c8605045d51a6304909aa8cf06b42b181c2a8cb165c2cc852d09ce1212a31c5870b1a07caa30c605045e517e315945d910a1ffaa2dc0ab2893512417554598062082a1a5c18f07364dec1a5430d861a3e5aa2bc25304b239aaa2ac02b2045514e2fb82b50efe1a22a28c5e3289e42168428666a89702a4a25544f8062408aa26c4332121512e32382ef28934d3c144544780b2511a852c2ef214a0362a23c60521370bbc84d822e8b4f169c2d68666a88b02a41445423874a079ca1153c38d960bfa21ac03b02664f0a201c4350bde010420152a38a1e4a8aa21c5150b2950fe28a8598a157175c85554338eba23b447787e922ba120c2738594a8633ae47c082af1fad50b602085ef086a1002a06c2b3008a03da3bac7750e424d4aa05c45d07954ff628f856902ca50b426a50a98af215ec8544e61801e006c0774e558bea17e43a744438886094c123825f1ca9110e2218259048239829a6d34d1fb9110e2218e56a69b3e641548ed0a65b3efc7c9829d1fa9462e7c98ec905523f5204fc03d013d27868c589e11d6a0a9475349e1854e27828c5cecb1f2a0a8c7e0507d801600640bd4f9d801200540bd4ea9803a004407b4dd5807e31f62fb8226943b0dbc1e549ff8f7a22524fec5fb044927861578f7c92ef0114111497388ba0dd249dc1b906e91a662bc86f120fa457a32dd20d0b29121e7c28ea9055a3e7222dd32d0e29110e1268f72887f02d483280ee882317dc11241df801e00444e241cb8ae214842d241c1838214c40e541b983be0dbc208877916de1dfc5b6871913c210fc2b083c313fa2cbc1e392df0a2e24fc49d845d0b2a222c88c81b90376466c5458b1903c2116c0ca8119169e008c066873b1e6a3a6c155934c8823278421f836f03be145c4fe8b2f08ba196c5b685610d322dbc1d484110a8a151c2bb940d0ed62d94283868b0b2a079444480fb10c6121ca18441193fa0dbc0ef8b2f0d322dbc1d489e1087e196c5b685610a2e24fc49d845d069a104431a8595111a21ec38886d3280e17d48af844328151a661b781df13c210fc32d8b6d0e321a644449133069a145c446887b0e2a18843ae868b111644642b08dd48d33077c1b7865b16da278421f86958ac2165a32dc45d0af2278421f836f03be145c1a68b190ac628742ca44438a8a457c27b80a2882310443b5876d0e0e1ca2208c6950d322714394940c83bf31f41f083db0886196c4f0843f0a3227f422e84cb06de0d3411c89ff174a25d44bb8973154634440c3918b17be2224445888d0a4643a41f98bb710f646148238be120624ae495a81a30a8e156c2bc807700e22fa436a8411068e0d240a4839302e64b7c0f081df0f8201943c380a5004531f622189e1087e146422e836f069a31f4688818723162f7c446852310f64614818905f034531f62218c7c93f7157c2ca444393c210fc1a689fb030e232c3e6888d0a32461495a8239088527ee4f0843f069a061c465815b0cb627f422e836f140a1b4c4fd93fd273213824fdca050a321f344469185030e069c03f88cb02b6222c41790fd188e148c87489fb18914ff64f0843f069a061c28c87cd111a46140d3865b27fa04ac79a53fd93c210fc50286d308ba0d340c388cb02b64ff427c84db0a8e459432d85190f9a22348c281a713fe50cc1e181e11d3650de02393c2a8673a8c02380f11e7602bca02c1291dcd4ff632d919aa78702bc078539989f2466a815c88b105e43f42b1902aa71b0b1c13d51ab816603c24fdc0cf0ac61b4c27083e12055196e0c383c113c210fc28c845d06de0d3411c89fb18fa34444bb897323162f7c444888b111a148c8748bb710f646148238be12062068c0d3855b0af246fc369815b17d20bdc27086d5068e))) (q (ReplayFast.packedGroup 6 0x234c59356179e822f92b0ac3990e324472b09cf41183558467a08be6ab830d8cae0560f85164f5a469c1ad11a558360c383952b95582e1b482e907795826355931aac0f145c1ac88c8ab6f1024afa44d1ab6e1342b02c3e309a157f6220848489a314442b284d0a0eb41d42ac4eed9d7639c40928eeca7db57f49f68d34abeb040422095f4ac070accab056018bea0ff2ae0c395031e5702affc56b27e157f618093ed0dce363aafdc6f30dda174aafcc8ed0fd24d02926c511249957de3c787aca4670af415d86592465578e84895e3080157d6a8f81d4abe7063ca8c5073a0e61c42af8c10108820e64af788ed11de1fa487f848509da075283ac72d20ea0e3432ac655089957be1cc9296a68311049a055ed8eee4e2e1d6938aa32314848c855eb842a0ddaaf4c2210579579e3be9000abcb107c42555e38bea0af2af0c07f257d21a62048868abbf056ca6b55dd8a424194acd55b9a48a56e2aedc3731e9557663d587a0abaf20d41de55d580fe0404204930d21cd567e1b5851f0732567aae9c77725e15496a9288c68ecf45143bb8766aba30f8436994eeab9f0a747cc55cd86b21c42ae5c36b10f6461441392b92062536c873834506921b040a495ca8fef226402a87f6ab970be48468898a30315ac33083b921ea20cc29e918090371fe440d82f8ab930e4ca1c55c78d3e1dbaae2c395030a56f41dc55c38f2a1ff2ae0c56b2a4d56fe37886750ea956f628f8831106a2edc43d9185068a40c418581a2ab771c843b89000ab731d4c3a886eb206956de3f48870ab6b16fc2e786faab670114aae53338b6e4ccaad8cf891fc60c1c78355af8b7a173437d55ad8c3a08daa83c5c50b9a1c24a8355ab968e020454a55a9a2661d8256ac04d15a9569e03f8e52ab4b028472955a39caa0ff2ad0d37b07360d12acfc711118a545683f91332a2956760249568ab3714848c8870329ad5666393839f0715565e10082050575565637a9282aa671dec1d195330b4956261af9588ab270854161527b886249eaac8c15306320bfaac7c153071546e628891b8a80b394ca028f3aab1b061490f558b8f060f42ac4c35d168d561e118827a8b7316e42e486faab0b04042425583830a56061b391caaaff017c04c557d830a4d7aabdc4f30ab155e611982e0aa631b2ca9855778be617d4271557589ee1dbaab9c5110a3635a2ab8d4dd185955be3709536aadb0d4c9e4556b831e40a41af9187239d55a62fb822aa2630e6c898556786be55960c791caaac7471c3885561816603caaafc291071955762fd8228aab7196416155598be61be22dac34506920be430585b4aaaf24ec9c253758fca4dd2aaac35f10f6209c81883450da6554e17b832eaaa3052417c554f8e421d4aaa6c4092a41552e14582daa60718849815549a71e2e62aa3c6e121f53a86750827e8e531ca49785545843e0b0a750cea1013554fe3bc87290ef254faaa1c77f27092b9e573879094071b7c501554186de0f22a9fc3a325e154f633080d108b154ee3bc953987460f2a8c4c187231154de28b8595111a21ec973553586be4ef2a99c4f725e14aa61f192a8aa6317ec37d50758b161cb483a838ca79f0d9c9e75283a506136aa97c35f242d4a0e291928294074464417856b0cc2280aa96c51f034e1c54037862104f954ae10e8332aa530d8c1b58b62aa4f0ee487a88330a7a549688c91c0aa47168c7a65521888204040e7951fa5de1212a85d50b1e7d446e1cc911b2a2f41fc8999516aa3b0b9c1df551ba1ce04a40ea5519873243d429e911ca263061c0d191510f9214f4898550fa27a1cea95ed50f1ea544f629792bca2370dac88d4c8d87320ef464688310a7a44f2a8bc3992a2b1d7c29e924aaa273cd4a88c5a31fb9543e2d19016aa1b147c1b58714aa17168c7fb51b58ee646d28e3d1c70e695426a8486e10dbe3422a84cd0d0dce356aa83c3dd098a1422a5bc0e101ce008a7fec2710862013a7c7cf8f1f9e3ff4a5b8ec2aa0b526c11b55038d6a135c13f55018d660b7aa7fcfd31fb6133c78054fd80be00ec04e531f875a4c7a6decdbd1b7614224c5c98b131e008a2dac7930b694fbe2b5910b8dc2442a4ddc9bb137e008a8edc51b0aca0f8c37391da998f0eac66341e383c2078c2a393eea9f71b7c88551e98dc247a2a04c56b07c650229e7c51f02d24f3aa7cc583226621dc29a875ea79b15949e6529d84a64a72a28c2af28a1511e1239446a7e7158c50c46e98dd24fca820c187208153de28f9210a57f147c95f52b78a2a4ada86fc51f21bd239628788e48e27147c38954dd86de5372a4dc2032935511614f9444a8af00f404c545384ae515aa0cc64d28a50c36188830ca7cf0a749f352ab8a1a4aaa95cc51f25714ad628f92b4829b13040a6540d81665032107c51f283107e60fc820e913f00cc44f54d78a42535a8a0c1eb22814f8e19493e2a99f1c9c63f516b85fa45aa8c9c56f232542fe3bc83ca8e531c1c3828729228a1daa246c4c3217d02e62ac80b9091930d6a6783328e270d7c389485390a614f461a54f583761634393857b0ab153ce22092b29fdb3fc476084531fd953c63c081ca942b53c450486df142953c637386e114d553be290857122bd53b6069891aa547240c4c789851306034495154e381f601bc0a3489d8aae1d4a221c44329c622747bc82511ccd) (q (ReplayFast.packedGroup 6 0x48545c08c0106d606140d6899f02ca1f248a895170726469c6b752158e9a4854817888920fe40dc58e5215a05e22348c2818506d658944cf9213180935a66b49529242a2e04ae28d16a42b4854a948bdf2b8a2c726b4c74d2c722e046b4818506d6533c3b895191add58e63a6963716fe58946b58bff24124862b1bc74d2c6b15e437a90490d72533a92dc5170a3e2e0289ec77124b51d360c4913d0e9a2dea89ec4af227958ce2048428a27b12dc89e563185be019e0338236ac5717d42f9915ea27b58ac3a6818916f2145c89e962fa7e62df289ec74d2c5606b40c485171896222483f818f23fa073c1c980fb16e61a7c829913d022158ae3a6818916354be637092e292f7010c0bd474d8e9a06244bd84b71abd25fe8a992168e9b12bc25b897f035a25ec28f81850312352c3a691831a16358425a8d41243e327c89e81110e5a0eb434f95c70d721daa89ec0d30cc2504c4a592f92279571e10a9310a82715bca09497f92f612dc4bf556ba28e0c9c1f754138cc2252c8b1d1c50e7525fe0c48bf492f706244bf897b095e35324bdc97f031225ec0d681850f9a222483f81cf01f622348c2888b105e158c920927f140a55ac95a8d631ab61b4c0ad806f263e051c25184f701823554b1584e092ff12bc8b1497b83122fdc1af851f189622348c2887b111241fc0c4897b12fe06142c281a3034e056c4f4926b206247fc5f986d328262fe42bb84db07261cb427b95c6ac5b066c8815163a2c625faa71c35f1e95458e1af85171896222c87e81ad111a4614444907f0ac2458a4bfc189163627a40c4897f096a2fb24bfc18916362fbc95b835f12fd458e8b194e2ac57110498c50d196e2434469f497f8ac22fbc4bf897b163606148138889111622343eb882f10f6461497254e3835a06140d394e3039d586e467915d0d29585614a82dea31f15848c752e5a5721b5436e92e4abe3017c01154098a365022903c51b240d48861dd9221038d476e0678e98a23f085414582790d6a0af20c4c3592be60622859d3df0ebd06261ac8188a11b14b40e34189a1ee06224a5c56d1295062684681892bda308a846d60706b243dc0c48c1e9297034c0e348598da63dc241dc5171896225441c888d10f622245db907f06b20e540c796192c3614a41a48715077a075436a81b300b2181412382f9211a08ba256c3ad2c1d06267a08189095a581c5928301072a0dacb06883a87eb0fd427147c1830a0e54ae5888c89d720e445e4451875a50e21ecc2f90b56084a0c4d1db03120dacb0a4189895606220c6c2e70775062625691db223e57bc47790ff11d21c641cc8301031212dc24f8b1f150657c45904189a23243f42c281ad0ade071c85981d103a61cec053802f09d606240c6885902e20f6422887c112961e1a88fc5670dbe447ab08cb17042a2c528edc4ab23b54cde06681c6a3b757b48ed8b8d096e127c2589610a3b757b425b849f0962476c7a08ab1182e4cdc60251db8ad62ca454d8b93170a06b48ed5629ab961f92268c3e309a24412b13d06501e1588e1f9906b20ca285c027550f872a0ee28a5d14b03a144ee3ed87df10ba238ca8748d388824be422b44ada276588c4698d39095a47fc69a56258a2e0e640c2951729aa575644495d5207d12b689d84ad2c47588c1ac9614a373159c8dc562391a644ec7a08beaa277234c1d9913b2c431e147ac5611960a359c99b8d74aa4f1e3ca3748d3ac42584446996071a69234eb109611095b234c69184a51a3212b42498aed2a4e34aab08d621072a57b41ac96110a2e44e46255301a6022232b0cc18f068a20a48ae90ff2c315886b0390db2bda0d8c87b8c1eac37573446288cf20fe4574b0cc5292bab14c42ca55d1910e1fd23ebc5170fad44ee86d913b094a0d8c25684932b8a2a645c19527172144ee86d836311a644eaa93c1010a360e540c78e2d03a94cde0c295d4a27757145c550db872a1b841b183b9106a21ec7b895270a6243d27b8c4e90e2134b626e90db09b5234e99b8f710ad644ec46996189a371984068913d2bfd234eb0d913b266e3dc446984b1093e346c5f58aa32be22f8a68dc56b0b0a06b468d83990e3257bc81f88e909d643f4ae8885908a2071a68dc1ad15de346c8ed8d2cac3744ec99b8f710ad612dcb0ccf4117ce145c2ca8889226657bc5f5513ba66e3d0489d960717cd44ee89d88d2ac270e1c1c6870528555746417911921d6574439b50eb8ad643aaae0c6a10d7956de79d8e5304a23c8a99bd5c11ee1482e0808441266e071a213c407084d3dc6b038f70a2771ddc0e54f719ee23d0489d51e9a4420efa8edc0cf24164d0289dc395031e12dc258849f155e300cadb8c149ee33d0460f48d3ac0e234a7a4c507263d234e4698f490dfa44ec7a0856b18322ffc5f2851b06c61b848f48f710eee307289dd61311a73d2437e817d0a22234c36f8f711df2476c429913b02ca2dac3bb8b6ea3b7234c36f95c12c35234e28891db11a634645b6836b030a277ab0bc77717d5476e6018be906c6476a7a4d6191e92585ab0fc0cf25f64fea7a4d6192c3e1bf41d983630dc23d22b0fcb971a62306cb0ec18502c606b42b69155a2aa536ab0cd6190dbe1bf4ae08f412c370ecc58c836b1e930dcc7a4561991a62fa469a8b6d02ca06b40c294db0f9643f48ea84b315d9234e28893cf0dce) (ReplayFast.packedGroup 6 0xecc0e8569b92760dcab4cc88d030e0e5cae5569782d20faab4ac42507d15a4e15a9568ad2305b47484c8b872e322c894514b872a063c0d6914a89a31a2c268568f830a030a9c9d393065d5a362b1859491870594461568b83aa22240e9497392e60dca9a9c3a726a555ce28b9572a79b143c9e654fd826653f2823c35f208d10fe261843ea5cf147c97350e986be43a2888c50f2221277e28989dea24b40b48925323a6461db298bc46d0d791c0618f86cb0e01101e2039317091d4bbe0c7903e83a70404b4585990a6214b427381d325de5612b45c59703aa2222464c34f11915a261d6931aa49f43d41dc853d249e20cab43c7192d0b0d3c8b95683855a3a9a5e6cbcd11155a06565807f195159fe024822aacfb08cc13e567ba7c656743aa5673ace63f72b3ccf7f078e3e121fad3e107ea08aab3bc727071959d638c873aa8771c9ca1d567385563e62b38c4c9098e0bfaa95c295017d492e3e4918520fe223492554d586de54aa9a9c77926a5492e813853124954a1e28c818507362864a6a8531207d0756431907f020207540e984ed250d59be0c281d4acdb1464625566b86be0d4c5b047658a2e1d92b34c36306d62d92aeac36306d62dbaa8ad4d5030a145ca8a95d4accb18ccb325667808a580ab32c62d0ba5598e1ac8395077959861b583bea72f13149cb565f85ce04ba9c9d393065556a6ad48888acbb40547e282a11fb5596e26386feacb31a1c3aa5657a0624b8c5b056558dce4b8aae2c18529b5416682c873a90871f14421483bab8a20eab29c363235d59461fb84dcac9f06e485f51ef80fe47bab25d14707de59260ad9434ac8320fc452563d88ba4d62b1bc06f29b958be95c835f2b1b18849ac546788821f4608087d0a6034c04a21532f8ac64cbca335063a0c640ba97ed3f317d94b7628b93f2a25742ec96e8022a1a31c843b8912a99af335c50250af82ca13520e8c4af03a132160c28367215d007e007801f02f1074625b81d08e9b0d7c823937483a359040e8874d16f2145cb1e962e8e9b59040e881850a3e4344b1e874d190a4bf46a58d5906be277a97ec51f2c8207443e6888d230a49fc9f98d5c990b5904868963d0e9a06140e892fc8e9b147c0c281ad03a21d34ac68a331462352c2b696351a160d9c0b1921722a21f2c642839321fa022c04881c32176034c8288110ab1b147c0c281d1018658dc9f98d0eaa1f02d407b510989ee442297ed2fd1a9635046ac809702ca321493f52fdac82074425a87cd111a461493f8d3e990b15b40d687c90f9641fc87e81cf190a070a868c1852c82074486884192b1a15b4b2488912c962244b20818503a21d34a8793b72c6a323a868c1d125fa593cb2081d1096a434297ec1d12c82543c97e964f896a350297ec7cd111a21ec3a685790a3e06140e893b71196056c97e96351a05592e64e8165253d592690f8c9ea1a343441b68c96ac8f212c44652158da64852b20c1d12c7a2fe425b91ff17e9589626d84e30a464242b0cc3f709c5563669d8c992b1a2dcaaf2d5e516820d945b055e586ce0db4647550f86ba0d7c5a0532b9e4608ec79652798056178c10851a1a23a49e41dc417f809205fa89ec3e314a53d6e16881469e7303ac98a420d8bc608320e8cf4103a135a6037827c94270abc79c41d186b207423b2c8c52c82233a0e8c4b71ad2146c2c281d10eca30841ca8b25030a545caf288c50f9214dc29e950d21ce1d7c20f93388ecb07446b487652c8e58945094765a3fe0c0428d8b29072a0614ae591a083bf221c3ff41d18e9a1dc47a587212256074479d8d690832048c884913d0c420e547ad87650d7a19a433a81df08023d8c2128e5304d209bc09d81411e5a3c8c7738ea30552511a89ec51b0e2a234441c950e8e07137438184da9f534cac41b47c190fe21141f641d1896e074489e87c1169247fc5a647c183a244f46b4851b06d21f045ce83992c911f061b48d690c52586428d8fa9115d07466b49619035a579489e87c103a232eaaf2c36b030a146c2c29517073240fc46287c9249614d438a90e72bca1f920e8cd692c320dac0c281ad0a36020c0d387c920fe0e540e847c186d606142b188af2c4a4edc44887c11929586689e964b2c315936b2183b8ac335864592564ba27a35a4ac6911b179122e644b88b8a27b0d6489e874c967f0d8c1b4836b167d59260c7937526f6323443d8349048e46c2b23d5c517d5590e28b9642ac8b063c1ca81d49913322426d5643906220dcb20d13322ba42cab1fc52f223958f6909874ca4f320cc87e91fa9ad349e46b484b31e822c7293cc36b030a35a43a684b3072a46d493c963b835a43d2b1cc6f5232149e688d8c04a36b0eb48d2d1a509ee46d28bbc6d3232135a61ac8d6922ee43dc592525b843e0aea8bbcd6922ee496c93c9375035a3082acac24528f945de1d683951e9943be1bb8f3e9ad335a4a9490ef1427571450950ef875a0dcc8774d69aa5235a43a69595111241fc8bb90372c3347fc594517786b245dab06c3b51e6945de3a69595075a222483f87270a2e0e54b0c91770a5157161b185171191565628b88af205e1654591855f0dea0fbc58f5529aa52496c44652fd8a464bf2a94d0270a6249e23e0c3010f8149e629487e524b70dacae2960ca42b15e493c51d78dea475a6b7c5792b2935a692d874d1ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e40f0485f90be1ceab94c36b22715c9e0f383c8ae4b252c29e95feaadf15bcab7571183761562857c569215d50be1b58f7129b5437646388cf11a243f486e883902c60d840e09711033d10be0ad83e1085d1f4e0bb87d2a64750bc9915361819e519c3db9360ae4706b49fd57218076026cb8fc01301e15c760ad81c0ae3715a40b281c2ae33148c270509583d642523e9c17519b110be3e9819e833310bc0ad819f03421c2c0cc57178af215628e2d1c519014f0e1c3838d037a4f0a924d249115d5c564ff8596a41706b4067920aae2749b40b846578cae57eab88c12b077d5c3e13382dc991b06141b58c8cae1b21ec76f570b8cb20af2b84c115198d575e8c295d6ae0f11bca1b57058bf60e1c18f9098ad2b176cb4a56dd83761cb41d7838c8b5b182432396dc850f428c84790810b5a0a1aafac399030a57d2b60c3b1023e1dbc2a98557091e14140f254fb8ace53eab59d671204a1b3c2ac560d99b20b2c96f544f8dce0d9c94553e7965a2e8ca278c3f27ce56163bf94cea89f1e04a2781caab031bd43c0963929de1d3c0bb85f508da557aa27c77f0e4e513aaafc4b10801513e5d18b2d030e0ecc0c0857918fe1d4461986d302c656029f4c27f04fa086c118912aa27344e43e653e798664e6e28c87cd111a486e8c29040a22304940d04fe382b646427cac207040a0e427c3c581031e4b8c462886310ee14ccac24f7d9d2e04947254c83a1160372585c203040a0b72295c1872082058c3e487cb10ee43f429b852b03892c2658493e927ce3ee2584cf811f2a0a847be4b07a0361c2c8084b0196023c1a182cb07060a0c3c7c34b079f120c247f14b01a4723fd257ac0232176557a574c3e322212b6633a939a869f0d3c87b4acb8ad2486a55cc26b29312aae2f182af289d1d9e3ce91b68eaf1c842ba96a30ea61d5c37692470ecd2a5628c913e8c072aac54a89730c062aac57483671fed2aaeb068af5073e583457a8603079a180c555938b16152aae54a960d15ea2b2c58381eb15720614555860307360d7c92087e50fd621ec41388f1068a4a5c17b8b09237e320a565ca950c062aac3e6888d10f6461456c8acb2d663f7256cd60d15ea180c38dc39f1439180eb068af50e36180c54a835f030e232c5554603ac1a2bd43bf960d15ea2c24301871b8f062c1a301ca9515b22aac3e6888d10f64ae4310851f030e0d7c8c281a7140a1b4cb068af502c62ba4253963d15f9031e2b7853d0a6a1c6c0e38877018e180c02b928095b32aac3e6888d10f64614445911921fa22245db8a050da615bc0b18b012e0a2b6433096c112955c1628f818706be069c03792b90c42583457a8ae902b6537456588db2d660bdc1979703878e3cd2b7bc0d30cc23b2a39ec45910be1cf299ac6fd26695836b068aab160e22bcb7b8b0b09d62252b78c1bb2de15bdeb7b97032c1a2c1c28b8595111241fc5559037247e2ae2b81d60d160e158c55557018a2e44fab7fc8892dfb44cc89456f796125bdc58596fb8e325be61ac9172adef58341d981f72dee46b455c56f7ac1a0ecc0e681f503115bd60d6894aac1b58342558b00ac1b5bd4584877d089e5ba4b0656f5952a5bccaf68b0aade71c64b7556f18756414205cc0b90edd5bbe1b08163072e4682b76c3ab07154a6e0c3929aadd70d5c8b9537fa6fe1dbab74c77d0aea19f4a745169929645a43ea56e7a1fa252ab40c5192081583656c8b01155603d40698ed0ab5702cc9d653018a2a1024980559b8ae241acacd55779e9a583479f54a985da204c3c794728b5316a42d894a9042552feabb84e309b611e4291931496ff1314263854d0a9e52fa57ecb7f2d02020c03e8afc96ff56ac5bf547b8c8251eab72c43107f90f6640287f1103a0f62035c06b046e01a428456e3873e50e2058c0ef01620772b70c013001602727f3cf191e6a08ec7924f059e0a3bf47cb830b1f0d3c167f38f0506123c3a7f3c313060e3f9a421cf3b1dce049c75146cd806e210a363c6c70d9a0cc221dc43b014152b601694ad010d5b7e3ff880b2dbb08bc0028288adb7155c0f2515786ae455ab6cc5ef0c7546de28e91b6ab4b048c03f95a4a7f30e949fc56d787521dd2a33c86320fe06b4a3348d38ada4644a77815b07c2234c0e0484382e2210c1f6416f829205bab6acf991e220c1c7f456d39d0a109480556d1882610f2b67c32120495b361cf83c8a67b144499e56cb8aba157c2b18c08ad9301ac11b861308795b1e0c796bcad8b063c95356c3840a081c85c54ada95a07e222dc51708b55b0629e873aad7f428411485f108795af628b92a6ad775a7c4ffc9ff025d5ae68809190a7eb0ebc0dd92f1209a141c9fa56b7807e17c411443cf874a0f3ab4bc053004e04940434f218bb622641f4883f0ff108462f487ef107e5a5c1084f1b9e423c6a83ac3af03761cb42c59074ad6b02e49bf56b3a572097c95a41998a3a13b40cc842cac47148cb1156b19fce3e5c1818ff4ad5f145c2cc46e986c21ba2b56c6df2b3d5aae28f836b0e2145de0ad9176ad531dec0e556a7864a5572b41c253289d50c67bf8f8d048e3dd2790cf2128620aa47654f21855e0aac75c4f1b9f2a5a0ca184ef39e423bcc2678f1aa68b18749a256a5873e0dcab51c7210aea1dcc3a856a18d2e1af23e8c86320fe1f42b4fc55f0b2d05460a88178ad3b) (q (ReplayFast.packedGroup 6 0x2d741ab915a88b75c2403b4445830e4ae493e92b480ef2d742928cfd0a3215fc56e818713e627c41af8d1119c61d9c67c90e90a4633b42af902923122224445845b24ce1f5c0ad882f00ee01c436984e107c22f64067936902ba115c29984450f3221da3b3cb5d0a4a33f41af818727722f62292c30115ba4edc0888b5d06be2f6429288eb0a3e061c66e95172a6612c443c876719c554ce2c095bcaa2f14d48939516a79f0f849b4452596ba0d7c0c39185236e267c6718cf90a4a15c48234cdda79e3372a8bcd0128431ddc9fa53cf881256f29dbcb5d06be061c0f58757243e16843c181b91e95416e067969f20b60702987cf41022147be1ac8714a33f310467e81d3233e340439691ef26a607ca8f7c72d26a607428cfd28716b9074e0e98d0116ba31048cf928719f9467e0e98d0116ba31049db874d8a4215c4249c1850e99074eaf681d30222124c1d18add16ba31040c28cfd03e247bc67c902f111a4614a7b964f0b41124e5ae8c41030a124c8cf8cfc89272b740c28bd902c6124c66e41d395ba2d7462083b303a64c3c0f78756a61f0dac0c295ed236e3404a8b87c8a3df2b746208b5d261e04441b581d30eae4c34ade41d38222061456e836b0a3e33f48f781d2a61f2b7462090f119fa2d7428f8185261e1664446918517b253dc90c85a1072606e41e453b7988257b49db8d0083a70e540e953b799f22d741cd835f28422f62987cb5d030a467e0618bd899e7063c9bd8348892706b428e919f261e1f2c67990fd09265d5a9d7c0f5275d46ce9db8bd883a706140e9907f268e2f620e9cadd19c6222466e8cfd03a65cea66ec4b119c5278e42b84588eaf12c48d987770396337c2558cdd16a6278c4f2953302222f3cbac93cf19c61d5c66051b38962339425584b119ba2d4ca998111179e5d7425b877d23662b5abaed6f319c55d6e08f8cc6adfb59d4b7e88d6aeb30dac8ee4dd38dc61b5c6e95533896254cababd1d519d954ce5a9953315ae2f3c255878323663372a99c7832a6630dc9cc85a50a8e508aa99cbcf035a54cc2ba857119c643cc66f5533aeae54cc6725757979e06b41cf83cd0f02460c67153e783d64f9c62052698ad2147493484d29c5b38b4425853726bd5d560f79753876606028cfc51d233d57d620495f4a8bf517c5ec530d820210240c2930d236d5d4650b93e0a34b12c461b5043893e2f4c2588bcf15422c5c03f923f162e2a841d981ef17464694080839320854d160678ec0a14f429c9a2574f86ae488a39fc1ad0e7d5d3692097410fc55b3e36596cea2a7454c0d052f5807a4bd2ba5c0af20415d265e783e317a15d1e8a9899ead2b00b4b4a5745830e0d5caeb91b6ae873eac1298fa0ae8343f49fd573f8a3248460c39210ae7b0c941ba530987524d4c051855726112ba60408ae8ae77126c6794ae98aca2ba2b94c41113fa1d3a9f3c3b3030207ac9f348c38ad2230a905c56d241556f624f8cf2a3c706b40c291e2a7eb4fd4b6e54b58da6488aa2fcb5d188254f467c5227a44e072a643c5790e42321aa2ec45d0782072a8f4c7a301094406237927a88cf011c23350818c0a42027b5c6011ed54206315945d21013e2e1268f8aa19316ec812508d9e620a8479a4f8b8c0a10942f08f6ba8be22626bac03721910186030809884230524a5a4089914a22a410887a50111359e020934899df33bc06880d3150533be54880cd163d33567b58cd51ec9296679a8e9b053e3cc22e4c5c90d11295e14d80f48fa3106404d442f885e572a3dcc0c7181d04be08081ad019a0b9c09787b70f721f4487e908c818f5cfc67783b3171a295c52c8393181e031c6c0815b02c605946928d7b0dea15e426d84f91f1533be5c68a571afe303c582c8af111a461428f915694af295c25b8b0494af359c67780c71b022e346078a5706d60b9c06691e90381359e06396f11b01296652c8b051ace12dc6bf4d67971a5ca46074a59981e2e341d98d671afe29644574d67971a303c28f836b018e360452b8a5b877220d48c2915694af0594b9d442f830e56f2063cc0f0e660ecc5c6836b23ba35ec21780c71afd10be5c6851f06d612dc258849f160a359c6ba807f0812295c3699191085e53ba52bd2bf1719121e38b9100818f353c607836b2272353c6078d81072a31b40dd83930ac6163c2bf8a5714b62e343e685191112222c446889521fa446443d91851072061c8ab8357034e267c0ad816102ba0efc6bd8e7509f21e148238a052572583c36986d50dba33bc27080c70e761964155848714b22c12243d709096a42440a18486a4e3421c2704a59a4e235ec52c8d111acd49c6446918524fe303a52cc123111a21ec6a7858f03ee49c452c973d18d92966291888d230a147c52e8a5922ae056c270916f198e0fcc08c9298a0e341c4ae6573f9e8231b2b9ecf41181d5cee6bd815b02c658e46925739830e411a9a5d34b03f15cde29180a0a74701dc9d1572dae5a4f3250dc04d143540063bf9000aa7b0e541ab94208913102424450b3888254f2296c5170a5a4acc43187e9111223b4859452d8a2e14e4296937ca4c3144436f9260ae6b47ec3af536fa6de165a9f8c56f27e15cce2b180cd05ce5c52269c16509a55cc60f981d0ae5f0e6490c55a9ab521f32b96c86b10c64412b95c115021a41948358146817346a41d7872d0a0e) (ReplayFast.packedGroup 6 0x8490284dca5531de49845291a416247a93ec98f0c06291403f93609def059477b526f92a61b7c4ae526794e61b7c54052318dbe2922914c5450edd41c683883bea43b21ecae65205a40a457a89ed13d14d148361ed80110042535ca7792058dea05e2900c4410ada252c06992faa2ef3f1c7ee82a1202d2d46a6b93e329dd29962c781f294c71b4c95f4a61819a483252fc50d255129364ae807f14910c1618296b0944f2d449a349e7944a07b448d49cba9d653924d8d06f2c65261e9b58f68929f29844d8894f1396289c1b58a4d14ca279c3968a430aea15c44c38a6323ba297a530c94f0a3e272c513836b13ce261c1ca9177283d29364f3894f1396289c53087c9149a26c4ae29177130d29365268a6313ce15d48e14a6193ce2934531857514c226c48e1c7271485298683f894f1396289c0c28399268e261a526c94f13965bcc51349e7929e272c5138a610a32279c5328a4d2366298a526c9e714ca253c4e58a2714c214644c387cd2e5e22344d891850e4e290c2bc8a5f140305948ab49e794c2253c4f38987030e28024f3c94f14c214644e58a2714c6312c445911921fa470c1b5898723ba297c3968a430aee2934b9289e6a38729844e58a271362470c8f1c1f30311470e4a78185130e28064a789cb144e0dac1ed93b90186232c52f8a0102b615e494849e7895a279a8d9c397227d290e2c681bb272d272e4e58a63148628048d985750af229844c3906314bd46ce4a789cb14c6290c8d98a6114020f6c0088021130e05e42b18c412a6e49bc52f51b38e4e0f6c00885cd004216f43c0875102f2535c37f4a439396298c393894f06be290c52f91b323c61b4c9008a610b0e4e5c4c381bb238626c2900d1b323c61b4c5218a5f26f2253a8d9ca4314be253c0c3835f1396298c2ba91b2a3c7290c52f894f030e0d7c4e58a6322f61e048d9ca612772261a521c94f030e0d7c4e58a6307b615e437a84e3130e53bc0ad88cb14c1272e4a7835f240a22348c2887b2366298428b91e314be480436986e11402253c90e85231486233495c89cb0c4206e49ac521d87b6253c270815b030e473a902c987236622bc5305201a36629848f8c5170e21478e4c391b314c2145cb4691d5ae1a22328d9c987129e45dc1ed835f030e46cca1a94eea367253c0c3835f2326297a8cfc2732d6d45de1ed815b02ca535c52f515ba1fa5c8a884c54f0a921422881c51523e1425679d82471e59411e36f873e93ff27fc2ca489d8a8e22727fcc7271ff1410e1b392eca043147c1b391e292ff25fc0e04ff9a37e1d4a7bbc57922bd3d2e0a180f49e935b9c445466d8cf219b2785c88710153ace80584531da11c062fd87009d4b0b2c1e54e3784de5a9a4f1c641288914fe2c084410a7e278a717c32320420aea680c1271c6d33f675b8ea5053a3aca67cc40907c61104b1992310909337e0c3835f239e461c2cb4ccba43a4802662c51b24ad2d760fd8609213d2b7672d82451eed1bce1028203022a0e9416c4699896e031a328c1e92e11031e4ef80771996031c1d5920489d71b4c8be40c78e4e2d743be81eb022215d42c380c709d6130c2908699299e19445a78b5f072e2b72275c0c70efa07ac088835916b2337c2758373169e05f466244eb96b2144439385750b0e45f436986f30e22194446884eb16bd337e08884fd01462d7c1cb83ab1c5d031e5ae877d03d604441ac8187018e45f43699225257e01fc2588cde818f061c3938b5d0efa07ac08883590aea161c26185210d32411ca67883506e6194445e80c68ca306ec9cb83af01461dac7ca865113892d763be81eb02220d645448b5d27ea2b7a5aec39716ba2b4ca67917d296a180a673c187072e10bc45e4ccb80ee277c0e68ccb02224f9c671d399212933761cb8187236e53e43e44ccb962e147c0c384b120862f3c5ed8ce3072e1f249cf94f8998b05b47854cc383064b224efc07719ba277c67c83b3030214840f6857519862a2424993b115bd330e0f68ccb19fa06b40c784b10956127c6738cc1198655346624ce78aea07b40c78ccb19fa12c41d981810a4212ac24f8ce7035a2d5c5aa954d16a533f658b8bcb06a212c424f8bcf261a2f4a673c1ad031e058c82387e50fb24d7c8ea8ce699f3277c67c930f162d33e6088807713be1df49138cf922362f6ca9e8cfa99f333e403b442f906a0d6421749df99ba277c9f381ee93bf469403b8cdd03da277a67cc77d0aea442491449df965a04443be8357030e2e8c9138c3d13be44b461c4ced88ba168266eccdd00ed338e58b8e9d154133763be8f58818f1df425593af018d332e0f795812ea931060b18569289d2f661b591a096bb058c4f94add86c640e488e88330a7a43f49fd84ab16a908f611e8fcc93e70d8c8d049f18a3e149690b91770e21074e0b1910280ef27c44f9807718822d740c381d30eae07441af921f0b42149422e87831e9514964f980771882074c0e88b5d0a4215c4b54852493e701dc6208b5d030e074c4f881ed02222f64a2f90370a4215c482387e493e301dc8cf41d380ee074a292c4931a0101de5ae807719960d442928cfd13e20dcca8549f196ba149467e818700ee332c96c8cf90f3307ac878452596ba01dc6658351030e46ca22dc3ab1ff101de5ec807708b6079c08881e919fa14946808767875e06ec7a48e748a4b))) (q (ReplayFast.packedGroup 6 0x24dc49792c909f230d48f38f1b24ce15148df94c3063e1382933d15f065213728f3c3db0b9616f4344857722be137435c8327079527961ed8011003a0a2c9eb838713ca272415e82bb0cfe03c2497d105090e004443e81e7074206ec00e80ef126e24bc1ed89e527ae0e1c4e493e493cb0f6c00885cd004256bc17f8179072215142714937926e2794688890893930c7418f84e2925f441443e81e7090e00442e680210b7a0b1c8f383c7120e06e41b795af05fe08ac9ec49078022005c04d85c50b7a18ec1138443139224bc6888906a3cf21f40eb910503ce0e84243858d07b6004401083cb23ce290c39683852a0e49ac93395af02f2138a935c011002e026c35d827ca4cf00442de82271996136419551e78b1e15dc25c487d87420f6c8cd84f910fa441461a923109c2457c8df8319079121f61d084bf090e21f40088017013617142de91e70792117411b863b13b2110c18b9439044d27664e8892f26b627628f3c9732d99121e0dd9423090d25a652886df14a91b162e6802123cd121e24383a10376173401086c512d2479e50a8ffb8e4e4e624b4d1050a4630d2362c6c5090e1b4c28b83db12d2148c270915f02b6156c2ca888d230a479a4b4c6c5090e0044010801d002e499c4c5851712061664446918507b6157436f899706be41dc94d8969099e11743bf8ffaa4cf1b143e6888d230a27ac93f860293d71f34446918510f6158c008801d24fe0d7c83b92b9256a2744310806f08ba53744f58e9381de033476046c5890e253c00883df098a008400e88fd0d8a254c36f902f12ba222ca7a882f129a03c40bd892726d2033c267877f1d251b1636983db0a460fbc270892726122532243c3a10a2e253c1ed893f0a461b144938563097e23f42cc888b105e446424389372c1e499c8af4487a20a257485984871299499ea1c960f2d9e1372918c3db004248c426e9255864e0f22918d1bf21a60f22362c5230a2e0f6c91886c509b948c60ad95348d8b156c3624c3587b6004401081792b5e138249fc93f26f2280e502898e927f249c42985632461214e1ef84c5140653d44ae85cd0b7a1be4493856312a60044010817b0766145c00e81e7205e214c47e888d127e21ec90787d7125e0d3461a8215030203bc0668ece9407249c2b189530a2e253c008801d129a27ec445888d10f648c40f380f111fa033c9b18659124e254c83091f5127e158c1d98517241e1f5c497834d2b260604501954312b948c61d087d7069a0f2290ec16524ed479e28b929a979b2f3429551c389c6056c94d505fa43a22325e6c9b5179a417c51f8947220a28e40dd85170b1e0f6c4c087cd2e0222341c9887b230a39d427c89aca0bf163c4da8bcd0376417c4cd88af112a20e44b0836b07720e4c8e184f91ce9470e4cd88af12c222348c2887b0a2e0f6c4d6505f979a44144da905f0a46470c4448695115e265a8e1d1330b1a541c0c19129132e257445780c32d31417e5e6910520be2924b798948a20b15e48e1505f929e50fc44484090a2e163c0dd83ab1cea060c1cb94f8979b417c5e68a430e2e470cb7c8a2f272a28e282fcbcd14861c5c8e189b51502499c6124efb8e324e525e6cbcd09f206ec2c78de3875639d25e6c9b50a2e2f346f18a7314ba27ec4469185133649fc4b04de3979a145c0088021003a005c6f18efb130a262c4fd888d10f65954b4c89269df70d0c6f1c517144a260451789fb111a461493f8946979b156c4da894f07be1314a7a84a71382378c5178a39179a288a6f1c5170b1a1604b7d899714d6292445784bb0812222443b81832a0d2f36a2186df1799270651f8a731502266cbac8960937f48c452249b58b1e1d9a4d6d03120be4a6a4d3c5071ce92676522898324fe2522472c359072e5932295c8e5136e253c496852b137e25942b085170b2a223443d90310da649ac4da818706be0f6c465815b09c626742bb89ae933b158428b85951116418446c89b522322224899886307b6138427184f70a4626b4882868b133a5a244e0499d8e324a5c9f883932c1e2692295c99d0efe26ac4968771138226dcb578011004225940f9852b135a4b644da817b02ca3bd2295c965125a145c2c084090a565a624cec92d002200844b2899d135a4b644da817b02ca3bec25a81f0933b24b44db89650f9a22348c2887b1112158c28b8581112226744d381f31bc611124d3c71b2d02269a472c8e5137e50cc0d589650e4e15d44a784ab0efa579c4d78753134a196490048e591ca26ac1ed801100424954a6b94ef12ca05e4369892d064e147c1b58ff723ce1ddc4e051e7a3ce320292ac8e513560d644da896524aa57b44e048e591ca26d4981920d137d4c0e47289b507b653bca6b85cd0b7a1ccc37d92a5864e4d72472c4ab12ca253c4d788e526064a94b9648e591ca4c0e25889ac91cb102434584410ad21e0c47292a582ca24b2472d2a526062392a19c58707be13142ba94e69d0f0d5c74391569caf097412b8e56a7cf157c2209432a76f22543de812ca75f07dc663539f872e1d829ccc2ff07154e5e2a285472781121e1ed857722be121c521536b875a1cb42c583df098a583c2ac535986ae4ee29abc5150abe28629a3c4cf1e194c3e9ab8386a61b0bdc1a3530982b6416a97dd031124d4bb636f8a68941b056c50652d98a4648162bc83db0022) (q (ReplayFast.packedGroup 6 0x222483f81cd14ca07440c489472afa24521e9c1d9090e171406483d30a5628e44ae851f06d606b41ed83952a7a4544aef8a6a8a57076424385c501920f4c1ed852b128e1674a6b94ef02b61b4cab3459d928e411c517452b83b23d042e243d3839a478c51940c983b2121c2e2859d0cb606b49c7852b019229e48c18a7c8193061428f84cb07b60f4c45780c31112222c446882f10f646149f98a8111ee28141af92b9135a54bc36986dd0daa148c0ad8a4b09c6188c2bb80c914b914ae29589548cb71cfc32d895523fe4e3c4b0473fa4de1bec457888d230a49fc8ff938f14e51bee9768a788cb71cfc5018a688b3b173424385bd0b3a1bec1ed86f9254a535a2cec4b103b21714243894f07b653bc008802102f616744a489bf148a05948978ef903da245a2cec3db29de167432d84ab12d1196e1d9865b095600441ed94ef004205ec4a68165225e279c77c465b87b653bc2558a508b3b0f6ca77820f0b3a196c00883db29de00840bd83e3267e3d8478980cf03da059447e459d889e0044010817b07b6196c36f83e30b3a25740f68ef68cb7254c25b927c8b8b121c1ed89970fd6264c2e286d30dbe53bc4c745c58b8a21844c184870cb61fac4c9898507b600442e68021003a16f400b88bf03da0e7c47a94ef1ec20f8c4c548f58df21bec92a94d6917f253c43089830812076449381850a3e07342c08011003a005c09089030136040403f92c11b2e212a430c7eb0962264a3f5c9270cb6261424381d90fd6218425a898290c3061428b899713f622348c2887b111620bc44488f507a64adc4f4835f25ca40c23f5c58f0cb626140ec81cd129e0f6c008801d002e048448181f101e204047738e8b1dc6114c35c8ee48cb7121c4cb84ab13261a544469185124e145c1ed865b0da61b7c4c785772385196e24389970956264c34a888d10f64bea2e2c9810b8a121c0ec89971326196c4cd95ef11d60d643f5465b83b2121c2e289930cb625c41ac87eb0fca14a40d5936a8fd7265c43d91851dbe263c4f889268cb7265c2c383df098a5bec4cd872d031e0e541ac918121ea26140d585730ab1171624381d9130220ec4cb4487890e1fac2e2872703b2196c3bf88bf10c227ba45fc1d90b8a1fac243865b276222fc8ff89f4917f1dfc39388618cfa22749e0465b9466484c8ff8a3e890f1fac2e281d9039a253c00e80170536121c09088611396196c9488a528cb7248c0d685170ac6196a430c861130250ec4c24861890e0a6c008801d089e03cc4c0877f120604040688e8e890f21844c093b1090d2186257886114a628949d891ff14b921860d680d310c24b64308891f002200840bd829b29d629a44aa81651d2121860e688610efe5cc2430c0d3035a12bc43085792ae6246c48f8a69227a22fc497c16512a9247e7a489fa9237034c52394e114892186069856d08821c9c3a9865908b221843ef894a8fd712dc0ec81cd0e665ba44ef84b109561c9c3be8575129e007400b81210fd645ec3a9920d0da6196495147ebadd253ac0e6873313be12ac3be89230fd6040474747eb8efa15d48bd920d11fa1b4c9fe86028b8b1ccc0ec81cd129e1714a1984ab03561fac48f96e913be04bc8b4891a92470334a76491f896e17123f5c4b1095626144c187eb096e240a3f5c409286606ac0c795208b8b076490985c523fe145c883899a8b8b29f44c9903707321f8c83f87eb21fa20c447890390ec2284434585c5095e19ec4e5891f2b8e582c4ea45c5932606b41d98011003a171400b8a53129627bc33e828b2b8e425c11b80f105ba04d40e84907896a18ea243c48713251b1622092328a5747fc4b04487a3fe266a0ecc48703b214ac362899312aa4414534816507be1314a7a8a530a3e4a6c3e590fd2de2537c4f746c583b2121c4c9895514f21b149638a688d8b0764243852b0d8a241c24381d912aa0d7c4c9852b07b6004400e83a1233612fc27c891f186a48c4270915f0aee46fc52980f10632476a483c48703b225540c38a791326241c8ef8a10920f14ac24381d90d8a079c48f83a112aa0d7c4c981bb0022007448389e51d2627ba483c48703b214ac36281e70602247c1d081bb078e06e47ee89e513aa0b944f746c592aa29e451996f30ece29f22cec95d1246265c5358a551492293420483e324d1076625b894f0a561b140ec859d095612c4a0b887d8022005c04d801d01e2251c5128981122a444c511459d8a5606eca19859d0766253c36281d903060eacb8489068b3b14ac3628507075e574a0ecc507030606eca1981e903d6076443e89070e5a4bc42ce8a42920f241c4ae96fb12c1241e1ed836b120e24bc42989c0925f5a1c1cb91292b9623aa483c011002e248c54083970962026c6d28a4890fb07ac0dd943307b6251c51c898106be464c5178853a9ae5924a7746c5abda14ac2c695070b3e45bc29544878a56121c5e64527830e21da243c48710fa079c293892f0022005c04d83a1037617142de89370d8a28741e582370c76241cb78943913b20c5c221452790fa145c4a7848703ce16644469185111224bc2c785270b1a16041e388532a762674a838409030621dc25d89530c0627ac4c74937925e24fa429c3a1037617340108ffb125e21f450a885326f228244c7956f14d524be882887d03ce0e840dd848707b6004400e89e501de) (ReplayFast.packedGroup 6 0x11743d987af0222041c87b90c28bcf02fc6fb82cd0bce0c5c05f8df70592382470b833d1be5179e2d48e0c8bcb0b246f945a9817e37dc16480bf1bee0b342d445b19b7e08f470d45ab848609746fa45a99be60ce470b423d824e511a109c2a91bcd02fe05f8207042608f430c85b1069a179419985a9053e0c046f385ab1c39179610985b10bca02fa11ec5b1017e084c11e85e5863e1ac42f2423d818216c41a68213053e0a0415d86b104f208f42d045ab8b5643544f145e59c461c2c70d45b1817e16c470683171bcd16c6109829f05020c042a8854f112620143f8945904760e341698df2880700c40178dc4817f02fc7044213817e382410985e7063e0c5c14f80a90502130c6f98e211c46383412185b10702386c6d185e508063862109cde70bce084c11d8df284270c0414f80a9042651622f3cdcd017e0a7c0548301005e382431e8317063638846f38e2328f2179ca48463d817e3824180863d0ce60a7c0548e211c1a379ca3c90d50b5519ce18f8e228c7b080c14084c7098a130c2d885b31c36184c13385f10bca2dfc2e98e1915aa19cc84345b38da60cca2d8c70b1c1916a626384c526e50be61238dec817f0a7c05480bf05f2379c70683251b9a201c71143d9903a084217cc29f01520c0401882f90292373217cc5a907b20a22109cd4f0fd902fe14f80a9050207f406083010aa2153426284c90426353c3f685ab1b3200bc0a4863d05f216cc2d88337066a0a24402878d00a237cc101861905aa08dc05f82d30046086c6f54d9984260cdc19a8dc705a6373a6a7d08f0505084e1098e20900f084431ec793100e0a0a109c29f015251e4402908f101e0d646cc82131b9916ae018824f0415084e40e87f1053e02a40fe8301005e052417c8337066a16ac2d982130f1a01446a782390c79353e85b8d4f1b7237941688dea9b330a7c0549479211e203c1ac8e1b04ba0bb26a7c63d04ce37ca31ed4991be5179674583e1018217c46fb854d0986150414f8d9b08fa179431e8da708a6353c1138ce90092133c6cc4d4f81820afa31ec0c11bee0a7c15f80c10a820f842a6847d0986089c2d0804904b6372c6a78e108bcb366c6fb829f1d1600cc0548da302561794708845313c6424c06c45e59bee3a2c10a8da3053e130c2f284cf03362d622f2cdf70be2099c6d182390bca00cc1ea8201098e13146ce860d0ba618f46f9812b053e02a402a9445289220143d18d9f86ae02126cdcdf7053e3a2c2f283d5015208042618c7d1d2608e413382151b4236742678b590336366c1ab81809b3b099c11c8df7053e02a4710864728f2202c74a8d991b3a0c745ae86c11b3d3a5614f80a9070237ca6d0cda11c260e046f84e939c1a3a2c6fb8e95053e3ad474985a09d6b096c6d14e95899e056c2618e0d1b462cfc12d8b469d171adc7454e938152080463e829b0bca0f540fe84c7098a3734710831d0c8e382414486c1100a226c2ff866c9d1752c414d8df71d1638346e6831d1c12523c19b8df29d17387426780a9113e20f4847948a9ccf00fc13780989cc7211445988a90b4e18aa71bcad5094e1f1a70fd6410c55369609c957e82ff130c264817e9b2f177412086050c5535d620c80a098fb183463e4d4f899e114c6744a45884a291267ec3ab0721338e09582ee98fb131c26285eb26e130d60298129010d05ee26184c9007a05ea5e6c03b098a132405795f0967f37340cd8da2960313c4abd4a658c1251cc52fc1df0d2504263fe87b502110a9e1538a5f1d960a8475a4a5f854e0ab414f8fc0854f3f5c75c82a71f71207e3dc8d4e861f21ec466430d96020c3477e830f1e1d0e06323947d103e0a221bfc38106fd29760a9817a854733f41518f7f053e3dea151c2a905463eda52ac1bb26cd29362b08517226a4b3a525c6df2c09292621283ea948f175c30088ab25a218aa522c02d1e4123d601c88f49487009ca414a3f8a1a4872513c51f253528562b590b2942307345324a098abe41da269c51309a5280e290959a93eb0aa4b4149238abe297a2f4c5e9124527c6150947a878707ac671430b87865172108c30b042127ae09b970693cf144c857443b84ea10ea4f2c5e51ae90626399818893bf00fc71b4655857231f205ec0bd0ca9276625180c89397125406445b589da16d24e0c1872aa92676ae69656800f0f54003498f8a3246224b8c2751ff90fd62bb83f492d3063cad0494f8a2259524a6cb3f2bc925262ba95e6927f15c4aee49378af256fa491c03907d9237e2b18a268a7315b446f853b0a72458c9fd48df8ada033c22c961f10ba14f446f873a923f033c2b590fd22324fec0e0853d02b65ae248dc1ad266d23f601d932491ef00ec0598e1e91eb17a494281f8917f012419182229143178c811486185560ab474a42578aee5942125c24b04ae228412e825b1ccd095e1258e631f42097c7d5424b8496095c12282471ced095e1258e6b049a3f32125c24304960924737423d84ae08f4a18824304963e0a12bc8612e86093c12b8fa490c33dd47b9825d1ef108f611d824104791fae102800b003a02dc3f047638bc6515239fd0c71555196e8d485c58a0e459a295c7712741140e35396c0890f0ec4353811f26465b043b1937e87a7140c94a41d98e421dc43b540c98b8a0f4c0ec894f090e0324295459d85c64922295c1ad115e)))) (q (q (ReplayFast.packedGroup 6 0x45c4363921d046a174a8f3c72723cd4876a8290bb2999486e4b99384a41b08143bf89db299e174c1cf9415270a46041198374a3c718bc2e946d18e4e0c9c18c91e28d8f1c9c17e86ed0d8e1b428f3c325062e478e8df8750a3b715e4a7451c388ba18ea8e0c6970d7946a67c48fbb053a3f2a4edc5790e461bac3a845e7840e179c4ed51898eca1c428b8c143028a12d48b846978d42032434b5181827a0b828b8d5a3009d45be33e9310a2d306b40c297472e35380e00d8e02a2c73f6c767829f1f8945563179244a27b0a7c76851358032003407b512f89865c5a889d5b70b41441e9958f3a9d3f058c28f941e9d2f33643f04a13807603da430ca1310c23c741548e9e94273c5c5098e96a20b286c1fa40b1807623f40584dcb9b96070286ac57924a25d447bb50cf8af2138a859d75122bd42bea8a8b18a08f19ec07a4ffd801a055c8674ffb803200340774dfb855a37ea7e6c5fb0c6d3f0601f822292ff0d9c0b1851f12fd3ee62db92c29f5736ec0a893f68e0f0c944fe46a58d4a1c1cb444fa58da645c22c4c015001a026208dc11b0b113e861c3942507193e362bd96589f0723843ee81c09ef7145c9714f79860206e40504f758e4e44aa7b9cf7304aa096c7c14f739f9a09447c647fb8bbe1fea3fec35324ad1e4e502835f2572057495a80530f221e543c987fd0423084444c83469c2b0d7c70a84449ec34edc8174f4991165a7a790c56f22a93c4e39683909df3159c38c836b24a527068c289c102b6289a52ec17d14ba0cb21aac3551d253bde27e96b49dcf15bc9494ee5a9de435c8c84ee3a0ba4f3275ac51d10a24614983842894ab0ebc52a4e958bc200cc1f44e9386be0d645a04e8b8bba096481147f7849a009c3fb4e13854204a44f88e0fa69e0bba42fc53b0a7a217c22c4df58dee136a6f7c50b1a5a18426f6c3532b6137ae29085009bcb080c10282da9b97372c3ec4dd586be3fda6e7d69b2a71372e8c28a269b8f00e49444dc580124bca0b6c16d02c62dda6ddc00b258936e628b86e12c364b8a6cec779280d05a60b48bf29b3313e42804cb186ce05a43738f08995358ac35e85ef0bda457a565c5131596486c3ec4a4786ce473a44fd5091e1d224e44488ae8e1b0dac5b6468583e63d62339c6e12382237443d92e68c7b148469645e7803e5b522d8c2d51f6916a63708ff4898b0aec9f280768807086415d82bd0d0a03c217cc3ab19b5084e0be9342817f389c35c82f9098a16a405f8e1d0806084c2a8c4531c31100e2618213089e1542109d4510c7e38820ffc12b01bd02fe70e82f9042607fc06082c30602100c262820b0fde20443fa879b0b5202fc6fb863d0602178c2d084c31c42386c6df863f1a9e4a74a288e190832113c1ff938c8aa317bcb72454d88660ffa262c1ff1bcd084e0ff821285330164ae141ff91260be42d480bf1bee15442a784c309f613f4278829903fe0a6c6d090871b9a386c2fb878d1c32089c30f803f1b465b441628425071632a4267867283ff0a6417c80bf1bee168415a8e1d017e37dc17c82990b420ad444985a903fe1af46ed83c706ed07fe17c82990b42088444981ff0986131c26241ff83fe3832266c55d0fad07fe2a0854f017e37dc17c82990b420ad43aa831f0e6616a444980c10a9a130c7108dcd1c36382452388ab0e1a07fc20c88b10f8e422423e8e19113e0f5422984cd21561b0c4a490012b7632c464c87b9076a4df2262c6f91b310a666ce821b05f216a405f8df7040a13142648299016e008c02f84c31c6e179a14ccd9d1b42086c10e889305f216a405f8df7040a131c26284c909f613f427f85b11b723834131861f00da174c14c80229b7309941378e131b76383c6f886011b4f049c84d45b1869a36746d08215112602fc6fb84c306b204440c083c91b4e09942d88df29b4f0b1413e4da1855a38726cec21d112616a405f8df7098e130c27d84fd0f1a187c1318d9d0df21d147134d9d9126366670d8e0d0e16388a449c0c10a821adc2a6889308fa0be42618d9d04e652c414d8e1d1b9a38642298d99195e05945a24d9d8d6e224c17c85a90bcd366e2f08d4e9b332efc10a8bd08bcf38746d18dcd1c423864156812b004e17842298d4f116222cc84487a30f5e227c06c80df000a059404242f9817e37dc11c85e7048a366c17c82b51b310be66cd85e704760be435a8dee9b37179c11d8de70bce091c12181fb0b5237347068e1d1c42386c18b83250c7e18244498e091c46386436085df099e0f5443f8845113d36666ea8da28bcf179c6f94d4f8c7e114c33345e78bce353c3098de704a6386a6a7c5e7047208dc0318de704a2368a2f3c2390bce52346d18d4f017e37dc2f3878d1b9a096c12f802f1c3a388c7068e1b062e0b1c4498e091b7e38640ff8149014e014c1ea84cf0f0e20f444f4d4f864a368c12d8e0c9127130c21887c68f1b081426384c50c9a17dc2e945e78c26179c12f8e1a8bcf368c2db8239017e37dc10284c5099200fc03194a1044d16a605f8df7059e16a217cc23b05f11796123946a8b53179c20185a90bca1e346f3480780b207ec85187870b5e51c23c6c29b060208ec10587ef102236fc31ec12705dd179605f85e51bed16a605f8df70bca179c20185a91c1a18f411d8de68c7b0c042618de71b7e016409380a70552082c2d087ed0fe6) (q (ReplayFast.packedGroup 6 0x571c15d86591f2e319c0dd96f1071a2e1c60496cb1af21c5c3e68889111644cc88c875d0e6a1a2c36990530666010c66c4f979aca35ec1ff8d771f1f4a1c5c34f85845a0b6277bcd651af60ffc6bb851723fe319c0f38b870c0618546b7d1872e7d35966b28c671ade4e3c6a44ed387fe36e46bb4e8987fe35dc7448c089acb30241ff8d652dae15f46b9c779093135961ff8d7710873a246a443ff87fe1ddc1ff8d731dee35e4b7d8d7a89331cb476943ff87fe12dc30143ff8932319c77b8d7907fe07ac6a48b872de657b46bd43ff981212c46b28123170e569403f82391ca65c841ff8ea31ec603342f48f23007e1fde97b884289332e1c3fb8caf0932180c2598d65010618a486f4d738f0635223fbcd6f1a9211743fb8d6f1a92126430181ed29c51fde6b78d491dee35e43bd8d7b232e302224ccd6f1a921e0c24c8d65030a487c3fb8cae89333e1424c8d729f0b3cc42588d649e6304040c285850a3a1024716ce2d25813bde77b8c671ade35242588d650f022e1c2ba809f0c0601fc531917a9def2e1c77b8d7b0a3e3cc425b84b10c0635941e18d4919ba102424f8d729e630d7c5c34ef7a76235246b7923f18cd3b4e0dd858d075e028c77b904c9d13163c6bb8ed31e623a246bc4f3b8cda571a798cd1f115e225441c872706b2294452783b9117a0e4c2958d7a9da735bc6338d77037622bc44a883906b23b4c89b8db9077e180c1c98d7905ce41446744ed3981235dc89b8d6f18ce0e4c08a92c9170e060c0614e899aee3a2472f8d7a9d1335bc6338e7187661d9a72fc3972e0135be7a08c0899fb074430144e78e665ba43be869901ea033476943b7a24e0d5c1db4427abfa109c273910e884f57f42139056994f0daca8e4b43817a0dfa580d09124cd284e853861d0e111d0e04595868bd34d2c2f4470388de535a30bc58d05fe59c4367971082db383c9e2416982da05a458d4615ad9616522ffc72719f90e3e2a3838e8bcf3e5c7ed82a91d9d08d626190652a1d055ea4f82d8813f027c11a867d0efe1d3c44e93910e4e53a41c7857920f1027e3bf809f02ae01141be8ad9044e0dbc0a183d086fb55a49f0874e83b719541b784d682af027c0ab81431e31055e50982350efe027c0ab81db06fa0a740a18f3086fb284c11a877f013e055c0ed932d0bba2c2433a8659018212bc091837d028239b401584b7096a128c0a1931507a20f341a683931fa6109412a8cab194e2d0c65284410abe061c22c8857176e0d2226cc009002603da12ac0550c0a4f1a0edc5a103b609547f0837d84b20504738425584a609440a08e8883b73e6c7c2825f0282397a0cbd0b128d5055e3bf8a1302ae11744ed836f0372027c257916d2daa44d417f41578e060f4204fca13046a1dfc2ff93e502ae3cec4ed82552b22027c1b781b90bce36ec9ec86f109b248140cb874326520df435e814f0c321a8c13d41978efe17fc11a93e502ae284c79d89db04aa564404f81b91c564f6426c920506de36ec2f38579098612bc3a98669094621542268fab0ab20024006809104f618740cb81e703b60f321bec74326521af430b86152211027e3bf8a130bfe08d49f282551e76276c0ab83750b422b6404f8443220e0f0409c82d8813f1684101837d00c612d404f437dab6e0f0434b813d05bd09561e887030b4212d492e82551f36397c12f8f8482af08d42ff93e50efe284c79d89db299e0df40ab8703251e3e3a381c14504fd055e1e0969b2daa0bfc0ab967686fb1dfc2ff823527ca284c2578d6f1e76533c4ed85790cd20f441e6969b2daa12d417f837d003200343938703094611345804f3b876606041e8845d0b423c8c7b482531e7535be11a85ff27ca284c3bf86bd0e9e476c1d9818107a211748894c7f89ea13dc30f45ff8bfe415411a90b88bff1dfc257874f0bfe013425a93488bff1dfc3a785ff142635bcace832307a231fc8b84f5b8e4e0e3a63fc77f0e9e35bcace832307a217fc33a8201046a0ecc4ec8233248a31fc89e81809adf1dfc2ff90cf0fef11749c245ff8efe5ca456c8227009200fc0049087142612bc11a83b302461fdc11b85ff1ade3d6c3bf8fdc9eb7425414f8fbf1cd23d6c7de50959c7a3b1c7648f5b884a176c12f862b217a0bca6b7c3b31eb60f446b781809eb70ecc19290cf03023d6c1e647f78efe284cb948ad9044e012401f908707661fdc2d0824b064a433c0c090951ed11fde3bf8235024639e475d8fd31cda3e8c7ea84250fed44f673c8fdc80cf099c0334e79a27a3f1a033c61300cd0b6e34b82da84ab095473c824f1ce1095612a9350a4373c64798829d1e69470e7e395cf1fb9444e1d983750b421bd40c083cd05a6441a509c2350efe1adc509814302820f448aa91c31612444a8e1ca130efe050c1e881370d6208d413582dca2ab09c4a5e4a138efe1adc3a784a3019212d411a82a714260f448aa82712e7945563bf83d1274e455422e91c30b42184c88351558e9e4e9c2bc86f50ea60dd42f3915494271adc11a82a70efe0ecc8ed8180846b1dfc1d9828b046a4ddc3a794e90af206045098f1b20aa0e7c7fc520d9f963b041568ff0a3030bec85a5171828a09f2509d377051650ec7a546d18166284a363c9db0ba508d633d86750cd21ab425180c9241a1dfc393820524364e1422e839f079a1b4414a918123ce) (ReplayFast.packedGroup 6 0x508c3018a69074240b41ff856d0c220d7c63196e305164f0417d82fd0a9e32cc417806b023e33646c186c5843e1b12035c28b0b1a4b2416f82d909f2141c34d8f3b00d532ce46387cb2572484495a86211965318e17c83ff0c06033c07a8e9b12a33b041e38ed0917722ec5cb8cd7166922ee4a885190f9a222c44690fd230a4e3c6318a4f243206b49e988bb27a9318e9c789510f9a222c17c83ff18c63e6c3e6888d230a21ec4448bb70a3233ec88a8c3d2dc64ae495a82f70c42236c037957099f70e7c3e68889176e146463a8cfb030a4a9cb71828b06be03ec17b8f85068d3ea60ad88ca8aa7154c2aa838a9f37446487e97249f2f0e941e54f0f8cf23672659d637196533de1d291d285f312ac17c4cb78aa615549e042f9889e040c60c8b9505f250ec6c78cb72552364467b92d51a5d33de1d081bb03c24b7c2578e5f1dee180c67b845d19660b9479a4cb798e2306453391971b21299e3bc8f5885f3113c0818b95287632dc0f38f97078e3c3c1af844f0206299c5348603074206ec2c6943b18320be467b80cd170e3b047068fcb19663fec7cd82fd1f520e1414a90cd275a3fc41558f889f5346a410d821d19b21a5c16f4f9b870e0e2c14a872f01de010c9c94f97996e079c301844f020630645ca938f1b2250ec6c792d51a5e0e845348a67143a0be46598cf705ca3f7265bc44f020650ec4a8cc1918e206b46c7938f2306364217cc3a103760a2cb7182f912a20bec66c8cb719b53d367ee83c51fa13c3e60c8b9502fa1bf49f68d2f02c63c3a77bc3a507913b4e06682e7244111260958f32821f0f1c7a640e381c611240df810f2a553a2603b96fb19f5397e08f80c90756397c8168cd89cbf19fc07695449c2b0e5c70a4c4d989a0e5c63a4e158eca145cae64c4da26e31326c3cd5d2306356a6bcc1f51eb135de345954a891f123c0644caf98e636e46264b8785ca0d747e5495181da496a0b9c3671e0d040e1ff8b87195e2544081817307fd33f6075909682e705cc2c781bb075639d428391590f0a12bc4c6c1f71eb12626071922e904309f4a44827a82e7061c28c83010b1e07cc4108989131a306c5f98baf18960d5c1ca924b1112485c0d3918f20fe00a40d981b52c8a05cc029926c90431f3444a8839104233f462d8357095e180ca8e8c3d0cfe571a67ec7cd111241fc0c38519206e4a9c24a8d5103a235da410c7cd112a20e4446918510f6061c28c8cfd18b630b41ab882099fb1f344469185111241fc81b8c9d2e7e33f26bbc1010c05345614592c9196f0b7c16c8195293d040e4a885190206306c625888d230a27345d781bb2846180cb9f8c67978611745384c09891e14149644a71911a21ec1af8c0920612736943938f1839040e4a88103139a27443e6888d230a06eca1186032e7e4e3c65b49cd939a274622e89ce85f30e8481681bb2dc60a2c10a82fb057603b4072929905f1273e3e6888d10f6146463349cd8f9a22348c281bb2846180cb9f8889226632d438c875d0d161f3444691850376508c301973f13a227344e783a1205a21ec445911921fa158c68a85a1266e281495c92b50e7606bc0d886d50dba180432e93a294db0d7ca9648cd88de0b0a081c9511aee0e7c3e6888d230a21ec4448bb7030e1464180938f119a29c453692a706be473c24a81610f26040c6c34d778f9a223443d8519140a0d7c95c86d30c4258f44469185250e30b4b9f84af0c05318e6399219271e4f4a466d18510f631d4b278c2d119a5cfc63184a90c0525462c78b9712a235dc6bc8767173135ee14596dc9af3397c5bb4d7796462ddc59a903720fe222434a4951972e25445914b4783ce55024a8c56312a625442c78cd7166a06ec1d0861118962224445913321fa4464a11938f0c062e64967868b1a2a2d6406690ed03821b4c0ad8b4708ba0cbc19982fb0436336417c961525312d1e5a3958905ca3f2c6b2d7031fb934561d081bb2dc619fc84b95c72a960bec07680e52a0a01a417c4cd7a32e5522657cb87195e2f946dc8c1a995f32bc5c383ff0f9a22348c28889226641fc2c796811a62335c6849037225231343b38d3299af1f3444691852d0221ec44485190afe3244699877912e638542538d1499231f3444691852d02222489992870e3231343ae81bb2846180cb9f8c9108ba1f3444691852e7e5a040c3887b11122edc502835f2572289c68886d50dba54b4300862b02ba08b445194a7068d32be5c38b6996d236e45cb4b8787fe2e1c6578cd717e629448688c1c99d30e5c1ab851919d1335e66b8cae9a930c04b4c4a5186ae294268fd6f119f5206e38e8245103651f266bc57b19ad32be5bb857b0b1e19ec86890490c222e643698359072e4622528c3970a320ee452896ea98cf28141af8c09a5721b4cac64b87a8760ffa527d0411899210e5cc8c1d273634ca1ffc3ff1aee302442183ff1aee145c68f86030c2a22348c28a4f1f2e319c8cd8b87030653dc1af8caf08ba3cfa68fca4f1f2e5c246334ce9876e0ef4528c52f1f51293e7448d491aca35ec1ff8d7719d2293c68f8ed31af25bc45284ce99d1235246b28d7b07fe35dc67481e714a133a67448d4919d2302430180f5019a2e1c77b8f8f86be3b0277bc45d195e0b9475c4a519f1e319a527c28b1aca35ec1ff8d7714a2293c1cf96e305f63bdc657836f042a))) (q (ReplayFast.packedGroup 6 0x9da26ad11709a928062c19241031e41ea4d9c5131401230e3288c7a8c330a2c0dd811507562d6481d82d9071a0b7c0ca89b30c32419a275c1ad09d60e544618b9c96d32cdc59d91b31671083e0b28513041d2d660dd8de2945743f45154b358dda45aa32bd23d0cad28ae39683ad0d4a1144145902d05fa0e340d581c70182230415d8a29042a14aeb18954a83b314ac51581d895fb400c1da8ff68a571cb4295499f8ad2267c88684d294e740ec17f4a6f9dea3d3c2678f568edb29bc8b34671a2ea19c44e2476b8eda1dac28396da8147028c537c3af0a0e4b221c8c3af03760e4252dc03b2dc203c2527c46308e61562516c2bd2b660afa515c69d019128a635380c92289274619d8876939b40dc54249b3a96e23021a7c34f16d513ae1ca9142879f061c9ac420f86ae296a0f0c7332dd21a62097c1e12bda083c1e781e100e226cc30184eb166a22ec5cb849f171e04bcb748b5889d7083c03889b303de078427586030efa12ac1ff80cf1d465ba407a49b3896e0782275c3cf041e0dac4e68a4d18e5139e2278434841f0f3c0f084eb096212dc107860313662e641d596f116b20b9c393877d06b20e5c27390730cf63e924d9c3cf06d6078427584b70c0612c410787332de2031c17383bf106a21ec43685398efa45f2275c3cf09d60f3c0f0853919ce364a449c5a30d7914e6328860303760eacb798a7314de061c8ef8d3311263a241459439071a0bec17e854f00d6397c29c8cd891270daca8e8835230a3a742588d6a8a730ffc10f82bd0cb214e2339c56f0ce513ae5cc96fb172d0f3e0388b7703c257b41e786510c06224c3be84b11a7e01fc27592be912706ec1d58b772bda357428f8a2f1456356c3fe8d09112604441459439071a0bec17e854f00d6336410f82bb057a010c336867929a20b6c11983769127194430184ab07fe1c4e3308538879f01c46ae858316ee147c5168a2918b606b40c28d8706be0e6c898937b26ea1df42588713207e05a40ae8d3f0c4e14d438f871d0b6a212a0f0c1e111260f3c4d988af112a20e44e888bd173127460f083cf112626cc4578895107222348c2887b111643f44448bb7020615fc308807106d60eac0dd8e750306030c46590e72a1a5aac0b085d914a234cc4e887271a3e0e2c4a58ca705ee167429b8347088a09524e8ca6f14e613fc1d587851b263e6c74494391eb20bf40eb806a936701c45ca8d9106d60eac0dd8e7503060e5c213c42f0771078644983cf0c2201c45bb8d591aba040c2b1859711122234431887b230a4ae495a862100de0eac0dd8e7509f226cc0f0970901f6047c3018d511a22033c2138d3e936701c41d581bb1cea2ddc6ac85630b2e22348c292b500de5a04684887b257218841af8187111244cc5db888b0206075c4d98d5b0e4e0e2c17b834711b608b44108c9c93674b3c7cd868b20a60442449c0710ece0f3e03883cf298e224c59a8c71189a31d46a488ae912740dc526907f11262e521e7c3cf1366180c90989d1166a31c46398caf0206282429c8c2d0cb21984ae38c3c93a301c445d8a4d172d0f3e4d9860300e22ddc6ac8c5b02060f3c81449b393a2276434f807103e618440e88b3518e226cc08187cd1116223444a887b230a20e490986a52d1231ccb308a4f0e0a3e6c95c92b5187a097c33695c7185929a603894c6949b06b40c3834f0a520e54b14471390f613ac3894095812a023c7ba49d180e25cc462d49cda1ee5bcc63a48bb839a07bc0c4486784be46c230ad69f079f456c44542f98a361ff20f1d1ab057901c64e68071117607ac2588bff0f060be41ff83a50c2a0f3c0f18c1108ba03ec08a84411786180c959886710a247ca45dc9d1013e180c17c83ff139a01c4b748bd501a203d459184b117fe01fc3c0839f281622ec5e149d1939a2ebc03884b1139a2c8c0c28bff139a01c43c18c1b1646487c5e1871b266a2f924e6c071139a07ac4e849cd939a2746a0b8070939b01c424f80710f0612c417c83ff139a180c067839f28162bf40508e3f13a202bc9b6812093a301c43c184b105f20ffc30180cf073e2744145940b05be0b6457e80a1293e38fc4f4c0092e3d27461cf80f51d1e3aec0948e3f281649724e6c07112a71e0c0f69414917702841728e3890871f9c3dd812c8c2b07ac1d2811f03c515f601f82ba80e301c442187271646306428c82f90afa06ec1d0838b05ee061c1af8615111222345db887b230a0d1c95c92b5045a09345e1845d2a59210e0388c1b164630642be835f030e06ec28c82f90c2a27a44468be5230a508c0d3860300fa319a2bec071164630644e68bae80e30be4038857d00e2027c9e846c5819e5aea2bec09f0efe0e841d993772de233dc07a818108ba4d348f3972880e301c42be8b69172915f6038857d1b1e4e6c698457d85f215f445d8d7300e21b1464888428d8b34bc96a8d9080e322ec17c857d07fe29a40388b971ae62e644a983a1205a15b4b4f888b149a20bc7cd868b16b25b8c14582fb05be047c66c86c5171d01c653488bb03760be41ff80712846180c50489d1196901c617c8a6900e222ea631c6b9058501c61ff87cd11163e6c1d081bb2846180c63196e305ee28240c387cd111a461443d8889176e28141af8d1125724ad436e834700e25182631c3b30302282467683c894d30be445d8b950376) (q (ReplayFast.packedGroup 6 0x24fa680c5210ae21df424f92031e7612ac39984c30b0e06ec39394cf2dd215641b98f4b0d32435405e82a299e70e6c67946938c121a4a662c5d7290d0d561d98354998704d49924a498bb62922616c3dd18590e46396839098df00ac7454c3d88a63a5247ec13311f92fce18f953089a715a426949f58bba27d25ecc07117e52e3e0239100957f2e3c9f44abd830e572a222c51f0889066628d8198935b147c4d6491ba05a44aa044c56b227500d601a808891a709347b545278a3e149a386c2052c19031e2b7891a81730e5c9f7406b86b21c3405c80c700d6072c25b8777157a2a646a48b108173031c03585710b0e130c25580b9115712dc54c8ce716211c3603581cb018e1c3425b8777157d1c36063806b095612c425b8587098615c405c870d2df62f6454d470d998a35ac85c47099c823df40948d00818f1c2403581cb0e1a048c29084ab0d7215c42588b01018e21b62b8852105860af4430c0b32c4d031e06380f510c11c3603581cb0d721aec359870907661c341b98f451e863ccc7a382e700ee22ac456908f10020a2c797485987660dcc1ac8f3e8e135bec03587090312072c1d984ab0962127c3bb881f123e033c46387cb10da2cec6378c6506d6234c42c91b690db072c3bb84ab02462f64661470980d6062409181cb0ae214841d984ab0eee207caea80cf0e12314c3398b3a8e13331c1b981192c4e3a6220bc0b52c4d01ae0358ce710d901ae43687092bda01ac63d85710a425ce43f2903680d71c24af681e9162221b41b584170ae21484b9c8835077e0eac173806b00ed21b638495ed173e30f459c8359073254648d0886d077130f638495ed173e105c0f48a99075627cc035d02b00d527ce1cb83592c7e30f2384c9f30e11044ea1c828b05f6044c16f4d93837a42ec3cb823105c127ceaf6841713e65bcc0f495ed082e27cc2558bd98766207c2b8852117b25ce43ec88dd2e4a01ac56f4bd9875606ec24f904f0e2e0ecc40f851f06d615bc2b88521019e247c5ec88c70f9601ac67a9739135a110442d931880d70eac0dd849f209e1cbc06485710a42130ca1c828b040e0bec035811919b2589c50b82ba93e75bec4f98f41167527ce0f489f32df6330e1d9881f1536247c419835912be258454d85710a42130c1dc83bf2a3a0e4c1748b5f169a50e417e8c4d00d602bcb1349f3adf627ca5ecd51d019a3e924f9c1e915360d642b783ab20562d7ca8e80cd10663e1487e853d266d105e25595ed082e1c345ec89f31986364c6a4c51f035a567c1cc86d31fc64542661c3b31a7231ecb0e881e93e72f6420b95ed16da2ce44f98b9e97b3105c25581e91dce1b4c661849f17b257b41d98b11103e35246c64ee7abda105c0f48cc30a3e1c34773871111a220e41cb90389dcf34e458890dd25cd330e0f48417095657b45c58a99173e0e5c3869039223a20cc29e9740882f105c384c3b30b46489a30ec61d05b5105e2588571217a330ca7784ab21ae16ec2db8deb03263714af6870920da127c20b4cc3a17a056c0f484ab2bda1b4c77388c70f9650bc87b83632baa59a46618a8aa1ef57b485e815b0da63b9c46387cb285e1c4428d84b122fe2e1285ec1bb03d212ac2b895ed232218f4369872f0d960d6485e8393071542f61dc856f076620c4419913321fa446494b8739103e14f49fd8a9b217319cc577470d86c61c3281cc3b920721c32858c51b1705429e3f494f29c8b049c72249f387320d8c4f990392c7621b60ad883509d2464443d886c957f3d04b7d8abe99bb0dac28f840919b94256b9c8834a0f723ac8934cc595162a6c547836319893c869288b508ce70dac370867302c614f47738f21118e3dc23e9c3b10e511dae1d8869f284e1f4c3b5504f8ae2130c2c38559017a0e32698d2991a6132461cb83ab172a50e438b82f7192140ae33f828b2872536415e831d232102e60dd80b89fc30454101972a84af05dc12b4faba0ca1c0c7fd81789f4b20cc7c2c56f21fa4464b8e96b89e771df49134ee38af21bd47ba8ed382ee136a616c5bd0b9a30b231acf95104218d48f14c878ee2321a744c3dd07be123a71cc46d202d378e92289489b275bbc6284d8f960a2cea295c28b0a55361e1c3942b0719360e8cb8d3699af2cdc66b8c789ae7459463443b7872e0eda5eccbd9232135aeb7996871515352606788d29a6306ec1d58d309a67033c815969e9a633e5466d4ce987e6138240dc7cd111a46144449133176e14641cb8357030e33a45828349224e56a41a281a702ba206a644c547035632225ecc15b072e2f62071d16501c647621f8c3f109c1080e101820505b133e62878cf8987b048c34c82e71879347e1cc81ad0e324bba67ec5470aae525267dc67d212d044e0898797296e087c9df4ced8cfe33f266bd6f318ed32d60678cb4985b1a5c1ef93a501912c0e0698b0287770e5c9108c2d0775330e06791c5038132d677181c0996713e45ac4caf8da65d3a653c68d0d1e427a1b0c3611b0932468c6912698eb2a6cb998b5e98e70a2c10f82bc98e333fc1718cba8c330eaca1c82070c31319e38b919889d70f8c80543cf89d631e41e78b3a989b08549df4c3d872e031c1dd8ed3185b20c429e919897cb0e5c4d983572bad2e6607d8cc2841f0e5c10740e581ca03b494c8cda972f1c5c5cac1bb0756413a5c7c2030402) (ReplayFast.packedGroup 6 0xecc003809116b2141c98f84f906d60e5c6ca856f0ce6547458784a3095e362c3dc866101a6217c900467381225d640978007106620d47cd97390aee35fa32bc0c30122001c03b96f319fd1866037862104be0da641085a086c3001c1d9861906c224ac42c43618c3202441b483611036314a1b0c09106c218621b4c8af111a21ec048836b000e0ecc5ac818306e64ee4b55812f0da61d842bc83688c33186400383b30cae1d9c62746578eb2024400383b30ce6195c2c080071ce1195e3b38c768c330244003861919ce34da30cc09102c618641b580070766310409785790cae5bbc63c465796b213e40c18193286a140230cc09106d6001c1d9837306d1155604888af111a21ec4459119111244cca0186212a1906de0c981b71ce912b610a827a88a3024436986f5147e04ba061c61908a202440c384ad115e030c4469209157912b60488a4d0c321144390800705160eb4b7893d7071a40b44db855513722cd432b44518c3202441b5818708a222bc9dc888d095a04ba495c09106d6061c9dc812f140a1b4c582815b000e0ecc34f892a895b024498f84f7095a5ce2228c091149a1142495c3b10aae39d427c85072452136a2abc5470aae55d426d4427830e0dac213445181220dac00383b30ece4c7c0f98c7709ee19ccbac8c4f025e11442568f3f0636528a3b0c09106d613e40c18fa909b5186630c8091030e1d844578a05018622343698abd07261b0a3b0c091149a0dac00387272de231e4b77806b189e04bc33e91d68c3302440c38619018622bc4468abd07260dac9dc812f000e0ecc3c2960f2e7213e45ac86848c330244526800719ae1d840488187000e0ecc3c2836b192229f430c898c92531bd42bc843e8ec3001c04887611a6a5bbc6ca47618122001c33996f31a6d0ee6457889510720d6490483b88caf1a94393828b206a195a361ccfd20a1195e32b90488b03484c63c443f8cfa41221ddce6d024a3baa1b4c7851fed0b6ea1c82fd05160b6c33c8c7286ab459427087b907c234ca0efc609045e077c348434f8e163f521a4c0cd16050d0e07a8577087d083e9a482c281c745948484091800e0ecc1aa809103e6038cb4e8343166d038e1aa83b3000e02440f980e303a2083c5968b3b115e225441c888b06b20ee41c991a716723e6c2578b3281c7001c1d9809103e60d540e88b3681230ecc0038b5903060eac1aa811501220d641cb88bd10622edc89983490ec208b434582e081230da41aa8007076606ec1a7811507562d6481d84f9030606543b388af111a21ec4448bb71116167428b835512c2257c5a683592b9a1c54369862101c61c9c1dd8f750716024417b935510410eee5b791cd025e15e428040e386b2257c4b08355000e2e7c3618f9b1dbe1ee4071812e86d3083c0038e7116bd0d561aa8343000e083c5ad8a97019a0b9c1ac91730a5e0eea1aac35506d222bc444889520fe20e44e6820f06b240dca8e8b2c86d3083c0038b5b152e160459b435586aa001c1d981f7198e03ec3b3820f18e90d56003834f87661d9c5ce420f86aa0a6c00383b3125a07cc1078517115e2224446913310f60d3c1b4873303a226e4494892b137a19f41cb91272b9a46c411c87610e3a1b4c31090ab06ee33521b4c20f115e222483f8517000e0ecc49681f306aa27341a789b9140208e41b482e906ee3cca500d3f3137b2cac33e95c69373001c1d9885983e621621a7c5170eb2001c9f98b68841f001c4968355166e347c5cd87270cfa001c68f8b9b069e083c8eb812e925b0d543ac800707665bc41458b5907561e1449688af111244cc7ac81d705be1a2c9cf492d800e5bec5cd43559e820d54b7892131675190e0bb85772c310d563218355125a001c6bd8b37167215844578a2b111524b600383b31676258430c4643800e0ecc32187670d872dbc5cf8db917390d5600383b303ee1b0c7ac8785000e0ecc0fb83ad205a0d5498f87670d4a571c382892d0cd90d561d9835521dd1b0e00383b303ee1b0c1d983592bb51b0e00383b30f0a0ecc3b38643966e2ce46dc8b2e841f12ec1cc81ad06b20e244b492ef2296190c361820e918715a42b683fe8b030b9c8a5406b9366061c3e4899f176e0f549ee8580800f001c3be84b700d604bc4de89b9000e1cccb74869919de230a4dec0070efa44b24dcccaf22f9230e3be912d22f1001e7a08006841f0e24679860926ea21ec28887110e2a2804371824707ae01745ae87ff045d001e46180071d1601ac097820f167226e44de858182ca0dac2b4928b0a220e5c5f2927f030e2af43e4879d29f2267c4758bb711a2449c3b083490e2a1c7c30082470b01083e328820e93e719b433c8a7e841f01ac0978007041e27ca53fc23305b527ce4618007153227cc5cb96f891875bec00345818836374a003cf410b02001caf688c3162116067a095ed1d2a5d640038a9b0ca21602003cf412bda3a54003858196765d6463d40079d2a15a428884bb093e3b9c53f8b9f1b1a05941b59223030e455c2c086e3133e1f243e5852721fa102420781c5038206bc0034ee78ad2144436f975906b2573446388d1223220e439c951d0e2e2e545af4e9580d604ba745c06b06c650740974e41a14e1f9a6b5c8bd085f061c2174d018a4215c4b9c406b86b20ecc680806a94074bd45014d498a4215c483280f11b76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c1a9810f8e424c8408747619b0634d2390cf3f1fee0f147f546738b12084c0658b6b173a0d4c4b482f72dc5195e0d6852f25b61f548fd4589879e084e0f082128a5f0e6c97744178986105a109c0cb0426162214bd19700ed084e109919716d9084e109852f096e0a5c54c452f835a407c29780708c6b04ac768452f835a465c0c7839b06a65d349ba92db12d240fc5c5887b0faa14bc0e291f702b64b8c8a390b08b13032c213c4b7153612ac24f8b8d24162e4a109c213000e34348cb8d0e8427001c088835302aa084c67983fb07110d860038b7b052f0e6c04842138726001c0488b7a82ab001c5be40cb852e032c1b0842702aa313cb788cc882ab0a5c0658361084e055461f87270efe084c2bc900082ab0a5c065836102c60d4439383a103760e2c2c4815504263c444ed902482ab0e8439381bb07160f1c4b9857902a916263bf8ff682ab466c8f084f902aa1402213c4270f025a6c6ea44278f02084ca7881631e22276c81283671fee0f041ba810f06ce3fdc7f48187067a472c7da86d304c64f621b0c0070222032c21380072dd204420d1c07f00fa325a065c29703460d840658c4f2d361622087c10f2005162666483a52e4e001c0dd858904720f2c664835f1f960bb4407828b211e3eec14288011fe61aac7f8458995d6324c1ad807d1ce60a2c2c48fa08c470e1cb67944081970a5c0d18361019631dc96a8c788197032c31184bf1619188e06592d50ade33fc53d8a7d161e147c1b386e10742188c1ba97268c47079c1d0919b23c204340ca94b7042e556c8e44429a1d201c2065c16308a236540658d6d094e35f40678dca819731041b3851f14ee29d40b1807f033e1f243e587cf0f3a44cc87e906f11a247ec0e087110e2a1d7406580cf0db21b943118d7d092a3624204868d0f8210a230cc07102fa0594788459d82ca32d2274ca031a9238fa1b0c36109d23144629856f0b3a12c425b8ab5188e01fc25b8ab50f0612ac30c8c4889d30d84228807718f6310403885212096058c80e97392b9213a230cca031a9248da30bc17d0dfa25cc658436186c25a6c2c0459da1b201c22c0c1eb1ded155e1d0972686c307ac1b0454b832a026a0d1c297000e152c0d18d5f1a16155696a8d608a97001c6228c5f25aa31820d1c00706e6068c097817d2a121bf40b2835f1e11068e80e8571000e06ec1d5865107161cbc31e815b0a963434570851f06be061c0d187cb123e12ac682454b8ae240740dd83ab07161cbc31e84a502b619442908571000e4b5457c97390fb2070406784ab1a99141eb9c88ea89d31f644759734894b001c6878d6308a30d440b186e12779109eb788c5c852f0a5c0f08b372de22d6a0dec1bd21a50f660f58f58852f0a5c5ad829700ee001c0888b5f165a2d3c0f582f90ead0a5e14b828b079e0e7c1c382f707b2313c63b8c790dc21ff41a98c8109d2235c5db9133068e4b3c1fdc22d1aed0f66145839f070e4f5c2a58cb703762e54b598b9d17362dac3978def0ff90f3e0038b7886c3030c8788070852f0a2c14b8cb7073e4f5c1c38361165e40741dcc0c300e10d860f591e10c2d0a5e0038b310ca20eac0dd8a8d000e2dec2b78b7d16c21ff406186e10a362ddc8768b710ae24074470838b0fba1cbc31e815b0382001c06784a516e5084e109807082b3001c6878d5d01870d4ca0e40918ade442a044c0cf193101ae1ca90f4800f3d0404483cf0772001c0358089079e1d642c04089811202441b591390726030c1e7869f1bca22bc446887b01220f3c98f96ab0da65434310850709ee1cb42ce918511122edc445806b06c20dac0c38b0524fe4ad40ad812f00de13842ab916507b60f64410822d04620d1c17b81591e260a5c14a83fb13890f666188f9b1855030e044809106d622bc44a8839077e22348c2887b111643f44448bb722720e4c2b183cf00d60d84061851f00ee5d640c38b05140a543495a812f02b61b4c433872d263e13dc8b28c89135a30e430c83e11a660f62044c00700d631dc1e7931f000e01ac0618c3f09ee109c1738abb0ade12bc63480d30cc2022442f894a884f0244bac812f000e030c0358c3f0a3e0dac1df90711d0e20cc369815b1f3635ca1e7c4510122001c1d9806b03e60d841808dd910361144457888d230a21ec444857f084e01ac1b08091000e0f3c6c78445025e056c8228c6488a3001c048806b19ce31e2213c007076601ac0f9962080d701ac1b043559d82064e7e582a91f1101ae048836b000e0ecc5ac818306aa01ac9dc8451025e15e43b0406b87560d540dd83b3000e2d640c98195030613e43b387271f2a01ac393838d052a0a5c1c582fd05ee3e5406180910a3e0dac0038427072e29f4771812f02ca26cc74387c918e20b9c5db8b0f068e1a8c116863480d70c04061809106d6001c4f78cff1dc601ac09743558766001c5ac8507030613e41d581bb263e195c1aa83b3000e2d64283931f01220dac457889510720efc173888d230a21ec44590fd03064ee409788890afe13e452897390aee1ee47cd894b162214dc25a84451ae10d56061800707661e1403b809106d622bc44a8839077e22348c290e710f622245db88cb02b64ee409780c30a3e155450297392a1a219c36985450c320d541ecc22d05de0d1c1ec88128caf001c04883b316b2141c98f84270cae) (q (ReplayFast.packedGroup 6 0x5940c9861906122bac0668ed101ea451c1c44193800e342c1848d0882e7043405880910196058c788819302e6010c0bc815102a656620c9c0cb021a02440b18f110162064c25b801f1b8a0a6c0038a3302e645b4021898906fa054c7cc8fe906060dcc7fb417385363b440b981598536405c3a782af02b1064e0b18f1102fa15e46dd829b25c20d840b9d59d2699043608680b1000e1df43bf8d0a821b04340658173012202c43be877f03250a360bc81512b1d084e8468f5283270a6c0038367032619ec8b68d4b01a60dcc760419382fa15e414d8361095e45b2086c0cb012202c40b1828d1e02058c097810d1e1a084c15582ad054215ec77e81932d210a3614d85791e020a3414d82ab055a3bf474892511f9a433a109c29b1e1a0aac1568efd2d223f3482441738122058c05880cb0efa17240b9817d042601c20b9c0cb0122058c058877d0b920a6c2bc81731b764b841b0959d077207c41e7cf351d360aa478c43b98af20ee41e3835106a90d8614d8f1b0e4e59ea0b9c57902c60a6c7808173051b3c343a290cf297e494474882a91df905ce14d82ab055a0a8477e81731d21084e7808213021a3c32109c29b05560ab41508efd2d2205cead58efe821b1d14a0840b182e6043404880b10c32032c1b084b70426079c14683cc86c30a6c1b08aeb019a3b4407a8389079e451a1c4caeb1a2e01fc742803b257603ba1b0c29b061236ec9708ed1019a034c2558ae486130a6c7908f9929ae0c24768870301e90c2606680d3055e38e4572410d82e602c404880cb000e342c25b829b000e2b8408680cd1e223b440b280f51a1215cc1c4417386c2129406580910162058c788830902e648d4228865718ed05ce1b084a50196024405881631e220c2414d8d95084e1b840f3901b02e64f8c021934c86c3032c04880b102c63c441848dbb05364b8476880cd06c22c3a252c0cb012202c40b18f110612001c2aa8d5e861336ec0be829b1e4212dc970934c821b0a6c6dd92e11da212ac18a40b18122032c252810d1a6e34d42b780b121b234ba058c0cb012212940868d351a6e1c6405883091b76056c2b780071a160a6c57592e1019a070474d87df078e238c76087390a971c2c35d8ec88163032c04884a5021a02c4184c21301960244252810d000e12fc685428d800e0e9468540b181960244252810d04262bac69a8309228e345c03f80cd05360a3474d8e4f016200ec2a5428d9a6a0c240038d0b078e0a32184caeb0e263482146c28d228e15dc14d83091f9a4412184caeb1a2e01fc1af8b8721be39cc649862100763a82146caeb019a3e3a0c9d40d1dfd05ce8f08178821b188c14680cb012212940b9863d06ce043c1c981931e6a043402184af1d36034c6be410d94f2007c0b1829b02f204340a98c771e7a560c4bf8309055a3c64ace8f5283270d9c14d83c703ce31dc4bf80c103265674906463d88a202420b9c6230122058c0b9428d8c4602440b180cb094a0a6c1468361019a05cc6dd92e11d360f1c1a88ec082e73bd41e381728c47024406584a50f09172614d800715ee07dc0668ef5079e3a6a252c783096e001c25285c902fa34240b286228b93001c2528d0f1a1a1c6457080cd05363c8431e815b1b764b8475385c91d7118f6003851f1a1e343438c80cd1f0a231c8c886d31339188e37e889e894b1e0c25281630536001c1b983671e0e12dc6dd92e11d82033496a8af88b9315bc15582a91f061cea213cc79204236521e7cdbb25c10d8696a8b0c851b11446ca409181220a345b542138ec2313a048c21306c2027c04841558736043a048c21306c20a34048815485f316ec2e44091973602441cd84bf166d084e065829b05f203d41468a97019a0d84109828d05f22e240aa80cb17362a5c38c80cd0cc215b442f941287731c9c1d091e12336449427c86eb0a010be61468a9705f22e6ca1d836085f3055406580cd051a2dac1b086e11902238443991f500e21b8464088e10fba07040ad914705f22e021b0c3cf051b032c1b0828c871314847d5436189560a6c25b80f519de1e0c768428d82aa0a341b081cd1e76001c5bb81ad000e407c5b04361800e0d845b0428d82aa0a340654315800e03340698af2851b001c5988b61051a030c5bb428d851a148490181e90efa001c54680cd0a42161c14d872706863b42146c00716c20a6c5bd856f0e3202443708739072623843ee887323ea2ddc2b88521051a4b7c0e58deb09561ae4ba884b701ea3c6a146c571000e2dec2b781e9151a033499b81c10356056c8c893870c7905560aa84271739084e3bf8ed082ab2dbc0aa8b9c82b34f8c7cc415582aa0ee40aa87991675032e065821302b20c5414681ad1992460c34c431599fe3334810869882b3032c0ac838904260c5469b969b0b130d7ca8543158196084c0ac858902c606140d6836708a232144bf8a471b2a01c406087cb0af243f441181c50ada35fc34382c30412334c18a4589835a162456580708b13058c290857105160e7c1c385890f0240722c4c28b0c463c420acc0cb0426001c0ac8589051a342a2c4c007232e0a34b748d0c851b058c32b41598426032c0038d61000e343c1a881630a3e0564ab2941f0ae214843698393288250e20abc28d02ae0b7a1c4c39f05160e1c17b838907f60d2a109c5890426032c3398cff1992) (ReplayFast.packedGroup 6 0x2a845e8812708a61cec778900b097250b424544a5814a3b4480b8fdd055a009c0958aa91542114c3b082bf2016106421890110bae097c12a8fb506130b2435e40a5814a0c24052803b1fba405c062858f01ea03c405982bd114e1f7a052d0171fba3a14252940d1f8e45dc022816d018a163c07880a5015e3bc4094805313e2202484787b5101e041c0e682f1076635e2252c16d1d0a405c7ee8f99055609443b187f5110a1fcc3d2802b01ea0af405980f1008e129480c86b120225b4c6cb8c350b61280616a8ef0894b3a1415582510ec61fbc40887ed214612924f9c5dd0c0a365c45188a521461fbc11780012045000ea3c8003204527367cc8fdd0076163c0a089f32ac227324f9c58f02820adc4e6cfc711c61adc80885dd04a6273420c843328ee402c45287ef27b5273635b901104a612e46b3847f201640f4ae893da937b3a1480596d3137300b42ed8c35237a51da4cecf990bba3a140298fdd04a200ac80596d3186a52b43cf87a72386428c44285e528ee252e7da82c92031247e2ee8251123d22a67cc85dd1d0a3f74128802b0d5a4064141900b2da651dc45188a51152428c3f787a503f230d48e1894b1de1229e11c803b1c4e38ac0a096031f8e229c80882471f6a018c21bc061013a10dcad648a78c82050421c89b3097253f403186b108fe3bc47da901913e23c2c34947df8b1e18f67ee803b202e0504a26900b0bc2580c7e391770c7a106421c899d20223bc44f89081100a423c7da88a7101e018ca3b82ed1cce40641698afc8c7b050480b84b908fe1f7c77895c104e626cc35880630c7926ce01d81412939267680b90110bae0114057813701e60acc7e3864112fe3ed44c4c2d50d7925fe302862b110a5b7a4b0c1372561257e0228e132c063f1a4a5d595058e3ed2252d5951f6a129409482ee925b009c33995d91869226e3d280d5000a021a323cfc703fa02a4465855f0d5a4064323860128f220144539089113651dc1f5825d0dae1f5a44fc4190e76178461e82ad10e621144658127116602a4778889f1f8d1c4e80c87131f8d24ae4fa8253123f1fd4442947711c71ab480c48cb8066320c1f4489f88720b3c8088cc5203121d612f88a70f4651dc0438c35203201542d8c5b11de121ce01982ad08a630f484580de90df3b447ee812b00663e649a6825103f252b43f9800528fd216616790188213029c2f28059021120ce09d809c884f3e640fc89f5084d208ea3c90189037405c2f08fdd055a00cc062858f09721f7c77890c30f621e6c6a786a120311f7e01f805f091609cc04e47cb828a3d623e0c02702560ab42f0845301be1eb43d890890f365a546a790110f731ac480c459b84be04aca258fc7004e10942ed947704aa22a47da87a52d2e12961638ef0884f08ec808948f1f690a0e2fa9314818b03140b68283096a0312141ced10b36302c60084271fba0a0c5eb913d269a0ab401f9091202e5a4c805864d0bee0f8c34494cf18310a0e06281230505109e2cd8c011da212945eb8fdd269a0ab48488427202d1d9e35b90108b3712dc06244a58ece3b42184c13f1eb105b60a18f58818b05b45568309018a3b442cd843500763bc4078801305225c8424d8c1302022ec425293ae8b3703147688fdd02da2ab4184899113263a140948ef1015e03c400480451f3209445e2859b1802126c31c828b024209ec15e8b950e4308cc33c90668b3701fc59240c59fba05b455683090536302c060812b018a049c7428ef100be166c20c873b086610e480b828b201640443568fc70576176c80c94791cce18044028ff7114e0974315459b82da2ab460580c506120a6c3b084b90d6e1ab423f901120320a2c7e394791e1640f20b6cfdd0e4205b407a8ed10b362aa4550913d269a0ab401f90172d2619342fb868909624c9ca678aa70f72402a2cdc16d01ea3b443908fdd024e3d64778859f0b36017c25880f501364bfc01f906b20164d34ba48bd482db12c43e0829b0e423f743e58ed1086a00ec52d8ef101e208e4148816d1f8d1f2e3e0872105070a2c0608283057600cca26900a8f831c8425887c12e423b423e0cfdd09621c8406081271de20a2c15d803f25ed1c867ee8e850e4203d4768812b15424d34156901709622a9c84884268e433a143b38ed109620a6c7ee87211de204a41458fc7278a423c40782ef04a2091412d825f1f323ed47fb9011008a5c7c55c47219fba127c06480af01e20024007804502423e641458b950756094415e872f13e61c823dcc3e30c051d9e7428fdd0256009c141c29b05163f1c0548283212603523b0c0c1202e0b0c22986568e77114c39cc43320151c8654f8b1500fe2ef2389c2cf1de119ce053812501a9195e848900a8c7b40647da863f14c9188e928900a8c17106425c405d8c1601741174619a61a50e22e4cd4b1ab20f8c6a04555872a0e6c6b044a5874a02641e5826905b1109e35b837c877300ecabf4389859e1af21bed6d320210d865d58ba907c62eba184cbd718162ab407a80d11da10c0e36f8bd8855f15acb3a41c98596400a0c9d09328f105ce003856d0ade35320acc1d118bd0436a498c56819715a48dc887510de1f7c46e81c90a7a4eca048c09102e602c400384b7013e342a048c173021a02c404880cb0536064c6dd92e11da2033406981590cf62b920c9c29b1e22))) (q (ReplayFast.packedGroup 6 0x91c0fd86010c7e0f542eb92d3198a108420d88ad0f36428c4418881102e08bc348871d05da0e5c02d93390ebd0fb60a083eb807e018c132809883ff0a6c47b917682df1ac480c90171fba05bc768806b006252c414d8273007e0294227843903fe3ed430482871de2029c093909b01b6090c3d88ff70f36277ca4385df20350a1e02f883283ff10e403184af013905be358803100d652c4159827300d6525c4d9416d9f8e042e32093812dbd037e11d82ab0bc6521c45688b121461fc4a378001114100c680b8fdd1f32029422780df1da200c47da816d2022094ca28863f0c8240641648fc6806300c47ee82ab0bc60294227823b11421fb43f987f5211e1ebc3cd89e3021505b6a47806a8217430ca43871281bf405c7ee8f990556178c03580a5089e00ec2378141201600e406f901104a6228447a87ed0fea1064851879b198a199c80c86411f8e0b3c77885e51f6a018c04d40df9f3200e480b8fdd0556178c31080ad1f6a08ec45088f50bd21fb43fa850f21461e6ca43901901be4e247e340df80de3894714805d085a213443b834101ab0b3480140ad80c609b44d9406b9fba3a1403588e3014a11d4768846d2016166c3b3406b815a3a147ee80a5089e405c06a8ed1004e0ab409580df0f5a1ea43d887af0f1e1e8c847879b102a278c7e3844f055a042480c87b30256009c1678ef100a6029c1648fb5048a201c04282eb020e061c0d9835700d50426a439595198a17847da90112016184c13384312db1035680b80ad1fba035414d91771d0a0294227846f2016042480c82c9059a3ed48018a452022455419c8ff68213402c2f08e85014a113c084901104be5b4cb4a964128ed042631f802d0bc20f54052844f0be252f48aa863704ce3fdc1808fb503f6565430487f90ffe427c44b87c3107e221c33183e907da1a4439986db0846132c2b3901b09aa1c040cd816f1fd1035680b80ad1d0a3f74052844f08de402c2f080d50212404412f96d31cc65a52084cfdd202e031480c846f201600b402285f1297a455431b823904ce3fdc7da805502123f1c320810b02760b5c778945b050e1e7c6cf413b9fba2bf41e581108217048c09493251de10426166871b15fa044206ac0a508de402c2f080ad1d0a113c1598fc70c82035480888412d29035605680a51fba3a143dc80c588de402c2f0844f290e22b445890a3211e4224aca96951f6a404413394bd05663f1c4f880671de102b67428fdd014a113c7cc802b04a202b423a8ed1269a04ac06f87af102a338a056ce851fba3e64128802b014a113c80b82ab11421fcc3d780ad03fe3b42056c0a5089e3f7480b8f990bc60aac742802b04a222843fa879b290e40643f788110fe621143f687b3211e3894714846f20160fa4211841d018a3bc4094805313e23f1c1648fb5059a0bac8018341072a13bc083810b0fd202b424140c59f323f741558e8504a200ac45087ed211e0b3c4008fc6814b19cc808816d027600fc05285f7018a3894714944d2016176c2d88ed10066035420c81090d5a089c80c823904ca18043158fb511462294851883f28de01741f5805b0a1a591c817410981aa10640b6813b289a402c05285b11da200cc33990110bb60f547ee80c505360ad432340d582da1f2c052813b0bee035435690191fba05b401f822704ca3ed4339901104de08e42d88ed1018a163c25c847f0cae512c0848fc71de23a941658afd1549195e0b6813b007e02942d88ed11fba049c97b8ef081ab02940b6813b0b623b4415a8fc701520a6ca26900b006619cc80880c50b1e1ab480c94791012202c3d7888701aa40f4091847f097116c615c814101e912963d687f1084d04ee7cc8fdd02da029406289cd1da204ec20c843920221774495413b9f3203140b680a5139a3b44018934d1fba163c6b3900b084e1fcc3f786b70f5e204480890c304a63bc409d8f5905da0ecc0fb416d8cae12d47428fdd094a05b4768812b0cae19cc808825f014a17dc4818a9f0d8e2a843568e79203219342cd868920162b5492890450b620c8cb3e46c78256009c052829b056a03547e387a90152423c35688228caf3a147ee816d1da202942529091201619cc80886ad0b36406206ac29b056a03540548fc68b6317dc10086c70d1105b625280a5057205b407a44a59d0a12942d8841902463f747cc82510056029432b8ed1269a21bc8058431202217744fa88750fe61eb444d46579fba3e64128802b026e3bc461a879f0f421e9c85187ef110a1adc80885dd18de1794a3b894b238516c62528e851fba3e6401580a50cae3b449a68673202216c44fa46738d6e029232bc123050604dc77886b7133a4042252ce851fba3e6405284a51da24d340958aa10ce61064437900b083210c432b4673818a2aa42af80a50cb22a9c28a859511161adc33e882f22324044557842521d5129674280a501ea0a6c25284191f323f7435b8657a022247c63744a5814a1adc4549010891710c484840a5891602943e58e84814b122c09180a51da2405c7ee82ad0ce6195c20c8873201610c4808825f094a24b47784657814a3b4480b87c10cad19ce7688027202e3f741568f9904a22aac2d8c7f30f5e19cc77884a5827a3d62245c4a51d0a3f740528ed1202e122c161944d2016227c40d448b894a3a140528ed1202e3f7415680c50b1e) (q (ReplayFast.packedGroup 6 0x4bda0cbc2391f6a3f7480881931de20a6c15588fd1f323a1413e8f8b06de188a0c9c031000e065c0b68129053623dc74240d5a02e3f7411c80d51de2064c7cc863b1d0a09d47524193883e09c40c9409d9fba00c4003901700c208e47e391770c8202747688789288902768bb8fc71fba00c40038fb5202e018411c809d202218142eb82cf02da042c74284e71de1027604e82bd1f6a3f748bb80df0062001c030823904e609c474283cb01b6123c77882d7203102768bb8fdd0062001c7da8061047208bc80882cf02da0274742422fa2ee3f1c7ee8fb5202e01843208031000e08e417680d51026203c4088ef10fe21e3c847889711fa02bc1448e85000a1d8c1178f990b4e011422780f681bf00c40038fb5202e037c8088fdd05ea3b44156823d02223bc41c482be8c1f08f47788031000e10d63158e8485eb037c0308239086a0bd421a80df2022405c7ee8031000e3ed403082391f320aac0b68ef10266263221ac0df20223f7401880071f6a018411c8e8504f60b3c20f8123032e0e2477842cf9fba00c400391770dd1036e7ee8031000e405c7e391770c82036a06fc031000e3f747da901701be3b4415680610472044416182730c1e3a1206fc0611f6a037c1398e85202e3f7406a8ef104720b3c09b841e859f3f74018800722ee183a06fd0171f6a3f7406a8ef10062001c11c8f990556044415e863b1d0a10d422782cf01be406231dc2ab0062001c315c48f10b103560188007047218ac7cc827304e23a147fb8e1302523f1c17988130f1e565480c833901a918ae01880070556178c176881310221fc43c7889728aa07e4a388e852016169c227942c89df09bc75243bb89de0eea0efc63f03bd118677782a11dd105e60228ffb02f20fd220fc0b305664eb2143c4611e6901860308fb481b704a4a2d40619fba405c03090110d7a181412380db050e0bd476882ad0b420afc1678da71de10bd602d863c850f3f7412390170062001c7cc82ab0b420af41678ef102db42742f240db9fba01848088247202e175c3028e85050e036c09184b5095e424480596d30e01036e03090110c0a3f7412382871d0a015480b85d71c4a38a4018800701b63b440958027055a2b3412a82f50ac6145c20f88130b2a1e8c44485270109036e7ee9011048e405c2eb860501b61064253862b281a22147e391770ce5036e0228fdd2022091c80b85d70c0a036c778932512c20a6c159844f02d9036e12380db12bd0a1e74290170bae3f7401880071f320aac0158c6f0b424a243fa82c302522214778862b13d65b4a030cfdd202e00c400380610c763a1435890171fba10ec2d08031000e406421c94a91de20a1ca7e803f058518ee21d860f891e1ee221dc29b055a0aac76894bd1f3101867ee823b048a090c7cc8e851fee00fc2f88e2b1c4e10e431d87cb087601843074701805a0952374d09d11311b6e14d80ee847f0fb411f8f8084933ab476082491c791b1e85086f515a90f7e59f8e0c859b17341ef8a29059919ce32096de8cc72b24652807f168908fe11f8e6c87770eec75c45b184ca098c2d844218402108232bc1850dd1191e94c81e48b6353041e5446188c23b822d6c7330cc9021e01380868b3702fc6d944ef89de38f40938e4289df04a40958e8c894b388c70c84cf1b99123e84e959488c304a47274437886e39fc12d8fee886f097c12e8e72885b0aac806442780c600ec0a084368803100472d825f1f25100612982511cfd0fb656e8251047639921f4cf1905563d4a1eec6010c123eba166c3dd091d07fe20c8400839310944dc4193826a0f420b7c60914be51f209dc20520cd03760a18f5281b7113c2378a452015035e3008e85089e11e480596d30bb6387cb4a40a5a91e3a12035c79b290d0006302862b11462294851883f045e00041f44031806201ac7ee80a5089e11b423a900b1da200cc06d803f0bee037414d8e792962089c80882651f6a04ec80c82cf1de2029c09380d70bc904ee03580db006217dc01f80dd0536089c1328fb50472029423a8ed108da402c0198fdd089e04ec77880a7024e51cc06bd5f701ad04ee03580db006217dc01f80dd0536089c1378ff704ca3ed405284751fba39e416583392005037601888e30062036c2fb806b007e029423a8ed108da402c019847108c2113c7138e2b01ba3f1c15a822704de0dfc09d40dd8152064c06e40db8062029423a8ed108da402c0358fdd269a12940b790190062029423a934d1da211b480580331fba113c86180dd1de202a406d416f8062029423a934d1f323b44236900b006601ac7ee844f084e1fb43f990a30f5e430c06e8ef1000a02a47e382c71f6a08eca3740db859e3f1a04ec8fd1de100c680b816f2022175c7ee803100d60294227805b1da20ab404e901907da3ed4123860502163f1c167823d1de1027680b80a500d600c40b7805b1da207fc7ee82ad2022113c31f8601198a22b4459879b2146423c44187af102e02747da82470bca16b434882ed1de23f1c1cb81c8813b00fc052844f00c60994143809d1de2048c05380da83ff01ac7ee889f0e71016e80b9011089e11bc02d81ff059910862fd8696859b175c7ee844f07da3ed4123860502163f1c15982cd04de1682166c2b3059a04ea1f6c06304ca527a02dd00b202e40447ee8e251c5240641f68fb503fe) (ReplayFast.packedGroup 6 0x4d923d2ceb511191e865d9816516711e7e4c98007146511de5da800718c1119e23b84668f131b543fd478795a2190c5e4476798ba001c5d847638a8e47423b0cd63000e308a39fca51164d1cee2a384f91fc11ce60fb82ce8e271a7c9bf470194220622374d60717411a0e5fa8189176119ce7cd8f488ce30734b9846438ade298434a402b805601c231ec6d30dbe190c038419980fe066231dc1770c57148c67443a7a0b21a5211ec69f074e37943bc869f26a60e9c97887290a8a08f21f8c52307e1188e93f80708c2f289c5b0460f8cc23b622eec4cb0c2d170637390428b630eb4a0742898a1e0a220eac10103aa1edc068965e8b5f391471f45a7a6821fa44769296833f53bc8c883e102b6067cb19459b8812146c2c2818f1c59155660a80071aa913be62f80071765139e0978c1a852f0a5c672419fa32a067a245c1ad030a122a135c56704d513561a68ede891f148424941a18a2605940d0448b8a2647ac0b2915282af080c0ab80228893316c0038bae88772adc0038a9c886f31540038ba8886b2bc40038aa688030d7c200442786be2c9a200c35316d90fb61af8b7a86a30d4458d438986be0d4c58c42f586a62fa216bce4b1e6e096478b42d59c9a112474c42d3a23200aa167d2df1d2d035e1d980d6854b0e6cab642898aca32fa0c6d5ff23ca0632139c7192a4a594a136c39729f509ae2b583fe84d3159c26a423f86d65474b86883481f30d7474940cb819a059406540d7800e2c9c45d8b12806304bc5ec402b8ace4eca013c0070d3206245d140039d0a009c7ee800304be1d9a001c0f91fba035c7428031000e009c0158ef105aa406411f812302563b4423a865501ea1adc7cc829b056e40442ee80031f8d08fe11f82d5203204f41638031159a158c2cb888b105e43f47ee80271f8e512c76881c708ea195407a853b24662b22015c0f91fba3a140188007004e04a4139901905120bcc40987f10f4609b480889bd262e09ac7cc802b18de30d416b826884d70ad484340f99fba3a140188007004e08e407c82a5203209ac091812b1da211d44f580f50d6e402c14d82b7057240442ed8fc700063e62135c0d701f23a1413582cf20210a9607c82d501ad03e611c8fdd01ae3a140188007004e3bc409482a5202203e480c89bd08da0bcc40987f10f460b4c7cc802b13ea30d476882d788320a0a169c46d04c642441e883cb096a0e940f840f99de23f7409480f9054b08e401386a9054a4062168c1850a324a9a144cfdd004e3f1c144944b0caa3b42167cfdd04be00c400382c705a20bcc1e5881304c61fc47cc91c318dd03e67ee901104be00c400382c90b62470c7cc80f918dd09ae06b826b05a20f2a152c26704d60f2c16282899fba00c40038fc7238651b206bcfb51d0a00c400380271fba0914136901104e64064aca848f21460a6c40782f302563b447ac80d71e9509ce356802684db1adc013426985363a14768934d2d2e421cb69423f85a20f32117c5b7045d08f627b8ca8845f1704344419d805a2922083c1071321065e7de8eff099e3f120c9ca0f1e0905b62aa8c5c829b3ab47648e3d148a3b1a084c03f0451041e0038a3081bf004c93a40db857202bc97440d58b3637fa062ce911d8e133c76740ada48e45d2052c23f07da3e8a02dc6830ce1009e013805b0592029401380ad04ce1af2056c02700b60b2401380a500b6405c7ee90190062001c35e82c70876523c7788e8502520bc440988110f1e225c084844f281a122c75940a580b6009c16490171fba029411c8f99055600c400380270d7a09b474290c70ec502967cc90171fba0aac02d8027014a168416190171fba178c15582c90062001c05640a5814a3e62056c6bd058e2e3c0568ef120163a140948dc6814b02947ee405b804e035402d8239018a09941318e850796036c1688ef0818b016c11c80d5202e3f1c0188007004e3e6415285e31fba000c062901880070bb4409880f0fe2423c00140c5818a09a416983ca818b08e474280db1401016e8bb8fdd01be3f1c0188007202e009c08382bf00b60312083cfdd202e19040188007210e402c2f0810705aa3bc44f888b71016423c768879b101e199c178844f024603d2083d0872016405c35e94bd116e3b4206fd0171f8e009c7cc82a51fba0af42d080a584a2094c05240d5804e037c11c80d504ce099474280db13123bc206fcfc70062001c80b802701aa3f748bb8111057e037c02dc2d51de227c4847880f05da0bc40948e850d62016c45340df81aa00c400391770222009c062d019057e45dc7ee90171c56389c35e86130be2109c7429499018a241c4f440a5814a404206ac031000e3f1c80b8f99054a0af4088409d886e3f547e582611cd901862008f811cda09647ea4059864a0de2004c009002603ba013c061047200c480b8fb5000e037c7ee809d01aa3b441568027202205b4778805909de183a013d0171fba3b4411c80271de201641388ea480b3405c7ee8ed1055a00c4003873f1f31009e15681fb0062001c7128e290472016409380a7216e204c40787f10f1e1e8c3d98aab28e201740838f990b5e06b40c7827304e23a147fb802714860cdc3c3819d033605343df40d59fba00c40038fb5202e08e406a901103263bc40cb822f083e04cc21a422fa0223ed411c8f9904f604cc01d89f30832)))) (q (q (ReplayFast.packedGroup 6 0x113c24a8b91094e2e0c204807329f22e642964073915e22543de888d10a2222c87e88890a2e158c07f8073025a440c98080fb0c4e4b240c18ac1097614dc26086cd038501ce457888d10f6222c87e888910c6145c2b18079025201cc95984890a7614cc32284470d1e070c560818b06761e543c88f710e2a1f142ec81710dae21fa07fc563026227fc03c807301f603fc9648183158212ec29b84c12e26070a040c58f0d7a0e943d986dd01021dfc67b8ad90cfa4ffc44e86ed064e0c9418d93eb272248b4102828f01ca1a5cb5095fb0c26599470382e081031af436e87b3074a00ac2b1808107521b541e5834d098a061c2729077197a275c65687d30c663c3a262cb11047a061c9dc8070875314641d285632d862e54145960f2dc61c5c17d859706be2224446913310f646143ae87110d161b4c16f87ad18e6087c3d484c5063252fc31140818d7a1b743d9802b16962a643628b9f07521de411e82210cf2028c03882c31b3a03ec0608633170602047b046c58d7a1b740158a99074a2d2c2b18597172a0a2c444888d112a1c5c899887b0f7a1d74903868b17060b7c25380fb0d8a2e2a36ec6f30f660e940f3880124691b563bc87cd197a35bc58843a9973e25644ae83a92a7d1af601580070d7a01dc3bf922b299e060235ec3a5097e1af40dd86d50efe44b439380f507160c5c9a646d5874a06ec39886bd069a12fc01585630daa14642cb93b5111222340c3936f02b605945db887b230a069c36980710e2a1b7403e8d11195a0fc431590e9044e03d43448f1a8dbb1464567889111b62bfc17b83f10c56089c19846d5874a158c5a58a990a2e165c06682e5111a225443d87bd0e2a481c3108b832e2a04c407d806f04b2331c9649679210e25e235ec3a5097e00ac8e986bd0a321f34446887b230a0d7c38887150da64ed493f86d502b601c456783331a22421cb8c8cac8dab1f34446918511122edc28c93b50ff6236a35ec56316962a642cb835d019a0b944468eb710f603d490384a7170516ce76b8ec30e163b722a5cb071fed043e1d490be80570e8481687b3021e0dbc38d802b08972e54ae38721223d00ae087836f139e0e84087836f0d2a222c88c90fd0e3606ec3989423271e1ecc81688090056112c54d8b5f019a1b5461285b303821a6c369821d02b6174c17e832e88971a54446887b111244cc28b823903761cc43d9902d0ac65c04967868b0d7a1b5436e80f516aa033c22586d30dde1bdc388870f0ba60cd419c8621046609e482a8eaa88972d5434a888922664b3c34587b3205a152c5ab811f18124b242a1844b032a4764941454b8d2a222c417905708820f8422c8659184a152c7f646dd926a24c434a888922664b3c227849516ae1a343478c250f120e9a36ac695111643f40dd8731205a033461285b303821b4c10e821b02b60cbc17d82fd0f5a55e42e946bd8d2a222489992cf2e02222c28b857f000e23e447d8a891f36309454886d30dba1b5424a83ef15262a3c2048ca7102e0bcc7e58dfd13a1043e1d08563021e2e54145960f2dc61c5c28b863d069a0c6c18c8317057a0aec32c94bf00e21b7cab1463dadc60bec5ca872f0e2e0a2c1d0902d270a0c3c16f86950f5a222c63987a92232239a187c6ab2bd21a5a087c1cd000e18f43e68889111a2edc43d9185061e061c1af8a0525724ad45138211105a0e740874211903a1e3c108430f8f9a222c83088d900e222348c2887b111244cc5db85170376508c1d0902d0e321d74345873b069a1c5431086bd0b425cfc187918515ae236c29182f7237e5ce235ec7b31aca0e9c15582ad0cb21af41e382cf1e32011474d473b8f9a145c446918510f61cec2d092b5144e1ffc3e1473b8f9a222489987190eba145c4469185176e15fc61283a70dba1b5432c865d0e76190c29b81b1035e149c0c3835f256a0f5c30393dd27451cee8c2887b06be4ad47058fcb241a111443380f521d22b1a31ed38f0376508c40488070c7a2d3454d8b5f05ca359231ed38f0376508c4048807069a145c34a888911162234899882f10f61d7438a87111dbe176430086d30daa01c431e85a1151224c449a920716a6126c1f78b5716aa1a349b48881107a279482d463d87424e3c0dd94231012201c1a68695111a21ec76f80710a2e1c4436987150c422224899875d0d16222c3d9902d1f3635941d3873b05ca19645a286bd0c7a0f1c16748098a7a1c6454d864316bd201e0dd94230d2a223443d888b2232145c01588070b422a241ae920f240e1b4c5a983ef01ea4d145aa48078d2a223443d888b21fa3e6c61286d30e7603345c385b303822d148438a0c8e772a1c548920707de2a3a362c0cf0a2e1b14433812c8b27079c1d285930e76508a400c2cf01ce087c63147ff90ce4ad23fdc15b2aa51fce12f8d648b67158c0e381c10a7a056c2d98c248fdf0dbc4e747df830e29b23e5c06f00051f0e0cd8fca8f83223443d962e874f15841d340ad8ee202b23dcc35f24b11ede1ac966a81b704dc06d41c984be07223dac5d728ed11261568d9a877301c4224413382660ee2141c47905051ece2e88c2c8f271e4c51345b587ae16d23d8cde51b251ebe00c8ffc8ed730b43b54255849a0952298c53110bd18c62b79336812b40b43938631012a2afa3d6c11f019233623d4c21f0666010c15d47318e62) (q (ReplayFast.packedGroup 6 0x7c4b66834d277601cc59d418b83e25b320afd3f3173d04b6038815f025a4e3c817888d230a14342b18a1924fe2a6a0afd38f00e2057c817888d230a027c0c5819124fe2e7a0c8d02f111a21ec44590611112143425d857f11b21b7c955818f0e1e21dc25a841b1709062e038872b02bf027c038850d0ac6062ca9d834d02be03fa0c5c09f00e2143401285630b2a222c830818b1676236463d418b80e2027c03980fe82d716f4166403d807e00f4199408b873e0cbca6a833305fa0bec10d891b0f2e022c1188abf05c20b64306865281ff009407f415fa3aa1652096c025263a2a1207fc7a116720d7c9da40738e32062a02ec1e3058500962c7815f00ba07dc01287b706e63cfa02ed38f00e614643e6888d230a4104012805d0efe555a02ec0730a321f3444691852082017403987cd111a461443d888b105e057c0128aed030e0d7c688927f1a3201c424d964b0a4634ac69193cf1359017603987cd111a461428c904100e61f34446918510f622245db8025039a001c07f805d030e5cfc64a81b906be289c95c92b520621f7c108822d105a0e743dc405d874a01cc3e6888d230a21ec4449133176e00942b187192d3606440c3875d0d160174096828b2a960e1c11682f706be0d1a096d73f0b42344451392b9256a4dbc660815b0c4201bc36983f10c56431202ec7cd111244cc38c875d111a4614b9f8187112a1ef4445911921fa2edc28c80250ac615fc06686730c6243b4b3a81c10a6e06c40d786d30bbe19740ad8161109601740b5811f080e4b2481d85431b31017630383d7030e1204207812d03364f74940878b0d821fe402e834683231f34445906111b201c207fc0730f9a22348c2887b111244cc5db815f004a158c0038aef0e32061c3ae969b06be289c95c92b526de056c310821100de1b4c402881301fe2b4c14282f105163eda07fc0730f9a222c83088d900e2223443d815f004a158c14d8f9b15ca15dc07f84e31586494413f416ba30a214468e91470aee066468940ff8a3208e41b688910e2a2b8c310852307e218ac27082290866018205ec2911f4101ce9c78072812b36e403b4073874206ec0398727071a40b4012858d0e6250ec3bf8cf70f660dd44b9912f126e276c05e85d30d2e4eaa039c073012a36e45cf409580e602540dd815f1532009420080c300e2145c457888d10f64b8c37286d90da61c5444590fd111244cc4ad89570742163c07f8077172a0a2c2a287171f42281c27184db0eba00348f0903b0a4642ac97b95e3000619fc1e38ff081ff158c2bf80cd266e070429b853d036206bc0ad816b0eba1a2c300819101fe047c9648c0909f2150c26d41918d1a4a040c8840f109501ce0128b6f16da009438c88af111244cc967818b00e21a2c4459119074206ec2b19675190219643698073169e2e5414590970a8a281c16f89eb09c501ce012815f2e022a2c49e89390ce603345b2849507de2d9c0398b62831722bc169888a82e31dfc3a7415f82e226d40af4171a71e057e0b885190f9a22348c29041004a12fc0b887cd111a46140af85630b1e001c0c387b70c2e4ee49b7815b1a121b4c2bc8cb309b505c6251815f097e001c0128b610e4e06ec2c6858f07562d6482884f902221edc1b980c316ee15e489790d5095e02f411a82a282bf057c9cd815f097e001c5be809516f5057e01284bf000e2d846878d0d0a321f3438c913f1112222c1c98115226644643ae868b05be0a2c08893f1026312bc68240ff9722025628b87fc8057164c0384025804a00ac2c7809503ee0eac5ac87b3036e2e541458cc7205a13e40ca82cf1cbe1cbc08f821f05b631cc33682bb046604cca1b96c909710256012802b0b1e0eac5ac81150f6606dc5ca828b205a065439782df296e230434b4081866257ac1974079a122083a012c025005626d2012c02b0b1e1ecc1d58b59036e40b427c8195004a01e47ba931d012a04ba03cc0250f9a22348c2887b0b1e00ac5ac819509f20eac0db87b3000e04443c2927f025e5ce44d6854512360134023934c804b163c0158b59032a13e41d5902d036e06ec39887b3000e145c4578889111a21ec04087271eea0e341c582fd00f200945bb80958dea15e47694025800e00ac0888b7301a60094457888b105e222428b89451282060c2bf84bb10ee03fc5b8849b16ea4d8c32c809481ff158c94f83e31246102c206815f08ae1b5c3718cd0812b001c015811116e6034c3d98563093659945ba844108ae0f844bc86d1007e3c6a03cc3ab03761c9c1c582fd000e2d640c181b70e621ecc24a8079199e2dd409786d3063612ec9078ac1168202545b840818056001c457888b0b1e04443c28b7b1f363d645b984af03ed01e65ac84f9075640b43d98257095e1ce2015c02b01020dbc1d28a1d23a601e43f780fe82370e9450e87b306de5b0c22540ff8f662564225407981020dbc1d291d3021e00ac03c87ef173d01e6040836f139e02041b783a523a600ac03b8a1d2e4e1ecc2b1858f12b22a640dd80cd115e22244458895105e1ef403c80f5171603fc24d86391722110422c86591e360a9c10d82950c8e03ec1638d69025903fe5c58863170603fc07d811f29e62e4207fc95909724b2428281bb0f661a8408d86b90c8e086c78d407981020dbc1d291d3005622bc44485172e4e2a644ad89570602) (ReplayFast.packedGroup 6 0x43a1d4c00b2a750e763bd9538864f002cb664319adae024216dc4d117810b4e28b933125c50a5e01280908477163c05842318b1e02420ccc01b001e0804102959701e219fc15e40e5a0ee2ca2005c0e5013e0b4c072800b0aea1e0411d917a80170e7c072800b05a64ec40cc834d2de250e411882f7002604b4617896919750946191962480170b4c005823b86365b8a005c39f01ca5bc4169823105a607c41e680e50e4e002c7c6807120a20a2ca1c92431c5e0c5c15d840526761ad4128401380262f12072c0e5096e0e7c14583872d86039416982fd062e0aec15e823b0f060f64057867f13d2127c090423b85be19e434b40bd88da233200cc0190179039618c82db052e2e6c0c381bb28462c340cc8cb900fa29e41d0828b070e2e54397959105ee0c9c816834d06ea08c418b82fb256a01c415d80e50f9205944f48bb724be0d1c724823b1c8d0b6e14b832706324e3c1d0828b070e06641a68375046201c416d91dd17390cee8c28e9d2e72148c655432786320a5c1d0938f183e3084145838703320dd416dc28b069a08c418b8071057a159c16d42d7830e0b5a18cc297004a06ec9c78199069a508c18c8327178e2c9c557807d05a608c49328070864f0e84145838703320d342b0837504620c5c03882bd05b7196416d43198376508c0128b2918462f24558830b9ade1a52151c5611632145caa38596852f4e3c14582a3052e0e7c1c3834d06160244118831700e20af415d85690cb2030416d8c7722d22e6a185c34d1b2a31e45ce9021030a34dc8c982311b210a5e5d8839f070e0bdc6108c1f069a0a5a151c2a300e608c416942f198462ecc9438b2685af0d1c1fd875c85470e7c145838705ee4e3c1a682a3271e0e7c1458387069a15841698231062e01c415e865905ae0b6e38c86df238e3b7a16bd35b16510b4e0cc83748547308c4b48bb2852f063c1cd918d23450a3e6dc8bea851b2cec6c28c5284a732ec6178bc5232e32e2009d4851791002e00e80130016006414742519de60b5c12982511ca106f66498b49178a114465c419988ba0dbc0cc85210ae20c2c146872703790a360cc830b08ba0dbc1464199852e5bc414b8d7b074206640dc834d054630845928c1f0a3e061c37092f9167a23143458bb705164c3caa542a3852e0e840dd819903720dbc22e82a305162e54a1193d7140e1cbc69685231b72300c6888aae852f0a5c0cc81b9271e0d341528b1317622ecc5da851925f21b842b0871927922cf446383930d164464aa587350516098cb8542a5859a145c15292871b72308a166cc21164a4f2c60f42a596520a9459342a39b722c9a0e9c3c71e4906661cf8198837b06f4151419983324e3c0e9836f01610a3680e943883a706e41a68297051a0e8c0e982a8851b4e5c14641d383720d340e9428d852e06e41a682a9052e0a340dc834d03a61cb40dec28b278206f41c3428d852e06e41a6828d055300946c28db916710a360d6902d052e158c0dc836f08ba0d340e9872d054613d427c850b2d1a222c87e82a904c609bc10b828d09c60f6c145838d217601b407d96c48553071c06093be83a7145cb46888b111a43f443d81d3235e057a151d441216a140214bc39f033311742bc872706de06648bd90491f1a0a5ca0c8234852f1c9c14b828d00864efa14bc579209252fc9df41998e4e1bac0cc41c3873e070c041812d004a163c1e583c903e2095e1458ced070e095c5f9823484af4efc988813f2a0508d69eb82172c4a054450341c3873e020c09680250b1e40b41e481f10516128c1c380c9038628b436593330cd9070e145838727ae40b41078a071b8a054c0e1420f85164f5c27190a1041d070e85d94b714364efa04ec33303860cba041c083013a08d41b7812d271e0a8c8cb8b4d0d2a222c4468f9b10f62e34903956b170908d604e812d04630e7c14596e32c1e0c6c18c831709b6138c15e82bb0a460a0a04ec08305b6163c012938f073e0a8c1e481f1232e1a544458f9b095e2e32041c563013a409c44681ad01060d3411a836f0a324e3c11882570b42465c3c3425790f60d343f987148463158c813888b21fa0d3411a806f05a203ec12b409d810606b409680250b1e463c168839301f640b414596e304620b7c17e81f1061e5052041c0830ac601bc16640838b1e0b6c01281ad231e0e4c1e481f1270a4e3c2b19027111643f416982f1013a273c04185a0813b3f2c0e382a9053e0ab47c48fbb1fe212bca0c40838ac6409c44590fd035a020c14b8fcb038e027415686b51fe10a5e25a829685e30b4c2b19027111643f4b1642db8b1e0094089c39f2d864e14b66828b2dc607c425182fd01920c3c08942d38ac60b361af82348547465c5af428fa05a2bd212bc1ad0ac6163c00181c7078e45820f1d02d0e5a078c8c0891a846b14640c2859084635b8cb07831b06320c5c107c4e309b64efc98885f50a463ce2071c31d01c613820f1c0c9022e05aa0e1c31d24e104b60968073024600942c793d083630b0c15f822121c106be50c8ccc83330a2c6c340ff843e0ccc47382bc80e701cc038902f0a1a04b407f8199271e057a0ccc071205e223443d84d5025a163c01281918246062a07fc88d230a222c87e888920fe06b40b28185255a4444b8d407380e204b42c78025024607c407f8a6700e204b42c780250246))) (q (ReplayFast.packedGroup 6 0x2a841fd80270d321b7caf041b383662a845eb8b170a32166444691852e7e1684446918510f62f5c088851906be1c4495a86d300de06d403b8db9179606e43e041b58efe000a0d9cbd7036623945ed41b395422f4c5eb81b317461a7c1d88bd712da196cb57835900ea223417a887b129e3b7c5e581d900ed06ce1ca968a81bf01fc3d2943e80eb01d45eb81b3154207dc180851701be2c5c5e89029141216840dc8a70836701d45eb851715422f2c0d98bd12d3e223443d9185162e289c6dc8d1125c6056c03b9215179d06ce03a8aa117ae037e58b8d11075101d6003802502222d6c03a8cc908a20c6403b407580ea0094003811116b62b6c1af90e919d603d40678950809f0094003811101be15144f689ef074246fc9eb9181009e067e14a8d30809f05dc1f9862b0da6415495f806f009d037e8748ceb0ada033c29197390fb2216c0e0815b09ba0f8482b849b19e101d603a8025000e04445ad8adb19c201fc06f83c71ef23a1206fc02501be125467840df804a33845ad8adb0a3e061c74e835f0f92382c5604075804a33ac07a802515b6033c003811116b6338403f830113da27bc1d08a0b030e3a741af92bf243e1f3c36985a10f7606e49898e3b01f6037c01e8646804f0bd401384b7033e1e6408880071541009e17a8075004e43c4088407585ea067c03a8ab3174607b4003811080eb0bd403a8111033e12dc34c8aa10366465c56f41b3833e12dc484823c80eb1a640038b1700ea436c5e54075800e0bd40c2896f12d614842b8830109622f3c1ad95c521ce01ec03a97390fca14a40da81b315cd0d6e3ce88d1230a20d43e48bb720fe147c0cf83952cc647bcb2294470f71067e0cf835b0222001c1fdc4b1179d0ea68748bce86b7067c3ab835b03d646920cfc35b0752067c8a08b2d0a4215c421585a10d322e8c2288c3306de16220cfc111000e2c5c088836b00fe0ea428d835b07d2127c61d8a63033d0fa62b88777095612621d4c35b07d2310c3cc83a887d30d6c1f483fb0222001c5d143fb86b61e0c87884ab1e9630e48a48ba287d30d6c1f485210ae21a643cc811107df141c89443e9965a0fa43cc811087d3001c58b43a98222001c5ed435b875206b41ad85210ae21a648cb8b5f2e721f94abe849f19e90ea61ad85210ae22c5c2498bda86b70d6c088849f019208f21adc00706b60d96af68bda86b71a64af788ef21fe23ac8c2835b039a048c39980d686b70e640c2951b19190c9e418883710c64574a3242f580e204440038bd485e30a847df8fc50e163eea16bcd4b000e302a166c9f9000e25d2154c9c7000e259a152c00b013e411a12bc3c704ad0a3eb3a865902864832146c71927cd05e60bc80f484af0fa46b241c38e320e9a099cf1b116a2c22071c31f01c5044e843926680334944859400b8386006436e81c3001604cc08941c38752070c005953b0122006404f81330386002ca9d82cc8387006404f828f001601cc0e182d72d9a0e7c12b420f81222f9a0e1c1c3054a4e3c04841c3854a4e3c0998019013e00940e188af06b62224154907f226631444e18d388387002c00c809f054a0e7c2b1802500e64e3c0e1828d165e0bd49b793b50da6056c107428d8a2e00941a9925705190a9614781330032027c60f8bc517ce0c9c9c7836518424f241c9938f0266006404f800b2e4e0a945d8428f8032002c2ab8019013e04cc9c782f1051e36e415143d983da562a193c51f16490a8e1518326875300640058556873b06fc1488f5a86b72e6c5cf92dd16710c9e5d28be7215e2faa17ac35f00162db40e18b2e85530d9cb4782a8847715e4adc4235933604b453e418b8036003c078959680330b5c3bf801882373d3479a40e59dda16bc094812b1d1d030e69c928718a1006609980e50032046c00c800b0225006600c800b01860e7411d40198016030c2c0801917d2002c061839d18462ecc59385dd0e9a01c2061c2d70ef2030c04880c3001600940c540c381ca1de4061801900162abc60f8be905ea2c9ca528d110742300c8748c0d0abe263c3eb92390da60a2c11a40c3803201c419380c3183e0bd48e6432797d201cc69a401982660062151c39b174900661cf82a3271e0064048832700320cee01281f0803300641cf82a381ca287435c95c680330a8c07281bb0742066400c828b0f662e543988fa10e5e00342018a7f0ba50a8e9c782a3059b2ec41668be685474e3c2b08db90a2e03fe5f58a191749039607280ff178e0a8c0998cb8854700941d481bd986247fc65e40ff826603941ec938f0ade002c151835b004a275456689d3197606f41af871923ba01c41f783932dc6583c1458d1505f60cec08c811d0f5a23748ec80fe87df1d7c4e088ea87b303949c78bc50ac2002c0098db90c7a2ee21adc02516910b5e005938481cb04cc07282a3004a0b5c1d2800b0796066468a94390f66024417d8cd90d7231ca16bc3d9054707c419340e581ca04ce005935c81cb0c9c00581f1074a03945568b2500fa061c1ad8133256a437c3e48247176e1862099ce6b051634546d281330af9039619381f107520e9416b80e5164e01f40c3835b141234449318c0d0852300a072c00b074a1584072835d0c7a0a8a16bcaaf1506039607287190a320d6c625888905162edc899838705ee0b5a072cab11846158407243d98016) (q (ReplayFast.packedGroup 6 0x440114073a52e20ac3dc404f895e00ae25b802b171a35fc6078d812ade0094692808318d900ae25b8211005635f4606802503b100ae108804f096e302c015919718d100ae00884b718160d7c8ee802a809f084428f84b70016009c2b0804f1896222c446818706be44648c2828f034e0f1c3e5404fa50e013c5d58efb04d201c2027d28700e61c64027851f046a09a45d587cd06be223479a83a71e7e21ec8c287ff0cb206e40da42698022164a11acbe1004a3122108c4b717122e2c58f8025232e2cca0eccd7d181a445463541b58016009c0418f530cc230aa0d9cf93085a3f520d7c00b269a009a0c5c28b004d0606277866102d7315c0038baa820f0b1c0a340c9a45a1eb204dc67d004d007eb61809b003e27e44a1836712fa00948fc89a88137007c00380c90136145c08388c912c5041e0b58007039a08141038107133105ae2b0851704e5041e1c8896281e714c429f409b8136001c4ca409b81e6026c003801f133247fc4b140f3840a081c0dd85fe8137007c0038205040e0e44b038962803f5b0c2e78205040216fc10382cd020e037c0b5801f1e0a1d1404d86ff01e2003c00d870301e505ae00f96c3059a080410395b51e0903ce07b8143031503c610282012b2e4f9401340df857a2c2401340c9ad860b3204dc5cf0b7e072c37f401d8202210cabe4017802208149d440118192128c008801d002e272c07880f30b7a026c01396350456037c0aac6b92699026e008801d002e272c0788cfa8043002c013877f2279005e01080171472001c4cb4017804206d43cf89d90b9a17442de801714523a2407d87b303ea026c4d596c71301026e003818912c9005e0da80210f0a27640c089cb0192004400b81af03ee126c04d81b310f900864e580210016009c2e585bd0d123aa40aa8a7913265bdc529415581e60f6c5a881548043004401085d1003a005c0ec8997004a26ec8ff818f150205acb5e41d983b2032424d84a31306240c688892683b3002c0648011003a0764754849701dd07660648495004a002c01380110b9616f434481d90456020cb7b89ae83b3002c0aa40f3836a076406480f30422272c11a8a39145e289436f89230936288a11ac007046a0844134851720be1652134c1d90aba1584535423583b20044010801d002e265c36f898a84231e7c079c211132608d410889d90192126c4e580f300e24adc4c240f38016009c2e685bd03b21be400885cb003a245c4df89cb01e61a2452080d10c1d08d60ec8997042308440ec80730df617342de86f90ef2406a108c1d900e629e403885110df608d4497826883b3076400381b50f66484ca6481d9036a1ecc9098071046a04b44db92db0f9249fc4aa41d9836a1ecc909899b12ca47fc4c941b5893e03220b5c0fb02d506ce00395a7130506be4a38007124d060648180071229055678d802682230a9c07ac2bf004d037e0998026812b0adc9394077858227840134075872a493a027c3670dc2137a013c1b3004e013c03a80b103661cb40039353022101d60d9800702224ec40d9804f004e0242027c0270366001c0888025025a013c61980950af21c9ca0d82d2809f06cc28b968d111a21ec0038111025a009c8ff804f0af24ec46668f7b0e4e506a027c1b3004e158c28b968d111a21ec03b92f9000e044409689dd047a06ba013c0270366001c08880df16b60d7c0278075187e4ec40aa8cfe80eb013c01380df16b606cc00380750302001c9bb811080eb06cc0038111030e27b44f786f500ea07642d0921f19c20e9431d82ce809f009c06f8b5b06be06cc03b91dd05ea06d403a8187000e044410885a1097e487c56d8ce121d203d40274211800e04441b78f3e80eb06cc003811103ce01d20ecc1b3000e04441d29541168e01d20dac02701be2d6c1af81b300ee477417a89ef000e044461f9197047a33fa06fc3010366001c0888025025a22bc446887b03b206d459689a51342061c1af9031276a1b4c0ad80df18860e8cb2787790b421ca490f83f1186d037e0d9802503b206d4596835f276a056c457888d10f64ae48c292b52062061c003811100ee22245db8517025a44fc1088393102621ec95c8621230a4ad4037835f030e2edc28b80df0a8a151c8df82f7068e236c116836881bf21ec81886d325720d7c8c2857f02225ce4271852307c230dc06f8629088a0bac2d0836f1bf1076600381112b0a04b20dac0070222020c03b40278366001c01384cb03023d640038783022106ce0da81d9022252ac0d981d9022206d41c98115072e2f6c0dd872d0e2506d60da81d9836607645eb84bf17462c5c943938f17b5076625b81b2836b04440da8bd703b22e8c58b8699004e5ab41b241d98ca206ca0dac111036a2f6c58b9643229906d60da807703b248fc5d141d9ac0e04420dac1112e022f6c0da8b1706b207644d1869483b3295417b8187068906d6b038ba2836706d45eb81d9174647fc5ed81b3271e07d20ecc1b3036a01d4ba981b3036a07da0d9c31917b607642d881b2863306d45eb835b23fe2e8a0ecc1b517ae06cc0ec811106322f6c8ff8ba303764fe218cc1d90ef204420ecc1d9036a2f5c18c8bd10a2e27ec444913320fe1dc45ed835b13862e8a1add75b036507660da83b3036601dc3c281d90312196c5d14319892a06ca0ecc69d0f0906ce0d981b5962e) (ReplayFast.packedGroup 6 0x1c593839701021df429085710eb2001c24997390ca623ac25b875f155e1c5c173859081030dac2908571072e42541de4073872e0fbc3be80070766059c2738b2306b24a5c38c851f030e01cc47488eb247608b488c887b230a209c31095ff2d560d1436982f70102056c0d2806f049a12b45e14167872e09b43ac80070efa2c9c1ac911b0ca626540b38aaf075610bc1de960b05ce2f1c0c585910d1a137c208826882cf001c0b384a11829059e09187590b06059c9ba86510ca5059e0c38511097621ec8c2882710965aaca8694db21ce1ee420486e302ce09521f7c77d000e12ac1f783ff181a3be458f43ef800e12ac3be8c0d000e12ac290857107de2c7a360c39b06be3a7c0ae46bda32e2be2351cd3d000e2ff2350cdf70d3337fc1508e1c8d1f044429f80de8d1b170c2db8a7e81630c0405846899806001c6a1459b8202166a343c06d004508c63bb82308cff379c70e82ab1bfd19f62fb934c8ca70ecc32984768cf33a0473682ab1cb519be0128bba8cdb18bcb3e465d9b6237ec708457d84de15f232dc1150c31194e00387590ca62ecc32e865b1df20ee232ec7590766588232dc0070c9e2eca329c007076611dc5d981f31df20ee4327c5210ae20fba323c0070dd22f12322caf7004a2a9231ece0f218118ee1399609072118de3018af107c62bca127c24f1cdd0a365fc8bf717de2fd41468bf084b33dcc31b82591efd040e00381031ab111c623890828c6f097c7b9461d882218741b4463384e65a22315c0071505188e0038b288c331a7c3b64617a3fe343a309c02517b9183e19c8fb08c1b5bfcb36460783760eaca1441dd85a60772300c007004a357a2ffc5f7044e10a22edc5db084a095214dc6b305b9030e0618b6c80130a6c00445df85361c1a17cc29b05f10e7614d8976804f0e7401341138536044a11dc23b004d006614d801882670a6c09945dda872009a0ccc199004d017602e8026813b0a6c04e40bd817a009a005c00b004d0206040802680f301e4013422f853608ba233c29b08cd174e14d930a861f0c3c01341a9853606a20abc157004d174614d86d08b9f0a6c7304179853605e22e6c29b295d172e14d94ba8b7f0a6cb3f45bd85364b821a1c29b068516d614d8f20895b12b401345b18d86009a21fc43f004d16be67d80268b4324a4013452b8a56009a1d4c3a9004d165e62680268b2721b40134591972a009a02dc05b004d162651680268b030a6c957457d85363f022b3c29b2269157614d8e0289b30a6c26c4557853645522a3d16f004d150e14d8fcc8a7f0a6c9d6453d853623f229dc29b0f5d14ce14d8cc28a63425c013452d853622fa294c29b11ed0da61b480268a1b0a6c8ce450b85363d2a283c29b24a1141691980268a030a6c31b44e5aa96009a1fac29b07e9138614d93e089bf571c01344db9292009a26ac29b2ad1134614d959c89970a6cab042bf857e009a262d4d9004d13069ff802689330a6ca584497853652f2244c29b2649120614d93e288af0a6c8b6445185364392225c29b210d111614d9054885b414c01342b98572009a10bc217004d087e10f802684570a6c11542b38566009a076c0ed004d0ad615a802685270a4c0134215842a009a113c29b044d10a633f802688370a6c34440f7853603da161c2c3004d086610c8026882319e401342218442009a15dc2bb004d0386070802681cf039c01342918522009a207c687004d103672a86f129dd03ae0758026836306c4013440ba70645ea203c30102b9100eb788026869f20940e9c397068903be005802709c2100a004c00901de0adca694197a9fe065c1509347200d0676138826f04c60dbc22e829b24a20d3c1e38f51078e393c1e384cb1e9e067441e90a31132074a1a7c29b1e42000a178c77f0016009c060800d2699046e6138c9317724b7464a400d8016009c203800d0bf627f437a9079297605c43a2920d05e2046c1568f531fca0f1419a8ffe8237002c013920d02360cd47e442f1801a002c2fd94bb13fa1bd483c8ebd080e00340b88745001617eca5d8027241a3a6c1e283351d8905c62039384801b101c0059087004e00340b885f70caa089c6658049219e1dfc1e5807106f60312112c34f2cba0bc4111cff10e164032006c00b0446003411285bb0822490c17f9598880f002c84388bf0e0e102c2088977080d102e00588bf210e1c1c8678071062e0e7c8df917b078e29ba062d16329fe031414f8eff099e3ef2203d0cf0016009c201c40100e10d3eb2e834f1f951006a7f80c5055a3c3480384cf20290fee00583f1004d0fce00580271e36050c1f8cf531e320aac79a419f96322db45b780251b5105760d681850a3e160c1af839b0a5e4b6c9ba937b283e14d438f871d118a057442587110e2a17642da40118022067a11dc011047506c600881b081170044045423d802208f20abc01102ad02b600880ac8277004409d43db8022191a1d4c0111bc50e8600887b080b7004402d43958022336a1c8c0110e510da6008866c86cf004442a436580221a8a1adc011190d0c660088abe85eb0044afd42d380224a62167c0110e190b36008891a85830044b3242bf802252da15ec0110c9d0ade00890ba854f00443f0428f80224912145c01123b109ce00889c484d300448334211802241a20ecc0110cdd06d600885d28047))))) (q (q (q (ReplayFast.packedGroup 6 0x64e00581930a7a17440dc86ab037a195413282dc837b002c0c985d109d206e6005819314ae04fc2e883d103b6470a0c9c00b14ae064c1ec81b58d72000a0c9c1930016076c8e183c72435064e00582a5045e13640c9823714ae254c17c81db0aba19349c784bf036a17ac221802b0026094c457888b1f3606f20c9c00b05f2076c2b3836f0372115c17f819286630cc478280c289d7470c005426184c2395a274c6b901bd0c36199830d0185133e227804e895b0c0418290cb06190b4e81987eb05a50dd66ef8dc3099e378211ec4ff09f61324343406d89ea13e403642358bee012411341ed83da505a107c2f92ab107b63c184ab001607b452b935d046a083c9a6423583da12ac0058a5726ba08d43c1934d00160ecc11e803115aa1174006852d08020c2e32685f7083508f600585210ae216d41b78018846b12ac0b381110bee083c11a84b11dc908d60b3800b076600c456a845d0a5a0312107c00b064a177c2da845c833f07545ee40c382620e7c09880c30f0624ec1e54191879e002a08dc47514ad043e86485be818704c408d81b9021e0644061411b818604c4005810f047a046c172812303e23cd2087c131033e06e4087820f026206e40128b191f2e00940c38519039a04c400580c30efe2fa4688835f26b6312c5ef80711116126cb25882f17c6285411a419f8262030c1ba87790efe083c012819f17720c2c5f4437582620e941ba83ca85471adc136423d82621de46e7413183aa04c468284ab1a162f740128c450c2e07545ee81311a0a12ac6858025188a06b4061872d21a21a7cb4483ad1a1a1c14321818b1b0d04c60ea8131047a342c3bb809117b908f60ea823d0c26311211ec1d517ba1854061413183aa2f740988d0b004a030c0918d788263127c25881d51a06341c5ee80c309563414067812316c201fc14484e91a1103fe34e80ac818703fc11e80c303aa0744b848c4481ff08f406181d501fe342c0f481d5188a2f745b089f72bda1b0468740ff81fe030c0ea818b0262343c39683ad2c264c7a098c0c303aa2f7401291ff188903fe061813103aa2f746858025188a03fc1518d0521a2185a151c1d501862f74457888b21fa0094b7a8c44826312dc11e40ff847a12dc0ea80c317ba343411e8d0b0d2a222c7cd8130818708f4151938f096e027c0f3820f0186067c2b0851901fe12b410742a3847a12dc04f94150ef20a8c04884ad801600940cf87cd0186222c7cd804e85472facb4d8ef7054508f60ea8ae1001608f455a84ad09561e0c3cc8ae51546295c30184b101a62b8c1f184eb15da198476596011d8d13ae3018ae515c60f8c00580d309cf568c76344ad847a2ad45758025154508f60ea8ae1047a2bb49d88a8b15de242c3608aa2847b0754570938f1546024455181d515c204b48cb823d15dd0d9e3a883670e9d12861cb83bd106220dc899915d09274f7c893442b885609a20eac00703aa124c5d284a117ce20ec9098be8894357b40eac00709262e945f5839909422f9c255838f17c212b424f81e103aa2f8a256c38f000e12c45ef84ab17c2124c5d2839917d2169c24f8be28943001c2734493800e12842498be7095a139e5f583971632146454a8be90e4e5a643b285952b9a157c36991ed17c112b600384a106b21dc45f4849317ce295458c969b05ee061cb368889111a2edc43d9185068e4ae4873822d049a1f7c5dc44a186b25a6c7fb4493800e01ccb0b42af831e0aba008c2050021078e1d681e280b3003402c442b8b8e1a320cec02d0bb5044e0ce800a8033044c00c43ef826a5d2a06dc04501b50d8610386cb03690c668c0831882170a8408541a7848e25fa092c4c90a75035e24f84b1071e001c25581a701ae04940038cdd1df22ffa092cb23163e2c741f1850f024a292a06bc1a7071e048c00383b309560fbc0f7836101ae2c7c2158b1286c312c41c7800709560d845fd8f3117550d86258838f00e6001c1d984ab06c2300c21b842b83c20e640ea4361800e569cafa854d06c23d8a1f7c00703760fbc60d8b230a3e0dac21543ef834e12c41c78073000e12ac2498b1f163a2c9cad1872707c60fba249c513071e06ec25883b306d610ac66e868888570e3c0918073095615d40f0872714ae0b9c3a886d320e60e4c1c590792699069e258838f000e12ac5fe8c11180e2c841b59409034e3052092c871136221c442e886b10c60f8c2b29057024a53ca1c7c4b7071d1036003865316250e3e03980070956124c55784b1071e180cad18073076612c421a84ab000e13ac554438f876612c421a8575000e2a0c47f84ab00e614840e589db081a0e3c772842b0dea2a7c501869b046618bc13d88930032026a249c00715060dac249864f0c05124e1cb9260885f3904b3743678e460d9a1f7c4db05ce3f7a1c7c367051e1d4a0d3c07f0a3a0e5c0c383572e8a069c17387c918ce136a15dc535224d0abe15785370a6a14ba157c58310964dd2136cf1b058506c61b481b082cf4f9415d40818a8a0e3a039c77d0eb201cc88d8653072e0eaca91407380e60fbc3be8007164e02e458c4073896e0e5c040807302ce001c54184ab07de09b494b88e911e2446441c960b2c22164c32c82ae84db001c5418cef04ab0b9c52b8eb8834b14842b884ab096e1ae42588b0101be164c4308f1a82cf5bcc040c0730efa) (q (ReplayFast.packedGroup 6 0x139a11ecaa504a6180c11e8afb15f24b5c06a423d84a6180c5528247047a2be2129c25305322bea129c645053e08a4129429f8eb20a5c552429987d21912129caa5004a1d640588ae10c8a090c06a80250eb22be40588ae109562bcc290857109861c642c689112e7223ac46e875f259e4fc41c9868b09ca127c2ee818b05f60bf416f81d7023a04643d68a130516588a05fcab715f6035405f91ff15ed02fe5528afb0d7a02fc0f0424781aa180c123931d15ed091e06a96a3048b1b4c9fe42298a421bd4b1c8f7702ee08a205fc77d017d090e0d281ca847b4b1c06a422989624c9c1144235954a22bc57b422f8ee6553a114c77d0e9d06e618a81b883fb01142e941bd9bda0cac06141b9954a03445f7419386ee03e47fb417f8cc2198a0a6cecb0cc205320bdc4ab14ad05c62de830c82930eac9eb4131865a030a07ac66f193d03be8068a45200d036e7e98e6d1faa29147d140d581aa020e0778a8301b62a640128a851b72020c54540db81aa036c9d88a9a81b7036c54280f523fe2a5a07aca83000e07b454640ef83da2a5a06dca83000e009454683c3152d03563158a8c817f02fc33a84ab154a0c5452b84b1086a035409880db2c0218dc76340db896212ac37a8ee481ab12ac52b830102c63a4486b84d125ea3b1c1518e3d084a462a05fc57529d1023606a8925011a145c05f93f31201035605f808d0afe12f41eb8901000e244c28b818f10ee222434a93b1124102fe0468905004a2402046c08d1226001c480408d923a240404689250b0623ec05f89210a3e061c1ea84bd07ae1efc43c90610f3a134c30195812082243205fc4ab1202002c0108a572dee2462046c8fb1202147c8a08905031e16143bd88f307aa12f41eb835f0a4e267c3e486032082485c1d185710a4224340ad8df5072100de2618037094e2b52033c5d70c0a042a01bcdff01de00dc1918e0d00ce097412d82431c3637cca478da280cf02fc077808d042a002c01b83290986035420c84a701de00dc191808d017e019c7068659000e0ed470c8e170bc2036c07a81711b66232c05382cb1b7d036e6ed82b301b60fbc6fb8e131b7d036e0bd8da2817f153c0778037011a0ca42a080a981361d52033c08d015237dc03382b91c3902a604682b51c39019e07780370646383410080ef006e0c8c194808d042a02fc14080f5001610646ff806706b2036c35c825d1c65019e1008c7d00ce523c70c8db31b4638846df80330152096ca3c94b3186902fe00580bf1c1a0d646ff85ab01b7130c06ad4c51c4502fe14080f518fa10e46ff8db31be6368c71080a9048a0e02046c08d006e02fc11a80d51b6502fe27e84f101de00dc19180bf09f610f404681931bee0c7413281b901aa036c3c640d59b4237fa05fc037009217c431c8226811b00dc02484a7040213ec278808d0d42599c0598137028208f421e80ab84ce125a046c03709f613c4046817b0879023601b8639046900de6ff80ef045e0c7c20c8201099202fc06a8df702fe00dc34c808d087200dc34c8e1b1c3a175c32081a707d637ca01bc201179a07f415c8655093209946e68e191c3638246df8df3006e0f540a480ab0532179206ac0d501dd036e356861e817f03bc05f80d5837a035205fc0ef045e13c427d843d017e17ec1008db304521a842e58c7d01b65c3a114c0bf1b6617ec10082b9045108be7118dff1c3205fc20c8dcd094a279401b883d108e423c3d3822f0286376a117c4c30c0606f402284a7083208bc35085d305ca1ab46df8c3505ba0fac6d1422f9bee03bc10084fb09e20ae41108e1d13e208a46df8bcd087906f6253940c811b023415f417f81aa03ba0b8c5511b6503be26184f1037a05fc0b8803f04a6138426a857d045e1004077812f033d08be32e8247045e36ac1888db684a7002c0b88ddb028a4c120b8c1710016094a0b8c4f109f610f42f8817f037a131c261822b0a1a25c437f817084a713c427d843d0be2131c26186ff02fe094c0b8c4c3094a0f7c0b8425389e213ec21e827106e1091e32e8dd1062238d2117c659055a19746e483111c0908a6358862d16fd06f625384fb09e206f4005839d0a0217c421e809714ad06f602284fb09e206f421e86392d7d06f626b84a70832080426384c3233e2f340a096671bee295c0de8239043209bc13286ff0a9e130c27d84fd09fe150427887551c3637fc11485d92a1207541b18dbd210237c2114ce311c6a178411741bda33e050425380452cce37dc1008bcd083208a42db8dff291a011411485d5037a36fa117cdc1037b37cc70d8247210106e66d88daf066e36b20c9cdb3053e37fa0b8c07116ee001c59141138986596a062c3111d2100860dc81930226008400582f902ce17dc20d864b001605c40058167227a0f1c06241af8692302c0688aac8043064c089802082e30f1489e40c580160e1c9eb8d8717e60c74941807115aa0312089c193001619341178113083619f40054113845e06f41d283cb035e044c0b8422f8c9a002c11785f30e8a106a117c1930372506435a81da837b07b40dc81bd03e106be32681b90326002c0d7877f0d6a106c2f981da837b19340de85f30bd617dc0dc819303b7002c2f3918b0e164d341e38354837b002c04f841a837306e4326800b26ee106c2fb8193079d06be0c981ae8373002c0c986b92279) (ReplayFast.packedGroup 6 0x2c01081b988ea4d320cdd3d9012a5b5204fc1ed013e1ddc0f6938b013d04f631f80dc81df18fc304866711721a4206ec5e3210a0832069c575045d027e15980be811b02347a98029013d02be23780470ba5027e95e81f6811b02bc803809f1d02023480b900d0d663f5c80981c91dde04f47a940af81ba12bc25a909104d9001685282ef000a549c409409f828a3d4a046c6bb202d020e01f808d04ca16dc1134029a02e06e4005878306aa076c3bf8fd71fe20f147ff802901063a0405780d304da1264806825d013e099430740d39fae002c29e81a9007602cc0998499201a0b6412e8265013d02be0418e810052088c0ed83c500160334765853d035202cca8040838052088c7eb800b010603340948ecb1dde295c35d89eb015e113c07780d30d1d020e1aa8ff11fae096c014822303b61dfc3c181b9013e070c19d8b0d161e15bcb3a88e10fba07040cd8082838700a411181db078a1dfc1aa87830372070c5868091161e15bcb3a88d722664b3c060826d1fe23f5c12d806f014e0ecc17988130f1e51f47d882670631070e014822303b61e0c19d40d3858e3ec204fcad1159e070c566402984ae076c7eb83551fe2088c1048343050200a40058ecb01a6027a014c12300160ecc0608135027e0ac47778e81101a014c12d87dd05e607044098029033647a21a1c1db0286044212bc3550efe06e4005806d01be09b40de80b3048f010c26780f68447076c1e28fff06aa3fc43bf87830372091c0ed83c51ffe0d547f88fd70efe1e0c0dc800b084e095c6108ab10d2a0b944458bc9066a0ce488c8fe51f621cdc03682670445095e3c1877f06aa3fc421381c306be2c92123c1e704ae091c213425786be2ca2123c719074e0e6c5d841b98ef2405a0bdc257202903561238343039a07bc8da8343039a07bc123800701aa15cc0dc8a571d3503561a18247000e0dec2908031035a073406a80cd03de05ec74d40d5800e03548798af886f70d0c0e681ef048e1ddc2d243438686091ca1081ee86870dec12380070e5a162c8d6843b166213bc06680cb07723a6c290834286f7091c003872d0ee6453c9fa86d303de2cc40e5835f030e48941dc4247848e03341bd81f721a21dc452b8ea286f7091c066800703ee46b4396858b06f61d9c59884ef0a32158c2ca86731bb63a6c4458c5721fa18c40d58a4e86f7001c12381ad06f62dec3218b7886f7091c066800703ee0dec51b8a351abe14640c2932f2d1a0b440b08889111a03f45db887b230a1e4a1bdc1ad019a001c3188e9b0faa43f452b907f111655f43e684951aa5091e169800712220dec57c835b048d0dee003802e85a74e3c06a81f7154a2ab48d6952908750ace00382b283c7078c1c3864d205a17dc185863b09561e141c3830b08ea0b4a191c6970e5e4602169c1e3269a0e1c18584ab009212bc6bc8387205a07dc16941e38d720f2c1918021089e41f47ce934d008616f40f1804e812b12040aa809509020e048e1409580860dec33d809487031d1424084e906f717cc326847508350dd635c86ad0d6e05048058fdd1de2404480c81c91d090dc62308eea82e309b452b84ab02e207dc1f8417182e209b2098c305026105c60998a5709562c2405981710076000a0b8c17106ab0f1c0ed42fd830a170212cc25905f90d46447943e821309bc08441838306074a1a4c46f008e132a199c00701ae3074594865708ed0cb60668eca864340742ee431984fa08cc13f821d04d20c6215cc2b91fb90c3600384372c0e300217fc26f0b99095e7ed82ad1d9d027e3bc809e83b7076c12b81db05fe002c1f8800b016614fc257940c85ff076c005821304af11d401041db80161ae40c8cf531e6a0ab474d41538aee2722036c06d02a6059c136864d07061d1401086ab0be6095c1b0844f0ef21ad43c18fb9266606442bb832109ba0e7c27a84f709f20f2430f82c703ca013c0f8415380da054c0ed96cd04af1d1418d8d2883b70fec0a9c00b0a16002c23a80df1bd219fc1c28383149d04961c290cc80db049403684e902a606460058383004215dc261847908ca36d4966415389d20e14092806d004215dc8af84f309d20e0c2618470824b01b4010819108f211a423d815300e2002c274838507063774092855912f60dd20c8c19102a71e0c03683c709d2076c0a9420786be2c520edc021095a076c0f880e914ba0cb20edc02100160e0c1c280b308d211ec2c681e70ab204942de84c706660bfa0a9c6bb03b501b6005825704da002c03690490af60fcc52b406d81be0dec1e48383070a09b4059800b0cfe37a4103830d02a6010c2de8451004604fc09a844f08ce29742bb915f09ee01b4164931b009d0cb619980c2865300fc26a43158c82069a17ece7728a6396217dc02517b1027e04f804e85f3145ca1f836321f50b8e58d802516f108ae02285f104550afe1b1835085733b44156901685670e3c55842a5800e0b9c171829f871e2f22044c089158900460dd83ab230200441c642999e9e09ce7aa8e4f1ea23cd40e48ee0846b327c0038bc4838b279c82e971a814f080410280de811b0994a46402f95ee1584487808d154a08f455b81ad031e448c11a96bd038a071c444888d005e029c5db887b230a1e4c06a4253a09a1da43248272817f02fc11ec23d04a6191425581e109621df40dc8a570c6e))) (q (ReplayFast.packedGroup 6 0x8d4457888b01421a941d6869f0a5603547cd84af193102b690980a18002022407a8c29299608d2044c001015a001c044849f1935022600080ad000e03243ac858f01fe02c464784b70956022464c8ac501d212c464b81a301420a2464e81a51d0903fe00080ad000e127c64d80e90962325c28e84b701422b140d184ab193202242b68289109e32741f085211eee1bd46a48379129a38ea074c001015a001c5a040c9800202b40038ca30eee064a056c00101922eec3be80ad1fba0a940f040ad800212ac5df80c909622ef415496a301a60d6c05680ff0da60b6c5e140c9800203245e395ed17922eec894818f11da23bc3f490ff039212c45de88d5093e2f02064cba100022eecaf68bc906b20e5c062807308b5031600083768177109476440b79cfa114c71e403b807600fc136409d800218045fb40958002088a045c0010762269c3b7407186c20842036c001071e0ccc3b0404f8c6a3f72024c3ab031610ac2c8404380021a12010c2ad1fba1aec7ea826d096a42447e980210092001c0218bfa8093000401082ad1fba1aec7ea826d096a42447e98d3b00871094736814503210086136844f287a0082014c00117de009416b4019800e12ac3bb8073181d002e3ac800118422fd41cb8d6b16490026003960718420d64af94001873e002422781ed003201240148387013a0804000800b0bee193431d804e801700240f68019009200a42a991bf018a002c23e844b016e2872010c453055a3f4a004c01903da01240148021016e010c01081ed00320124014800b00120f2c2ef80c88087008402481ed00320314aa082b300160dbc9068029040201b418c8267008501b60f68019009200a41c38295018a08740009541040209941b2813906460b82024c001073e050c004401983da0e7c005806d0d724d340248019011601b4010820d0af61ae42059429017606ac8bd86d3299e01c40008a1d05e240b434081d90e4e46043ba8009027e04d4074949b05c21aa42218013025a07145a4406d8032022c393918104da475c4bd806d07963fe418d874e80db0d54036832a81170004005808b01be09b4059938f012a0d54036824703790256158808b8386002c1aa806d037a02540984049897e000200cc39f0031010e19c83351f4d0066061801900120004005835500da0a7c0a1826c8033002c8e180191c4e38ac9a6819b024a0082004c1db0799000e0dc80188003002c000800306aa01b400440038002002c9a68043016607b4001800a8087000427540199fba00361c68f98800706a40014009837a04c404a826d008604ca000c00b0002003408e8257001217ec5f99705237e01240dd90f902761cbc2108fb9003213e40f282c70d7631fa024c1ed03e208ba004c00103da0474087825706aa08040058049011615148df80090051022e0f6811d06aa0004087804904ae08bc005844b0402022c271915f02ea282c0f884f90729043e005839d0189022e08e825706aa07b4000800b0092089c2f885f70b6e01c4117844b001a07c40a98029080248342a98f9d021e11f4a2b8237011605320a9c5f10bee002c20f8224809301140248029065d04760f6800b000204742fb85cd000504760059177083e0ae2064c00b08960f0429691bf0802138c0384001873e002c000871b03da03141e5817908b90006064821d000201140ed8201001614cc20f800904d208cc16c40c980020114005850709ae150c20f853f14ae59746dd83f5032e01c2000c783000207c40ed40b783b60d541a1400183b60d5411c8201001607ac0628029013a054c10e821b070e09a40bf82c7016e032408e828b03c64834159810f0cda18bc97b84a708661064045815f0cc2197c1bd8ec700023ab20bfc1db03d600a41c380c50436282c100829507b5057e757833d1d7d054e10080c506de00a41c581bf079243e48c0815f02a61abc18c415f86ca07c20a9c0c5043600a41c590f906de0f241d081f0813b1dfc062871b001900a60628029001a086c10e831d0e4e0c7c17986b90139043e21380250609027618b938480571cb41294029818a0c5c014831f0016000c24c854a8053031435c8111070a095c0ed810f02be00ac0f3802904360042045c35f19dd00a600580c5062e4834088831f063a112c04e815309f2148cb9b92c9058e00a40d78cef004a0db41034029801600a471e824902fd00ae087815f018a0c5ca9d86b902220e1400581db063e0c7410081f10116112c0a9802b0cc200a20afc0c5062e54ec35c800b241a109c1828517004a0d7c0af8b38821f1ae4062831d1c6e0e6a062c00b036a0ae40da80290676002c1aa920d088a043c061817b062203141568f00867706d40058355241a095c19d81da836b002c19481b48737002c038907908010e46156808c818b03140bd438d855602321c1cfbb05423f2a1c0c70b06f73b241568fd48687002c906833b80520acc19a8ebd055a3f22182c35f17350bce00591d70eaa01c485484008567002c0148f4d055a3b12158c00b2ce600a214fcded012a0c120ecc57b051e0764376875083b30a3c0ec862484af0f140ed422f83b63d62111cd41004a2fb2106c67b01bd08260b3847501bd01a620a850900d2187a0e4c007053d06e69a681b914ae04dc9a681b9238602cc07b804706ea295a092c383024906e60dc84288387) (q (ReplayFast.packedGroup 6 0x3d42122c679036610947c840f781be02cc07b423d884a3f4a087c6b7021d081e7419009084a403a0f5ce651f5a10947d741e7896a00aa0cbc0c5042a081a05fc6fd2035027e06280f91e7d00be04f802f017e001c55888e5155904960608596805f0b4c0f58517032e08f4122802f03ce063c092423d847a0b4e00382d280eb063c03a41d583aa001c5d642c38d6a037a15fc6d31ef50ace58f80070371076e60b800703b50aa601882b104d61b7c15442b1831a06f42ce81b48553493499e83e3037205940cd40d58cc206e2000c00101a9040e0008102854b000415f416d800205b214fc00105c508f6000823c817f000405f402f800200ba0cfc001033d0a3600087608517000414640f9800203e20b5c00102d50a260008766830300040c0426980020b5a133c00108ed0996000868284af00042aa4253800219c2124c00109dd091e00087b6848b000421d4159800205620b9c00102e50436000810c836f00040db423f80022d620b4c00102d108de000881e846b000473a4233800254220fac00103e908be0008a348447000451e421d800228ea10dc00112f9084600089a883e700040f941ef800207ba103c00106e507de0008d4683e3000462b41ed8002352a0f5c00115ed079e0008af883cb00045f841e3800235420edc0011aad07660008b7483ab000462c41d18002354a0e4c00116ed07160008d58838700046af41bf8002356a0dec0011a9906e60008b72836b00045bd41af80022de20d5c00116f9068e0008bf4833700045f7419780022a920c9c001163506360008bf6830700045fc417f80020de20bcc0011a1505d6000878482bf00045d3415d8002316a0a9c001188905360008b308293110c13d8012827700040a6867b0276052425587850376010a0a6c00102b904ee0af8153089604ec0af85f50cd605320afc0a708f203c20a9c00102a619ac0aec149095606ec0f9846f0321054e0a4814d0cee17f42fc85ef07f205c43a182b6829b1a7c319414988da000409d84ab08de11ac01b946308be156415c80010e5a1c9c3c2413b88de09b201bc4c3006e1f1a09cc00128c504ce7ab8f1906263bd2063c0010052031c01541318d921b3c19740e38d3e1cb435283ad031604c40718d8682631a941d6852a825b033ca3383e310ae415a08ec00103a1043e35c837c819300041ac80c881d302341c0920c81c708541b480de81930d7c17140c78b920f8c17d408b8e5a022a04ac65b018e57b40158001275e5b741d7809503160b1c06a8bf5155a304c173851b06b20efc6fe8fd11f4620c41a08ac081171a7c04540c78b1e1a7c39681bb0115025608f80c6805702540158007180a57b406440c78a06121c35383d2815b1c5c17b96ec812b025401580c903c20e3c03982e71fb90256015800718061c6404a80e9071e12ac5fd856b072e322cb4296fd031a0ba40ea865909be004a04ac02b0b1e0322015c0010056031c21b402b815a000401580950b1e02445f640ad80022fb45b880ad012a043c08e917d048a34fa015c001012a02b4510802a815b00040638c550756000404a84ab1a76031c62a849f015a11045f68b71025a350c2c795ed0bba062c05881491a0600045f6856f012a4b1c69f852101c65ce442d8504825b000404a80c718aa19440008d4317da025457880cd095634ec52b86611da21ae41964125a34e0e4c46f411dac721c9c0bb8010821f000404a8b710efa00045f68d43034a4b1c69f40ff8002489a063c001012a2fb406380ff2bda351207fc001232e350a063c00116e22fb404a8a1f144200ac6a280c71a7e15a417e815c818f000404a8b71144200ac6a28575091d00ae1d6877301a65a8c2f9802a812b00040638d4516e2025421b80e90a324bf2063d213000202540f98b7100022fb40748095086e350c00087cd111643f4444907f035a0b4407d9219072606140e88af1018e4d7c056842d250e1a9c6a240c981d203240e6810f000e484c41d8c02819300040038437037603fc24392130192300a07fc00101d2001c07f8c05086e4ebc07d811f015a0c9c45e410f800203a408791ff086d03fe251800101d2145c00380ff039a03240878c03023a2fec4fd88890c0e2edc5ac835905ee060a08ec72723da1b4c70a80e8821f001c60240ff80020c3207ac39706ae061c1a740e9800235040038c00819300040648007180210dc28b8b1d06d659b4444888d176e21ec8c280e9180a061c6dc91ef256a0754310806f037629541d7872d05ee236c1a38013045a2082074c0071802183458e40c98002001c0648437163a001c5ff80e901ae3012074c0012dba062c328823f08690326064800716390326000843701921ddc0038073180903262558001019214842b885a503d210d41b584c3000e2fec2b58d01106a2374a8e80e920ea43b460240e98a4215c4369915f1dca012c848841100b9032600085210ae216940f4843506d6535c1f084ab127e4244b9c80ad000e2fec220856b106a216ca8e84550cb20b0a056c0010d45028600081f6811300041f640138002028400380ad17920e5c0448235162a004c28c818706ae2a541d581bb178e50a417b83451052209c8ae88eb092502b6000869f0142001c0568bc7011208d43808ba107620ddcabb81f7022a1db2056c0a1011248fc32340a1800202b46508bbb0112) (ReplayFast.packedGroup 6 0x1744002409d8286084a010c5790af6000c3a78ad5008a16041ba400b8016008408e80070af215ec25a84a300565c241dc816b23762eb2005c575000e002c5d8809380420472005c5750016196c61040219da21d240a28020811302240498007015a070c3288093000e027414681b5045e09242038093013a02b40484089816e00bc0498007015a070c25581bd093e095c00381b50ae2148404481872e72216c9b483e110a502de0178093000e02b40e181bf016e035e258802a816f024c00380ad038612ac15840ad813a0a3404980250a2e4fcc124409dabda024c003809d0492063c05681c3016e00bcb5e81010936095a05bd5ed0126001c04e81f302b102b604995ed000e027412481ad0386158c01585150b2a222483f818f23fa4a9c1c980fb0d3e0b7c0c5809584a60002049c093012a092405691ad051902b6049818d015a307c03981cb01ad02b639f818c812b024c04a8c1f093e12c412b802b0b3604740174095ac0e0632049cb27030e06341ab80b704920eac049818b0b221774b6e871705ee0a340e9882720f5024e05b824903760eac593818d015a307c05081b7046a065406d828d0e5a025416680930009036e28c857f030e063425184b504ae00ac2048599111244cc15d8876815b06ec0f4802f05ce57b414683b7015a03d205bc18d039a07cc0f781232bda22aa057c2531a2200ba052c09b042a18bc05282f48157088420880de814f037c35b80ab02ce12ac06f80af014e01e42589720814f12ac52b80b7018a01240f780ff096210140159721014d02de33b8a57082102be2e781988157059c0a080df096a0a0c35b802b0286029e4c38e52814b037c006829280f309fc009825904c23dcc1278e5c80a7001c5894035828209b2006c26d01be00d433c80b3001a06a201ac06f0009003609f83f0800b00140068053050611e425a803480cf07440038c1280a7014c006810f03cd014e006811b000900d635c80ee801b019c0528005001a04e40298035015601e407b802a814b0084002846f14ad019e002800d0272014c01a80ab004200bc03380af08de0d241b881290339014e0068021000a107c3504035800a0034022802114ae14fc20f848908e602d4046800508de02dc010802f06e204a4006844f006a08ac2ab83831f4617c4053805302620af416e4053863a0b5a01ac00500ce036a006c021005e001406f8349006a019c35d800c806b037c00280a505923f6401083491fa63e040598679011a16f41638f011dd6014c09d80790366018401a87b482771aec7ee40a5800a008406f83491fa63e040598679011a029407b802b00f21094211841d0b7a004c780827702e207ac09d81a724f21afc36587ed1f922064aa841eba9ae02841f841a79f4617b41a68dfd1c021bfc18d8fc9067e212209dc5ed1f020c04183939d1f9103de0028021094e295a05dc29f029902de73682a11cd1008625784b5000a02dc0108003281a45da05bc047212203da010c6bb000a04dc0a186b30531001600280b7011a0ab409d81a700560ae425780210d7602ec763413b800a12d405b826d027642420d3c4b5000902de00286b9096a02dc01580032122043a027c12b1d35001601783bb03d604440d3804f058e0b6c04681a70d760014126837a83d700bc0d386b9009d069e7368e3d055a0b9c06680d1011a066c05bc46d0d6e1ae405b419d811a19e415096671cd1019e0918a570236129c046802b05560a84033824482df129c015410b8246295a077c02f1fba3a14001812903fa3bc205bc4a706fa00aa019c005006612d4257825f04f642440a180b68067052401984ab0b4612c4015909100a902de01580559c9e3d442128f4e80670014019846f094e00ac02a80799cda08f47ea4055800a00cc23784a700560154033c067083e39a2033c41f1f7e10947de4055800a11bc253802b03d61acc10383dd089e1ae404682810542042c03380550bc24012019c005008a1ae404686b32cce00cc20c8079016e3e8c7d98faf1f3e1ed415094b9114502de05b8fd51fb2175c46940b781de190405b40ef805e04a47df8fc31dd2174c02a40b7854202dc80795950ff2200c14240b78542069a03cce6d1cca39fc73485d705420c52019c02b212212e40f5820708fe18fc1ee816f1cda39a4349888705425b7a002c6b9011a1acc088826d05c6001401782db006602dc7ea8fd92a26015631f85d700aa01e444c40b780aa04ac74d8ec91d9a168c2eb863f2b2a01e60ef87f90eb2225c2d68174806700bc1dd8e6d1cfe3a0c2eb86050c7e02dc026803300f21064a3b82cb1146221473d8883102e438a019c63f0bae113c077866705961e6c73d88170eb600ca05bce830c7e18142eb8e6d03f639f405b82e107aa03bc456879b1102205c38e8033adf20bb2002c123095e12d4848802b03d6081c0ce8e6d1c7a39f405b80330009067602a94691faa06747e942e38d7209b4046837b05c600ac156842505e212bc01090911d8d0ab673682ad1c790bc635c81910b460b62171c4b509620b62170ce6d1cfa38f42248e8285b739947d1812b1d590b660508190834f175c0d340679cda399473f80671cd10946192825085af0cdc7e442d382ea3d620a3c14705a5041e08382c705a71c2401742418c0a0904781425f8286097c0a08e4e84bf3cd4009825f0d76)))) (q (q (ReplayFast.packedGroup 6 0x14044806f1f36000408181870341007639380690316137c9e14003805a015c015801d0512045405182971fba3bc411c80c91fee01ec7cc8003011e062c7e3407b842a09bc002402b803a0a2408a802b0c3205d202bc02b003a0a240508f59235a05d2016c013005a00be050818c805b004c0c3921f02a500ae00e80f70511007601681cd03e63d6400e8f350d720e4410985291d350076003802d00de07340f98185035a0634009801d012e147401589330ada053c0f6402b839a07cc0c680071e6a007417588130fe2004c0b0816302f2082c10a8f18803b07340f9818d00263cd4003802d00de122c0e2801d1d36033c09381ed1dc215dc02f802f042e085409180c7015200ac26e8dbb024100be0c68f19017a17a47a7401d800e00b403781ad018200740e8802f038e1f5483f92ad280203ec0b6402f800e15b424a81ec805b07340f98185035a001c7278f35005a013c03f8129050e04ac0e789eb0fc643f4b8d81c7038207142ad815b01521372016c1cd03e6393c0c28007000a0634016807b1e6a0bac40887ab035a00bc06080eb026e07b42b681c70faa1f6c83f885d280205b40f68f5903a2415c35986bb04e500be0028e9b028e03ec08b81cf03a21f9c20487e929e6121422380d8805b00140038f3505d6204c3d18e4f035a00bc0f680b503a211040168e9b2d2e021c0e780572a3d00b62b680c1026e071c77087db186a2174016905682db0e4c0e6816d0d4e10b2058c58f0161063e23681fe809f3cd40278e4e831b06340cb818f1fcd02ce0599474832f065c1ae8f3e832f060424c8196831f0604a47818d9e6a08e40c64181830208e4062418183023cd20c6c0c51c9e096c79f41819e7e09747a8417b8a3e21ec8c2852482e35abc446887b240e054a091c1230fa10566091860a8133048c04c4121824604820aac1231ae9028609180a0816f048c0f7402f816e00ba05ac0b5005d054e0f3802e812f025c01740eb81d600ba0a7c4af005d0516251802e826f04dc0174143828600ba09ac135005d050625b802e827f0514017413b828200ba08bc117005d045608a802e827307a401740e181c200ba073c0e7005d029600580a4825b15b4096407380e605d2098c00b041d047600583a88237002c0c040b18e6602c202dc00b00b5043e005853080030094000410d86160ad2083c00b0b5d0406005854681fb002c20d40f78016100a07ac00b03c1009e005802681df002c20740e988320ff2015c4910055036e218802a818f10cc01540b7895200aa05ac49d005502b631c802a812f025c01540a98a4600aa029c0530299026e0ec80071641025631181aa811f0a7431e4069801616c2021d66d0a32061c1ab90ac806708e47ac8f3f04de008613182710065000600080210b1e094a010c58f03ea008400080290b1e0b4a014c3ad205a163c98f8705012a038a000c0210112163c003821100864c7c45787051116038c7cd8001095e00a2021c58f004205d40214021800e002c2bc8021087e16843698517115e4bac0a94021a426002c2c780070b4200840614065800e158c28b8a19044608740d5858f0f9a22348c2887b11122edc168818f0ac6337c1298161005e03f43c9405d82ca0aca014c007005205aa01dc02b096600ba01bc7170e32022401ac00b09b5008600581cd115e418c4468a6910f615e415f843e802f005c0058196802f424400b80210c721b1a010c04d0bfa42a4010800b01510086848801704021c9439182c0802f002c00b84c10bfa2b54100800b002e08ec010967d0d8d005e010801715aa1bd42fe804d2152424412387410a46002c26d84b50142375c01780a1082e0b5200bc2010bfa01348548021002e00443aa828f0c3609f41258012802f2b5402685fd2152424401b80210016026cb1282010eaa15241478413091a053c00b84b1096a00bcba580a1050d005e209848d006a168c0a38065002d00d629184b50d6601a405080178222005c0a34023801610fa010c011289a0104005803500b9004604d800b8022002c01180210efa0b62005c00b0166001401081a88017008c00280110076008400580df0d42126409c8a570db6129c05a96e10e8209bc11240238022002ca744011800a031c194803f0e4e02b40478011004200bc0f786b900461fda047c0ad004202dc3be913c804719a433d8005018e0ca42fb803f044e1c9c05680f10016023c011829509361132063c155015b19ec05640b781422962056c02114ad02762e186ed06cd008e14a809d0045008601081450009027609c84c906fe4602010c021032204e46ed8a59079e002c3938005052a17dc078803f0b9a0ca46938365056e460423884a31685024e08381488017002c0498575000a02740a280c10321027606082d88127002c06087490e9600149a685f709320bfc2a5400b8af6002c52b802182820012005c09d0af615e41368ad51d8e15d42bc8021096a002c2bd80c70126043204ec0210af215ec3a4874b269a1adc56a85f71dae3b5425a802b0b66109417f8e3e804315e42bd802f00423aec15c934d05ca1d2c35b8ad500263b7476b8ed50d5a176476d85b304de098c71f8eb1084a3daa010c02f0e921d1c0bd86bb04da3ae41728013000a09bc074400b8af6002c12a802e8017002c2bd809d00060084a06874b22ed02762bd8749013a) (q (ReplayFast.packedGroup 6 0x2847b18f5d0d66037431f8f5e800f0134003801b08ea137a023c04d005d00fe04b814e803701840a7801b009e00fc02f8f59009a053c35c849502220a44090403f80c2053c7708f35024e3a6a00dc04d008e03c403084ab009a00bc0a784290ec604441488081007e006a040c2cf03b9018625580a1029d01360a7804d0956028435c8f58809b01340a784ab01420642026c04d0a520012026c47522ee001429482090a7a14a4041829a80970eac0dd820307b5011e214826c808b046414882de805f011401780d6808b062c00b80450d5a037a022c017008e011401780c701be17d40258b0b00261ae4a0280492901012e00b89eb02cd011e00b802f018e036c030404582a600be00b8029005e050c020c18b02cd00be00b80bd008203a4208802e8083010402280292902005c025804707ee056408f826d0d720392020c041009500a600b80bd0126005c014804700820202014c0930052011400b804d005e07fc2fc833105ee49ec026820507c2051413680c113d604ec0a4822d058a0a9c7ac8095011e0a241a580890ee2015a04ac0952d5e222c417960702d607542af9056812b01dc01a80af00b5024e00b8093008e059a049c04d01bd020615180928097013401740298096013400b8028805f005c05e802e809b17d40c74045802e12ac0a0802f08221adc0ff80470082059c0a482c7077500be13680df008e02ca00bc5fd009a005c01780d7002d00be25581fe80431b840008ff4802f0114040802f0186005c85085fd02ea000404c90990042295404a40218472008204cc0c3000208e401080890b52030a022c02f0bfa0424a268247008902560f98f3e808b01140a740818006053c001804d0bfa07fc0a94017800e005a01ec3170102094201dd6f3011100be04a803b005e02842fe804d2abd00be10a8095007600bc56a85fd009a07fc0548571007900ee2fe804d012a07fc10a8013031a085404c803b03e5026609c83ab047e04540db819502ad00be0178012812b025410a8013012f12ac0174095842a03ac02685ff0a61000600082a481230004145408f80020992046c0010605021e000821a80fb00040f2407b80022c9203bc001034501960008c1c80bb00040cd405b8002064a02cc0010305015e0008c20806b00040af403381424a82016c0010069001e003800b0315006e050804e800f333c25580330002067c10685fb000e044c01686d302de118c24a851b06a6006c17c806708123e1ca7a8288806b0e2479f401b8002068c2668bd8800f000410680ef0016006c2908035033e0a940038589005a09c4022c0a11e7d001e0008035033e0a940b7820d000e016400986291fdd001e000802d041a0a9400340358002006c290820d01de1d3c061814f0d7602841528181000e004a00dc0ef00363ddc2378110806703bc088401b803600b6077800b01d6044200dc00101de15ec016819f054a0834aae800789560284019400381423d62000c035000e000c000858f00361bac37880910006007c000877301a628a402d401b803600d604480012bda000c06180b1000100b650b906500ed00960229474800f009400180010b1e001c048872d006a08cc05f4025800608c40004003800600b200dc5390001000e00080250ae2148400d8003016e00f60d285a4804b00940018007029a009400d80010956127c00381c9056604b404d40258036000c05b8025005a167403f803d0002001c24f824303c500f600d80030002001c9b0824302b90096012802d81ae0002012c01b0006000400384ab004a3cc40f840258002001c24f8024805704fc00240298316037a012c4ab03ed006e0a08000800700040018140801b0eac2ee40038002000c00d919129de05dc00084ab0ae21484aaf962b0bfa003406f826d052251d200dc001095608a40b98089093e001c369800f003606e404d80cf088200a43b580248053000424f809b0956001c0dc84410da608a40b980890eee009604a80370e7a196433083ab0989006e37b86d3000212ac00792bf00de01f4002801a800704bc00084ab000e003c00180290056022436f8025019a032c08581b91d9e1984098808c80572b6408e802b01ae18bc0aa40258e6600940004029800212ac461812f005200b40c580aa805b00043be80890eee12ec255849f000e033406580950372026c01b866101e500a609780010efa02240dd83ab0e62000c255800f000e00a4065810b01fa035419640298b22062c024872f061e525c06286f9007a0262001c00100061df40028025831602ac0124003800212ac0078003000a00a410f8149005a104418480aa805b0004255800f000600ac002802480530004255800f000600ac0028029005a009601280d6805b16dc2dd81b0805715d4008809d15b24702014c0010956003c001810b28ea0a4405580d7004a15d4008809d2381009600084ab001e001c154862900370124009400f8036003ca3a80f08007188409780010956001c00185390552000429c80890dbe02b407c80c51fe9000e31080010956230c09786d30006022405280d7002603e4574805d0295000e2f68733000a1be436485908003000400380bb035e00a40324001800600940f9809f0056000c01281f30f9a222c87e8001005a059477a81c1024a05f2016c003000204ba015c0030f9a22348c2888b0016) (ReplayFast.packedGroup 5 0xa241cc815300f610bc08b80668077045400fc009003e050402b401f8002331c004802b071e0a24015838f003e0514033401f82a6102428d82ae8013001c0048237003e47fc0b5401f803e045400380090056581c0b54009828a00cc00481d503b64d5c0a94033800200ca004c03f0011007e0008cc68013007c2c7802b00760044004840c8077000400b8530803f007c07d84410abe00040608153027650fc20488891116218c417848320ae116434583e507ce18fc01f804100a6006c082803a8083001c28a858f015e099c08d8041072610b2020c18729f100fe000801f01f6331a00fc01f02a500ee000818d0112002c33288b10f361e8c40b808505de392a019c115198d00b60e6802e805700ac0a0807700b600d40578152805700ac0008137198d00ae0a080770056030c0a9943f111a21ec0168f7a8057000400b8041042a004c000818c803f0d44a794017800e002c0c88a59021a0f3a000c01f0056021c01c801f002e016400091ff00690006015800101c2039c09a804a8003005c01581710026165c000402d8da61b843738089006200862bc8022803f000409f8005002e163c00f8597026a039c070804b03e5007e0108089002e1a54446887b0a2e0d6400f80128043001c00080170b1e002c008963509be5b2c308835900261654446887b003f1c543148152802f05040f981bb011603dc02b8017007601ea00bc017027201da00bc03500ee57b402c803700b603d4044802d25964dd40bd808c80030004061801f027e00140c58039006607cc07a8089004200fc07f83212d4a005c1618078802f14842b8801f002e53bca6b8a170b720544038403f800e0224135806d0062016c17e80348043030c20880df0bf608640bf8020806700342c886cf006500e634f80e30e0a5a22017c059006a47fc03b40018d4a170c09f8005005e00cc0f980f503e6030c0009333011253bc036803102d24a32019c115001a0eac539402d86b20d7c02d401b80b606240294015a902023a003c007007e004a003c4ab0036013400380c302de03b40a780a10072048c03180151b8a00b4030803321a604ca016c0a104de00b201cc14f014205bc023805f00a9001e00d8475009a05bc11c8047029e113c18082150142001c01c80a100a900e635886bb1eda3c8c09e8f6e800f006c026814f014203b40038475042a0c040b78239008e113c091806300a2018413a808102ea1acc3ac806b009e00e47b38f2703be3d9201cc627007101ae78e8f1f03be3c5201cc03903f209043fa8f2b00d63ca2040cf631e5a3c8c7b480390481018613c805f8d763d62027c01b08ea0134023814f089e))) (q (ReplayFast.packedGroup 4 0x400982e92a21005e0c680a10001005600380df004a0442008c0070006000408582e71d723f74068801904d1003e0038001001e062c00880df08220124004801504ce02dc0c440158e66000c004800100e6029c00a4011800e000400780090432085402480c306c61b84008856b017201d41334011800e5a1c11b400386b2001c28b80090006233c8ae969f18961654817823707fe02242ad876500160044080810f2c6a008c1c9801d2b65000e00191f10a2e005c25082010da6000417382e90026085410c80c30dc21b9c0448049004615e48ff83b8802f001c3698001001208dcb4f888b105e446400b801b05d2004c10a80c30dc21b9c044802100c9006e0038009046e5a7c445882f2232005c36985170b1e006c1c98069031602240ba92f90dbe3f3c061803d00c9006e0038009077a20dcb21915d2d3e08da001c0010b1e002408081750005005e000800b1a360222004c0070002003c9c587770012520401c80070216005a004c69f037617141d8938b0eee08d2002c0070a164d3415c810d227900060158001001200140378033003e1ddc3b88089011e010c00d401f80023d62002c153000a00a400f80011e9d00a60008028803f00041f0801f0c42015200fc0011ea2000402f4009800e00ac004801f01f6050402b82690076) (q (ReplayFast.packedGroup 3 0x53cc67c8865006220bc0e581a5142a0c82006c0070012000c02e8001001e01f4016803500ee002c3458441010e03dc1d580892d3e22244458bb710c620bc50a800d008a062c27282f7002a0b7c116841101f6012424284ed01f20d1a005c013002203dc0054011800e0024001805900ba003c03e8441006e0042009c0070012000c02c805d001e01f4220808901221c64008c86901ad003e24f80010142000c004975b005d002e0018009005d000e0078089020e001c008818d0026000c00480f500ae002c0008101042a085c061947506c6009c07b82f712d20a22008c0f5000203dca40400f8022003c009818d002e) (ReplayFast.packedGroup 2 0x700020024001805d00b2003c03e800d006e035c00280352bf24482002c00d0b0e002c34580030002021c07b83ab0022168c2cf80050b22062c022854f0e5e005416f81d70c390046003800d01ae0004001805d001e01f402d807f01ee02241d58cc701f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40634 : (runProg 6 (evenMask 217) (s40634,get4 s40634 0) p40634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h76 h78 h87 h88 h91 h93 h94 h104 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s40634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R (R Z7774 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4444,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,(R Z5160 u78 78),Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R (R (R Z6459 u30 30) u88 88) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z160,Z3724,Z160,Z160⟩,⟨Z1042,Z4732,Z1042,Z1042⟩,⟨Z2015,Z5318,Z2015,Z2015⟩,⟨Z2777,(R (R Z6852 u30 30) u94 94),Z2777,Z2777⟩⟩,⟨⟨Z309,(R Z3979 u78 78),Z309,Z309⟩,⟨Z1307,Z4877,Z1307,Z1307⟩,⟨(R u107 Z2236 107),Z5508,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2997,(R (R (R Z7229 u30 30) u88 88) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4152 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1507 93),(R Z5024 u76 76),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5837,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3306,(R (R (R Z7425 u30 30) u88 88) u94 94),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3561,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,Z4554,Z927,Z927⟩,⟨Z1851,(R Z5186 u78 78),Z1851,Z1851⟩,⟨Z2628,(R (R Z6590 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z192 u76 76),Z3774,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1099,(R Z4753 u78 78),Z1099,Z1099⟩,⟨(R u104 Z2084 104),Z5380,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z6929 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z348,Z4043,Z348,Z348⟩,⟨Z1343,(R (R Z4914 u76 76) u78 78),Z1343,Z1343⟩,⟨(R u107 Z2269 107),Z5627,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3134 109),(R Z7305 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4194,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1601 93),(R Z5057 u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2480,Z5990,Z2480,Z2480⟩,⟨Z3352,(R Z7502 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,Z4592,Z993,Z993⟩,⟨(R u45 Z1892 45),Z5220,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),(R Z6732 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R Z1146 u94 94),Z4784,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5434,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u49 Z2902 49),(R (R Z6992 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4081 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u27 Z1377 27),(R Z4942 u76 76),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u109 Z2314 109),Z5756,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3185,(R Z7354 u16 16),Z3185,Z3185⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4252,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1657,(R Z5081 u78 78),Z1657,Z1657⟩,⟨(R u113 Z2511 113),Z6162,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3412,(R (R Z7601 u30 30) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3679,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,Z4656,Z1009,Z1009⟩,⟨(R u104 Z1972 104),Z5276,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2754,(R Z6794 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z276,Z3878,Z276,Z276⟩,⟨(R (R u87 Z1199 87) u88 88),Z4828,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2205,Z5476,Z2205,Z2205⟩,⟨(R u60 Z2959 60),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z470,(R Z4120 u76 76),Z470,Z470⟩,⟨Z1425,(R Z4981 u76 76),Z1425,Z1425⟩,⟨(R u45 Z2332 45),Z5782,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7381 u16 16),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨Z774,Z4331,Z774,Z774⟩,⟨Z1731,(R Z5119 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R Z6286 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3460,(R (R Z7681 u64 64) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R (R Z7779 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z883,Z4448,Z883,Z883⟩,⟨(R u43 Z1789 43),(R Z5166 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),(R (R Z6498 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z165,Z3758,Z165,Z165⟩,⟨(R Z1067 u29 29),(R Z4736 u76 76),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z2021 u40 40),Z5322,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2785,(R Z6877 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z323 u23 23),Z3992,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1316,Z4892,Z1316,Z1316⟩,⟨(R u107 Z2241 107),Z5611,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7255,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4165 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z5031 u76 76),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5845,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3318,(R (R Z7444 u30 30) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z933,Z4565,Z933,Z933⟩,⟨(R Z1859 u40 40),Z5198,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u60 Z2648 60),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1107,(R Z4760 u78 78),Z1107,Z1107⟩,⟨(R u104 Z2088 104),Z5384,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u120 Z2867 120),(R Z6945 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z359,(R Z4053 u76 76),Z359,Z359⟩,⟨Z1353,(R (R Z4920 u76 76) u78 78),Z1353,Z1353⟩,⟨(R u45 Z2297 45),Z5633,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 Z3143 109),(R Z7316 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z591 u16 16),Z4214,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1608,(R Z5064 u78 78),Z1608,Z1608⟩,⟨(R u49 Z2491 49),(R Z6025 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3372,Z7523,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,Z4616,Z997,Z997⟩,⟨(R u109 Z1925 109),Z5239,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),(R Z6752 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z256,Z3860,Z256,Z256⟩,⟨(R u87 Z1187 87),Z4791,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5438,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4088 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z4947 u76 76),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u109 Z2320 109),Z5762,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3198,(R Z7360 u16 16),Z3198,Z3198⟩⟩,⟨⟨(R Z696 u30 30),Z4280,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z5087 u78 78),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2515 113),(R Z6186 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3432,(R (R (R Z7634 u30 30) u88 88) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨Z1979,Z5287,Z1979,Z1979⟩,⟨(R u120 Z2762 120),(R (R Z6809 u30 30) u94 94),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨Z1218,Z4832,Z1218,Z1218⟩,⟨(R u43 Z2214 43),Z5482,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2965,(R (R Z7098 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z475,(R Z4128 u78 78),Z475,Z475⟩,⟨(R u60 Z1431 60),(R Z4985 u76 76),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2336 45),Z5802,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3260,(R (R Z7391 u16 16) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z812,Z4346,Z812,Z812⟩,⟨Z1754,(R Z5125 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R (R Z6316 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,(R (R (R Z7704 u30 30) u64 64) u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R (R (R Z7790 u30 30) u64 64) u94 94),(R u65 Z23 65)⟩,⟨Z907,Z4452,Z907,Z907⟩,⟨Z1807,(R Z5172 u78 78),Z1807,Z1807⟩,⟨(R u113 Z2604 113),Z6554,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z179,Z3762,Z179,Z179⟩,⟨(R u93 Z1076 93),(R Z4743 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z2076 104),Z5346,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z6908 u30 30) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z331,Z4010,Z331,Z331⟩,⟨Z1323,Z4903,Z1323,Z1323⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5617,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R (R Z7264 u30 30) u64 64) u94 94),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4170 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u93 Z1518 93),(R Z5040 u76 76),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5856,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3323,(R (R Z7454 u30 30) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z968 87),Z4570,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u104 Z1875 104),Z5206,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2664,Z6646,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1120 u30 30),(R Z4767 u78 78),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨(R u120 (R u104 Z2092 104) 120),Z5392,(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6958 u64 64),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4061 u76 76),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1358 u94 94),(R Z4927 u76 76),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2301 45),Z5641,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 Z627 45),Z4228,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u87 Z1618 87),(R Z5068 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2499 49),Z6062,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3380,(R (R Z7535 u30 30) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨Z1001,Z4628,Z1001,Z1001⟩,⟨Z1953,Z5245,Z1953,Z1953⟩,⟨(R u113 Z2719 113),(R Z6774 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z263,Z3864,Z263,Z263⟩,⟨(R u87 Z1191 87),Z4798,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2176,Z5465,Z2176,Z2176⟩,⟨Z2942,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z437 65),(R Z4098 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1416 27),(R Z4956 u76 76),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2324 109),Z5768,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3207 u94 94),(R (R (R Z7365 u16 16) u30 30) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z747 u16 16),Z4292,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z5094 u78 78),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u113 Z2520 113),Z6218,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3437,(R (R (R Z7652 u30 30) u88 88) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z146,Z3712,Z146,Z146⟩,⟨Z1030,Z4691,Z1030,Z1030⟩,⟨(R u104 Z1983 104),Z5298,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2769,(R (R Z6828 u64 64) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z295 u78 78),Z3886,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1225 u23 23) u56 56),Z4859,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2226 107),Z5489,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2989,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z483,(R Z4132 u78 78),Z483,Z483⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5012 u76 76),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2356 109),Z5816,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3292 120),(R (R Z7397 u16 16) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4361,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1771,(R Z5150 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2552 113),Z6362,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3491,(R (R Z7737 u30 30) u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3553,(R (R (R Z7795 u30 30) u64 64) u94 94),(R u65 Z28 65)⟩,⟨Z922,Z4466,Z922,Z922⟩,⟨Z1837,(R Z5178 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R (R Z6574 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3767,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1084 87),(R Z4749 u76 76),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u104 Z2080 104),Z5374,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u120 Z2818 120),(R Z6922 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u87 Z340 87),Z4019,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1336,(R (R Z4908 u76 76) u78 78),Z1336,Z1336⟩,⟨(R u43 Z2249 43),Z5623,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3108 45),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z573,(R Z4186 u78 78),Z573,Z573⟩,⟨Z1582,(R Z5046 u76 76),Z1582,Z1582⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5962,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3327,(R (R (R Z7460 u30 30) u64 64) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z4584,Z989,Z989⟩,⟨(R u104 Z1882 104),Z5214,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u120 Z2673 120),(R Z6719 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,Z4778,Z1140,Z1140⟩,⟨(R u104 Z2097 104),Z5410,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z384,(R Z4069 u76 76),Z384,Z384⟩,⟨(R u27 Z1365 27),(R Z4935 u76 76),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2309 45),Z5652,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7339 u16 16) u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4245,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5075 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),Z6110,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3393,(R (R (R Z7569 u30 30) u88 88) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,Z4646,Z1005,Z1005⟩,⟨(R Z1967 u40 40),Z5270,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2734,Z6783,Z2734,Z2734⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨(R (R u87 Z1195 87) u88 88),Z4807,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2197,Z5471,Z2197,Z2197⟩,⟨(R u60 Z2950 60),Z7032,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z455,(R Z4114 u76 76),Z455,Z455⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z4960 u76 76),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u109 Z2328 109),Z5774,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z756,Z4308,Z756,Z756⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5100 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2524 49),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R (R (R Z7657 u30 30) u88 88) u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z154,Z3718,Z154,Z154⟩,⟨(R Z1037 u88 88),Z4704,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1988,Z5306,Z1988,Z1988⟩,⟨(R u120 Z2773 120),(R Z6847 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z299 u78 78),(R Z3973 u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1279 u29 29),Z4866,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2230 107),Z5497,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2993 u124 124),(R Z7186 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4140 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5016 u76 76),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2361 109),Z5826,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3299 120),Z7406,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4430,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1776,(R Z5156 u78 78),Z1776,Z1776⟩,⟨(R u113 Z2556 113),(R Z6453 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3500,(R Z7747 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R (R (R Z7775 u30 30) u64 64) u94 94),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4445,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R Z5163 u78 78),Z1781,Z1781⟩,⟨(R u49 Z2578 49),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z161,Z3733,Z161,Z161⟩,⟨(R (R Z1063 u23 23) u29 29),(R (R Z4733 u76 76) u78 78),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R Z2017 u40 40),Z5319,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2778,(R (R Z6853 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z315,(R Z3980 u78 78),Z315,Z315⟩,⟨Z1309,Z4878,Z1309,Z1309⟩,⟨(R u107 Z2238 107),Z5608,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2998 u124 124),(R (R Z7237 u64 64) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z512,(R Z4156 u78 78),Z512,Z512⟩,⟨(R u93 Z1509 93),(R Z5027 u76 76),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5838,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u120 Z3310 120),(R Z7429 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,Z4556,Z930,Z930⟩,⟨Z1852,(R Z5192 u78 78),Z1852,Z1852⟩,⟨(R u60 Z2636 60),(R (R Z6594 u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R Z193 u76 76),Z3793,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1101,(R Z4755 u78 78),Z1101,Z1101⟩,⟨(R u120 (R u104 Z2085 104) 120),Z5381,(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨(R u87 Z2828 87),(R (R Z6931 u16 16) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,⟨Z1347,(R (R Z4915 u76 76) u78 78),Z1347,Z1347⟩,⟨(R u107 Z2270 107),Z5630,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3137 109),(R (R Z7306 u16 16) u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z588 u16 16),Z4195,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1602 93),(R Z5058 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u104 Z2481 104),(R (R Z5994 u30 30) u94 94),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3353,(R (R (R Z7503 u30 30) u88 88) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z994,Z4596,Z994,Z994⟩,⟨(R u45 Z1898 45),Z5221,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2692 49),(R (R Z6739 u30 30) u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z249,Z3854,Z249,Z249⟩,⟨(R (R Z1147 u88 88) u94 94),Z4786,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5435,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2911 49),(R Z7000 u64 64),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4082 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R u27 Z1382 27) u59 59),(R Z4943 u76 76),(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u109 Z2315 109),Z5759,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3189,(R Z7357 u16 16),Z3189,Z3189⟩⟩,⟨⟨(R Z693 u16 16),Z4254,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1658,(R Z5082 u78 78),Z1658,Z1658⟩,⟨(R u113 Z2512 113),(R Z6170 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3413,(R (R Z7602 u30 30) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,Z4668,Z1017,Z1017⟩,⟨(R u104 Z1973 104),Z5279,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R Z2755 u56 56),Z6796,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z277,Z3879,Z277,Z277⟩,⟨Z1212,Z4829,Z1212,Z1212⟩,⟨Z2206,Z5479,Z2206,Z2206⟩,⟨(R u60 Z2960 60),(R Z7061 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z471,(R Z4122 u78 78),Z471,Z471⟩,⟨(R u60 Z1426 60),(R Z4982 u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),Z5788,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3238,(R (R Z7382 u16 16) u64 64),Z3238,Z3238⟩⟩,⟨⟨Z775,Z4334,Z775,Z775⟩,⟨Z1742,(R Z5120 u78 78),Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R (R Z6289 u16 16) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3462,(R (R Z7688 u30 30) u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R (R (R Z7781 u30 30) u64 64) u94 94),(R u65 Z20 65)⟩,⟨Z904,Z4449,Z904,Z904⟩,⟨(R u43 Z1792 43),(R Z5167 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2591 49),(R (R Z6533 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z173,Z3759,Z173,Z173⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z4738 u76 76),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u104 Z2032 104),Z5325,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2787,(R Z6885 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z325 u23 23),Z3997,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1317,Z4893,Z1317,Z1317⟩,⟨Z2242,Z5612,Z2242,Z2242⟩,⟨(R u60 Z3067 60),(R Z7256 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4166 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z5034 u76 76),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5846,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3319,Z7445,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,Z4566,Z934,Z934⟩,⟨Z1861,Z5200,Z1861,Z1861⟩,⟨(R Z2651 u56 56),(R (R (R Z6600 u30 30) u64 64) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1108,(R Z4762 u78 78),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2089 104) 120),Z5385,(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨(R u120 Z2868 120),Z6948,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z365,(R Z4055 u76 76),Z365,Z365⟩,⟨(R Z1354 u94 94),(R Z4921 u76 76),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2298 45),Z5636,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3145 109),(R Z7317 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z618,Z4216,Z618,Z618⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z5065 u78 78),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u49 Z2492 49),Z6034,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3373,Z7526,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z998,Z4620,Z998,Z998⟩,⟨(R u109 Z1931 109),Z5240,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z258,Z3861,Z258,Z258⟩,⟨(R u87 Z1188 87),Z4793,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2155,Z5441,Z2155,Z2155⟩,⟨(R u113 Z2928 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4089 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R u27 Z1386 27) u59 59),(R Z4950 u76 76),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u109 Z2321 109),Z5763,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3201,(R (R Z7361 u16 16) u64 64),Z3201,Z3201⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4288,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1673 u88 88) u94 94),(R Z5089 u78 78),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2516 113),Z6194,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3433,(R (R (R Z7643 u30 30) u88 88) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1024,Z4688,Z1024,Z1024⟩,⟨(R u104 Z1980 104),Z5290,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u120 Z2763 120),(R Z6819 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨(R Z1222 u23 23),Z4833,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2218 43),Z5483,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2978,(R (R (R Z7109 u30 30) u88 88) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z476,(R Z4129 u78 78),Z476,Z476⟩,⟨(R u60 Z1432 60),(R Z4986 u76 76),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2337 45),Z5806,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3261,(R Z7393 u16 16),Z3261,Z3261⟩⟩,⟨⟨Z813,Z4348,Z813,Z813⟩,⟨Z1755,(R Z5126 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6318,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,(R (R Z7733 u30 30) u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,(R (R Z7791 u30 30) u94 94),(R u65 Z24 65)⟩,⟨Z908,Z4462,Z908,Z908⟩,⟨(R u107 Z1818 107),(R Z5173 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z6558,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z180,Z3763,Z180,Z180⟩,⟨(R u93 Z1077 93),(R Z4744 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z2077 104),Z5347,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6916 u64 64),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z332 87),Z4011,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1327,(R (R Z4904 u76 76) u78 78),Z1327,Z1327⟩,⟨(R u43 Z2246 43),Z5618,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u60 (R Z3076 u59 59) 60),Z7276,(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4172 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,(R Z5041 u76 76),Z1572,Z1572⟩,⟨(R (R Z2457 u16 16) u40 40),Z5862,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3324,(R (R Z7456 u30 30) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z969 87),Z4572,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u104 Z1876 104),Z5209,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u120 Z2666 120),(R Z6686 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,Z4769,Z1127,Z1127⟩,⟨(R u104 Z2093 104),Z5403,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R u120 (R u104 Z2874 104) 120),Z6961,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z380,(R Z4062 u76 76),Z380,Z380⟩,⟨(R Z1359 u94 94),(R Z4929 u76 76),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2306 45),Z5642,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,(R (R Z7333 u16 16) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u45 Z631 45),Z4230,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1625,(R Z5071 u78 78),Z1625,Z1625⟩,⟨(R u49 Z2502 49),(R (R Z6066 u30 30) u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3382,(R (R Z7536 u30 30) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1002,Z4632,Z1002,Z1002⟩,⟨Z1962,Z5246,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨(R u87 Z1192 87),Z4800,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2177,Z5466,Z2177,Z2177⟩,⟨Z2946,(R Z7015 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z4957 u76 76),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 Z2325 109),Z5769,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3208 u94 94),(R (R (R Z7366 u16 16) u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z748 u16 16),Z4294,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1678,(R Z5095 u78 78),Z1678,Z1678⟩,⟨(R u113 Z2521 113),(R (R Z6245 u16 16) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3439,(R (R (R Z7653 u30 30) u88 88) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z148,Z3713,Z148,Z148⟩,⟨Z1031,Z4692,Z1031,Z1031⟩,⟨(R u104 Z1984 104),Z5301,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2770,(R (R Z6839 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z296,Z3895,Z296,Z296⟩,⟨(R (R Z1226 u23 23) u56 56),Z4860,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2227 107),Z5492,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2990,(R Z7173 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z484,(R Z4137 u78 78),Z484,Z484⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),(R Z5013 u76 76),(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2357 109),Z5817,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3293,(R Z7399 u88 88),Z3293,Z3293⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4363,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1772,(R Z5151 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R (R Z6366 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3495,(R (R Z7738 u30 30) u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3555,(R (R (R Z7796 u30 30) u64 64) u94 94),(R u65 Z29 65)⟩,⟨Z923,Z4467,Z923,Z923⟩,⟨Z1840,(R Z5181 u78 78),Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R (R Z6582 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3769,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1095,(R Z4750 u76 76),Z1095,Z1095⟩,⟨(R u120 (R u104 Z2081 104) 120),Z5375,(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z341,Z4020,Z341,Z341⟩,⟨Z1337,(R (R Z4911 u76 76) u78 78),Z1337,Z1337⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5624,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u45 Z3113 45),(R Z7300 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z579,(R Z4188 u78 78),Z579,Z579⟩,⟨(R u27 Z1591 27),(R Z5049 u76 76),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u104 Z2476 104),(R Z5966 u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3328,(R Z7482 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,Z4585,Z990,Z990⟩,⟨Z1883,Z5215,Z1883,Z1883⟩,⟨(R Z2678 u124 124),Z6721,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4779,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5411,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R (R Z6981 u64 64) u88 88),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4070 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u27 Z1366 27),(R Z4936 u76 76),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u45 Z2310 45),Z5753,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7342 u16 16) u64 64) u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4246,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5078 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),Z6130,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R (R Z7588 u30 30) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3674,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1006,Z4647,Z1006,Z1006⟩,⟨Z1968,Z5271,Z1968,Z1968⟩,⟨Z2742,(R (R Z6784 u30 30) u94 94),Z2742,Z2742⟩⟩,⟨⟨Z271,Z3875,Z271,Z271⟩,⟨(R (R u87 Z1196 87) u88 88),Z4808,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2202,Z5472,Z2202,Z2202⟩,⟨Z2952,(R Z7035 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z459,(R Z4115 u76 76),Z459,Z459⟩,⟨(R u27 Z1421 27),(R Z4961 u76 76),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨Z2329,Z5777,Z2329,Z2329⟩,⟨Z3226,(R (R Z7376 u16 16) u64 64),Z3226,Z3226⟩⟩,⟨⟨Z762,Z4318,Z762,Z762⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5101 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3455,(R (R (R Z7658 u30 30) u88 88) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z156,Z3719,Z156,Z156⟩,⟨(R Z1038 u88 88),Z4706,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1989,Z5312,Z1989,Z1989⟩,⟨(R u120 Z2774 120),(R (R Z6848 u30 30) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z300,(R Z3975 u76 76),Z300,Z300⟩,⟨(R u93 Z1286 93),Z4867,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2232 107),Z5498,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2994 u124 124),(R (R Z7187 u16 16) u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4149 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1503 93),(R Z5019 u76 76),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2363 109),Z5827,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3300,Z7413,Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4435,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1777,(R Z5157 u78 78),Z1777,Z1777⟩,⟨(R u113 Z2557 113),(R Z6454 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3501,(R Z7753 u64 64),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R (R Z7777 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4446,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R Z5164 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z6486 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z162,Z3735,Z162,Z162⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z4734 u76 76),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R Z2018 u40 40),Z5320,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2779,(R (R (R Z6855 u30 30) u64 64) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z318,Z3983,Z318,Z318⟩,⟨Z1311,Z4882,Z1311,Z1311⟩,⟨(R u107 Z2239 107),Z5609,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),(R (R Z7239 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4160 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1510 93),(R Z5028 u76 76),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5841,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3313 u124 124),(R (R Z7433 u64 64) u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨Z931,Z4560,Z931,Z931⟩,⟨Z1853,Z5193,Z1853,Z1853⟩,⟨(R u60 Z2637 60),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z194,Z3794,Z194,Z194⟩,⟨Z1102,(R Z4758 u78 78),Z1102,Z1102⟩,⟨(R u104 Z2086 104),Z5382,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u87 Z2831 87),Z6936,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z354,Z4047,Z354,Z354⟩,⟨Z1348,(R (R Z4916 u76 76) u78 78),Z1348,Z1348⟩,⟨(R u107 Z2273 107),Z5631,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3139 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z589,Z4196,Z589,Z589⟩,⟨(R u87 Z1606 87),(R Z5060 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2484,Z5997,Z2484,Z2484⟩,⟨Z3357,(R Z7507 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,Z4600,Z995,Z995⟩,⟨(R u45 Z1899 45),Z5237,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2693 49),(R Z6747 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z251,Z3858,Z251,Z251⟩,⟨(R u87 Z1185 87),Z4789,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5436,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2916 u59 59),(R (R Z7001 u30 30) u94 94),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4083 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z4944 u76 76),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u109 Z2316 109),Z5760,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R Z7358 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4256,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1661,(R Z5083 u78 78),Z1661,Z1661⟩,⟨(R u113 Z2513 113),Z6174,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3417,(R (R Z7603 u30 30) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,Z4672,Z1018,Z1018⟩,⟨Z1975,Z5284,Z1975,Z1975⟩,⟨(R Z2756 u56 56),(R (R Z6797 u30 30) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨Z1213,Z4830,Z1213,Z1213⟩,⟨(R u43 Z2211 43),Z5480,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u60 Z2961 60),(R Z7064 u16 16),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z472,(R Z4124 u78 78),Z472,Z472⟩,⟨(R u60 Z1428 60),(R Z4983 u76 76),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2334 45),Z5790,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3255,(R Z7388 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z776,Z4336,Z776,Z776⟩,⟨Z1743,(R Z5121 u78 78),Z1743,Z1743⟩,⟨(R u49 Z2530 49),Z6294,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3463,(R (R Z7701 u30 30) u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R (R Z7787 u30 30) u94 94),(R u65 Z21 65)⟩,⟨Z905,Z4450,Z905,Z905⟩,⟨(R u43 Z1793 43),(R Z5170 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),(R (R Z6534 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z174,Z3760,Z174,Z174⟩,⟨(R u87 Z1071 87),(R Z4741 u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2038,Z5326,Z2038,Z2038⟩,⟨Z2801,(R (R Z6892 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z328,Z3999,Z328,Z328⟩,⟨Z1321,Z4896,Z1321,Z1321⟩,⟨(R u43 Z2243 43),Z5615,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u60 Z3072 60),(R (R Z7261 u30 30) u94 94),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4167 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z5035 u76 76),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5852,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3321,Z7448,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3609,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,Z4567,Z936,Z936⟩,⟨(R Z1862 u40 40),Z5202,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u120 Z2660 120),(R Z6625 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3810,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1111,(R Z4763 u78 78),Z1111,Z1111⟩,⟨(R u104 Z2090 104),Z5388,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z6950 u30 30) u94 94),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4056 u76 76),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1355 u94 94),(R Z4922 u76 76),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2299 45),Z5637,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7319 u16 16) u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4220,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z5066 u78 78),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2495 49),Z6046,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3375,(R (R Z7532 u30 30) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,Z4624,Z999,Z999⟩,⟨Z1939,Z5241,Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R Z6769 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z261,Z3862,Z261,Z261⟩,⟨(R u87 Z1189 87),Z4794,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2173,Z5442,Z2173,Z2173⟩,⟨(R u113 Z2934 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z429,(R Z4092 u76 76),Z429,Z429⟩,⟨Z1413,(R Z4951 u76 76),Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z5766,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,(R (R (R Z7362 u16 16) u30 30) u94 94),Z3205,Z3205⟩⟩,⟨⟨Z724,Z4289,Z724,Z724⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z5092 u78 78),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u113 Z2518 113),(R (R Z6198 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,(R Z7647 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨Z1025,Z4689,Z1025,Z1025⟩,⟨(R u104 Z1981 104),Z5291,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u120 Z2764 120),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,⟨(R (R Z1223 u23 23) u56 56),Z4836,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u43 Z2223 43),Z5486,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2979,(R (R Z7117 u64 64) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z478,(R Z4130 u78 78),Z478,Z478⟩,⟨(R u60 Z1433 60),(R Z4989 u76 76),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2338 45),Z5809,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3262,(R (R Z7394 u16 16) u64 64),Z3262,Z3262⟩⟩,⟨⟨Z823,Z4350,Z823,Z823⟩,⟨Z1756,(R Z5148 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6330,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R (R Z7734 u30 30) u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R (R Z7792 u30 30) u94 94),(R u65 Z25 65)⟩,⟨Z920,Z4464,Z920,Z920⟩,⟨(R u107 Z1830 107),(R Z5176 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2612 113),(R Z6565 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z183,Z3764,Z183,Z183⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z4745 u76 76),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u120 (R u104 Z2078 104) 120),Z5351,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u120 Z2815 120),(R Z6917 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u87 Z334 87),Z4012,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1333 u30 30),(R (R Z4905 u76 76) u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2247 43),Z5619,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z7293 u16 16),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4182 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1578 27),(R Z5042 u76 76),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5868,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7457 u30 30) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z981 87),Z4581,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1879,Z5212,Z1879,Z1879⟩,⟨(R u120 Z2667 120),Z6694,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,Z4771,Z1128,Z1128⟩,⟨(R u120 (R u104 Z2094 104) 120),Z5406,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨(R u120 Z2877 120),(R (R Z6962 u30 30) u94 94),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z381,(R Z4063 u76 76),Z381,Z381⟩,⟨(R u27 Z1361 27),(R Z4931 u76 76),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2307 45),Z5645,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3179 u64 64),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4232,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1630,(R Z5072 u78 78),Z1630,Z1630⟩,⟨(R u49 Z2505 49),(R (R Z6068 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3388,(R (R (R Z7538 u30 30) u64 64) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3660,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1003,Z4644,Z1003,Z1003⟩,⟨(R Z1964 u40 40),Z5268,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2726 113),Z6779,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨(R u87 Z1193 87),Z4803,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2178,Z5467,Z2178,Z2178⟩,⟨(R u60 Z2947 60),(R Z7021 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4104 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1418 27),(R Z4958 u76 76),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2326 109),Z5772,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3209 u94 94),(R (R (R Z7367 u16 16) u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z749 u16 16),Z4296,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5096 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,(R Z6255 u16 16),Z2522,Z2522⟩,⟨Z3451,(R (R (R Z7655 u30 30) u88 88) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z150,Z3715,Z150,Z150⟩,⟨Z1035,Z4701,Z1035,Z1035⟩,⟨(R u104 Z1985 104),Z5302,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u120 Z2771 120),Z6840,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z297 u78 78),(R Z3902 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1227 u56 56),Z4862,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2228 107),Z5493,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2991,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z495,(R Z4138 u78 78),Z495,Z495⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),(R Z5014 u76 76),(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2358 109),Z5822,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3294,Z7401,Z3294,Z3294⟩⟩,⟨⟨(R Z827 u78 78),Z4368,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1774,(R Z5152 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z6382,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3496,(R (R Z7739 u30 30) u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3557,(R Z7816 u64 64),(R u65 Z30 65)⟩,⟨Z924,Z4468,Z924,Z924⟩,⟨Z1841,(R Z5182 u78 78),Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R (R Z6586 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,Z3771,Z190,Z190⟩,⟨Z1096,(R Z4751 u78 78),Z1096,Z1096⟩,⟨(R u104 Z2082 104),Z5376,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u120 Z2821 120),(R Z6927 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u87 Z343 87),Z4031,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1341,(R (R Z4912 u76 76) u78 78),Z1341,Z1341⟩,⟨(R u43 Z2251 43),Z5625,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3117 45),(R Z7303 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z585,Z4192,Z585,Z585⟩,⟨(R (R Z1596 u23 23) u29 29),(R Z5050 u76 76),(R (R Z1596 u23 23) u29 29),(R (R Z1596 u23 23) u29 29)⟩,⟨Z2477,Z5974,Z2477,Z2477⟩,⟨Z3339,(R Z7485 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,Z4587,Z991,Z991⟩,⟨Z1887,Z5216,Z1887,Z1887⟩,⟨Z2681,(R (R Z6722 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3825,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4782,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5417,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6983 u30 30) u94 94),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u104 Z388 104),(R Z4071 u76 76),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u27 Z1371 27),(R Z4937 u76 76),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2311 45),Z5754,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3183 u30 30),(R (R (R Z7344 u16 16) u30 30) u94 94),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4247,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5079 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6132,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3399,(R (R Z7598 u30 30) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1007,Z4648,Z1007,Z1007⟩,⟨(R Z1969 u40 40),Z5272,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2743,Z6788,Z2743,Z2743⟩⟩,⟨⟨Z272,Z3876,Z272,Z272⟩,⟨(R (R u87 Z1197 87) u88 88),Z4811,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2203,Z5473,Z2203,Z2203⟩,⟨(R u60 Z2957 60),(R Z7036 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z460,(R Z4116 u76 76),Z460,Z460⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z4964 u76 76),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 Z2330 45),Z5778,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7379 u16 16),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z772,Z4320,Z772,Z772⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3456,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3721,Z158,Z158⟩,⟨(R Z1040 u88 88),Z4708,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1994,Z5314,Z1994,Z1994⟩,⟨(R u120 Z2775 120),(R (R Z6849 u30 30) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z302,(R Z3976 u76 76),Z302,Z302⟩,⟨(R u93 Z1287 93),Z4870,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2233 107),Z5501,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2995 u124 124),(R (R Z7193 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4150 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1504 93),(R Z5020 u76 76),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R Z2381 u78 78),Z5830,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u120 Z3304 120),(R (R Z7414 u30 30) u94 94),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4438,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,(R Z5158 u78 78),Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3505,(R Z7762 u64 64),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R (R Z7778 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4447,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R Z5165 u78 78),Z1784,Z1784⟩,⟨(R u49 Z2587 49),(R (R Z6489 u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z164,Z3756,Z164,Z164⟩,⟨(R Z1065 u23 23),(R Z4735 u76 76),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2020 u40 40),Z5321,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2780,(R Z6862 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z321 u23 23),Z3988,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1315,Z4889,Z1315,Z1315⟩,⟨(R u107 Z2240 107),Z5610,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),(R (R Z7248 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4164 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z5030 u76 76),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5842,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3317,(R (R Z7435 u30 30) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z4564,Z932,Z932⟩,⟨(R Z1858 u40 40),Z5195,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u60 Z2642 60),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3795,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,(R Z4759 u78 78),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2087 104) 120),Z5383,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R u87 Z2833 87),(R (R Z6937 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z356,(R (R Z4052 u76 76) u78 78),Z356,Z356⟩,⟨Z1349,(R (R Z4919 u76 76) u78 78),Z1349,Z1349⟩,⟨(R (R Z2294 u76 76) u124 124),Z5632,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7315 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z590 u16 16),Z4204,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1607 87),(R Z5063 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2490 49),Z6014,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,(R (R Z7513 u30 30) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,Z4604,Z996,Z996⟩,⟨(R u45 Z1905 45),Z5238,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2694 49),Z6749,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z255,Z3859,Z255,Z255⟩,⟨(R u87 Z1186 87),Z4790,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5437,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4084 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u27 Z1384 27) u59 59),(R Z4946 u76 76),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u109 Z2317 109),Z5761,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3196,(R Z7359 u16 16),Z3196,Z3196⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4274,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1670,(R Z5086 u78 78),Z1670,Z1670⟩,⟨(R u113 Z2514 113),Z6178,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3418,(R (R (R Z7604 u30 30) u64 64) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,Z4674,Z1019,Z1019⟩,⟨Z1976,Z5286,Z1976,Z1976⟩,⟨(R Z2757 u56 56),Z6801,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨Z1215,Z4831,Z1215,Z1215⟩,⟨(R u43 Z2212 43),Z5481,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 Z2962 60),(R (R Z7067 u16 16) u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z474,(R Z4126 u78 78),Z474,Z474⟩,⟨(R u60 Z1429 60),(R Z4984 u76 76),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2335 45),Z5795,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3258,(R Z7389 u16 16),Z3258,Z3258⟩⟩,⟨⟨Z811,Z4344,Z811,Z811⟩,⟨Z1744,(R Z5122 u78 78),Z1744,Z1744⟩,⟨(R u49 Z2531 49),(R (R Z6314 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3464,(R (R Z7703 u30 30) u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R (R Z7788 u30 30) u94 94),(R u65 Z22 65)⟩,⟨Z906,Z4451,Z906,Z906⟩,⟨(R u43 Z1802 43),(R Z5171 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2603 113),Z6550,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z177,Z3761,Z177,Z177⟩,⟨(R u87 Z1072 87),(R Z4742 u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2048,Z5342,Z2048,Z2048⟩,⟨Z2804,(R Z6900 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u87 Z329 87),Z4009,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1322,Z4897,Z1322,Z1322⟩,⟨(R u43 Z2244 43),Z5616,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7263 u30 30) u94 94),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4168 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R u93 Z1517 93) u94 94),(R Z5036 u76 76),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨Z2435,Z5855,Z2435,Z2435⟩,⟨Z3322,(R Z7452 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z959 u23 23),Z4568,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1863 u40 40),Z5203,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u120 Z2661 120),(R Z6626 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,(R Z4766 u78 78),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2091 104) 120),Z5391,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨(R u120 Z2871 120),Z6955,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4060 u76 76),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1356 u94 94),(R Z4924 u76 76),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2300 45),Z5638,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7322 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 Z625 45),Z4224,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1614 93),(R Z5067 u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2497 49),Z6058,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3378,(R (R Z7534 u30 30) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3653,Z87,Z87⟩,⟨Z1000,Z4626,Z1000,Z1000⟩,⟨Z1943,Z5242,Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z262,Z3863,Z262,Z262⟩,⟨(R u87 Z1190 87),Z4797,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2175,Z5464,Z2175,Z2175⟩,⟨(R u113 Z2937 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4096 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1414 27),(R Z4953 u76 76),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2323 109),Z5767,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3206 u94 94),(R (R (R Z7363 u16 16) u30 30) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z746 u16 16),Z4291,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1676 u88 88),(R Z5093 u78 78),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2519 113),Z6202,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3436,(R (R Z7651 u64 64) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨Z1029,Z4690,Z1029,Z1029⟩,⟨(R u104 Z1982 104),Z5297,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2768,(R Z6824 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z294 u78 78),Z3885,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1224 u23 23) u56 56),Z4837,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R (R u43 Z2225 43) u59 59),Z5487,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨Z2982,(R (R Z7141 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨Z480,(R Z4131 u78 78),Z480,Z480⟩,⟨Z1450,(R Z4990 u76 76),Z1450,Z1450⟩,⟨(R u45 Z2339 45),Z5810,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3263,(R (R Z7396 u16 16) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4352,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1768,(R Z5149 u78 78),Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R Z6346 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,(R (R Z7736 u30 30) u94 94),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3551,(R (R (R Z7793 u30 30) u64 64) u94 94),(R u65 Z27 65)⟩,⟨Z921,Z4465,Z921,Z921⟩,⟨Z1833,(R Z5177 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R Z6570 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z186,Z3765,Z186,Z186⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z4746 u76 76),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u104 Z2079 104),Z5373,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z6920 u16 16) u88 88),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u87 Z336 87),Z4016,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1335,(R (R Z4906 u76 76) u78 78),Z1335,Z1335⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5620,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3105,(R (R Z7295 u16 16) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4184 u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u27 Z1579 27),(R Z5045 u76 76),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5957,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3326,(R (R Z7459 u30 30) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u91 91),Z4583,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u104 Z1881 104),Z5213,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2670,(R Z6715 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,Z4774,Z1131,Z1131⟩,⟨(R u120 (R u104 Z2095 104) 120),Z5407,(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6972 u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4064 u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u27 Z1362 27),(R Z4932 u76 76),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2308 45),Z5646,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7338 u16 16) u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4236,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5073 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2506 113),Z6094,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,(R Z7568 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,Z4645,Z1004,Z1004⟩,⟨(R Z1965 u40 40),Z5269,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2731,(R Z6781 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z269,Z3873,Z269,Z269⟩,⟨(R u87 Z1194 87),Z4804,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2179,Z5468,Z2179,Z2179⟩,⟨(R u60 Z2949 60),(R Z7030 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4113 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1419 27),(R Z4959 u76 76),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2327 109),Z5773,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3210 u94 94),(R (R (R Z7368 u16 16) u30 30) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z755,Z4306,Z755,Z755⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5097 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6256 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3452,(R (R (R Z7656 u30 30) u88 88) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z152,Z3716,Z152,Z152⟩,⟨(R Z1036 u88 88),Z4703,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1987,Z5305,Z1987,Z1987⟩,⟨(R u120 Z2772 120),Z6843,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3970,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1254,Z4863,Z1254,Z1254⟩,⟨(R u107 Z2229 107),Z5494,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2992,(R Z7181 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z505,(R Z4139 u78 78),Z505,Z505⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),(R Z5015 u76 76),(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2360 109),Z5823,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u120 Z3298 120),(R (R Z7402 u30 30) u94 94),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4429,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1775,(R Z5155 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2555 113),(R (R Z6414 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3498,(R (R (R Z7740 u30 30) u64 64) u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3559,(R Z7817 u64 64),(R u65 Z31 65)⟩,⟨Z926,Z4553,Z926,Z926⟩,⟨Z1847,(R Z5185 u78 78),Z1847,Z1847⟩,⟨Z2626,(R (R Z6588 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z191 u76 76),Z3773,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1098,(R Z4752 u78 78),Z1098,Z1098⟩,⟨(R u120 (R u104 Z2083 104) 120),Z5377,(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z6928 u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u87 Z346 87),Z4032,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1342,(R (R Z4913 u76 76) u78 78),Z1342,Z1342⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5626,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u45 Z3119 45),(R Z7304 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z586 u16 16),Z4193,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z5056 u76 76),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u104 Z2479 104),Z5986,(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3351,(R (R Z7492 u30 30) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z4588,Z992,Z992⟩,⟨Z1890,Z5217,Z1890,Z1890⟩,⟨(R u49 Z2682 49),(R Z6730 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨(R (R Z1145 u88 88) u94 94),Z4783,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5433,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2893,Z6988,Z2893,Z2893⟩⟩,⟨⟨Z390,(R Z4072 u76 76),Z390,Z390⟩,⟨(R u27 Z1374 27),(R Z4939 u76 76),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u45 Z2312 45),Z5755,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7353 u16 16) u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4248,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5080 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z6134 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3403,(R (R Z7600 u30 30) u94 94),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,Z4652,Z1008,Z1008⟩,⟨(R u104 Z1970 104),Z5275,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2752,(R Z6792 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z273,Z3877,Z273,Z273⟩,⟨(R (R u87 Z1198 87) u88 88),Z4812,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2204,Z5475,Z2204,Z2204⟩,⟨(R u60 Z2958 60),(R (R Z7056 u16 16) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z466,(R Z4118 u76 76),Z466,Z466⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z4965 u76 76),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u45 Z2331 45),Z5781,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7380 u16 16),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z773,Z4329,Z773,Z773⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5118 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6266 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3458,(R (R Z7672 u64 64) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3722,Z159,Z159⟩,⟨(R Z1041 u88 88),Z4729,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1996,Z5317,Z1996,Z1996⟩,⟨(R u120 Z2776 120),(R (R Z6851 u30 30) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z304,(R Z3978 u78 78),Z304,Z304⟩,⟨(R Z1304 u91 91),Z4874,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2234 107),Z5502,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2996 u124 124),(R (R Z7218 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4151 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1506 93),(R Z5023 u76 76),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5831,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u120 Z3305 120),(R Z7424 u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4440,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,(R Z5159 u78 78),Z1779,Z1779⟩,⟨Z2575,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2575,Z2575⟩,⟨Z3506,(R (R Z7772 u30 30) u94 94),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40634 ok40634)
