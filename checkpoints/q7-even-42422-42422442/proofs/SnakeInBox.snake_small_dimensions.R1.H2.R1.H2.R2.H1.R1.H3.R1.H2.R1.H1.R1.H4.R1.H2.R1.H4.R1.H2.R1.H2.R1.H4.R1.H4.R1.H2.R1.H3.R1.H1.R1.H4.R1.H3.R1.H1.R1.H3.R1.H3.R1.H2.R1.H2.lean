import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s28164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 101716705222793) (lf 864785697058848798) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302231115) (lf 828753600028393480) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 1044936279760633894) (lf 1925227) (lf 1925227))) (node (node (lf 756683911430455428) (lf 107215269789760) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12953460909) (lf 8265060171711282511912) (lf 12953460909) (lf 12953460909)) (node (lf 114912858284177) (lf 1071934784021839884) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488242360368) (lf 8781713125362212110384) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220629) (lf 864791188510081078) (lf 1220629) (lf 1220629)) (node (lf 1515689) (lf 7600959380553625829434) (lf 1515689) (lf 1515689)) (node (lf 1843417) (lf 140748226936846) (lf 1843417) (lf 1843417)) (node (lf 16846250171) (lf 8781587035567761784900) (lf 16846250171) (lf 16846250171))) (node (node (lf 15100813457) (lf 1008893187614048286) (lf 15100813457) (lf 15100813457)) (node (lf 1614019) (lf 101166881595440) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 114361558630480) (lf 1876131) (lf 1876131)) (lf 3195173))) (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 7600896314765679738910) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 7674638242969750470664) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 936842186350624810) (lf 7584194661) (lf 7584194661))) (node (node (lf 147335430619140) (lf 94568940027934) (lf 147335430619140) (lf 147335430619140)) (node (lf 11289920815357025861650) (lf 918839888643194944) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8855378520966094717072) (lf 1071946878649925644) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057660081) (lf 17181376572) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282224791) (lf 918841538850160698) (lf 12282224791) (lf 12282224791)) (node (lf 1126004372998078634) (lf 8265060184905422045248) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056395) (lf 1153018271159943182) (lf 2056395) (lf 2056395)) (node (lf 2105585) (lf 1153051262549065832) (lf 2105585) (lf 2105585))) (node (node (lf 10773348921001831055364) (lf 113261241565262) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172896167502018) (lf 1062957271447396420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 1044942876427747396) (lf 7047258149) (lf 7047258149)) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 129754184655012) (lf 8265060166213724373022) (lf 129754184655012) (lf 129754184655012)) (node (lf 1062970472298815690) (lf 882780298319200264) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129856929871) (lf 101166881407024) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671497359) (lf 94569275613224) (lf 10671497359) (lf 10671497359)) (node (lf 16443187349) (lf 1008922876307046484) (lf 16443187349) (lf 16443187349)) (node (lf 102762974726248130400632852) (lf 107764488110092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 140753864425588) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 918841539252813888) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 116010825875464) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 8781713106670514438158) (lf 1810637) (lf 1810637)) (lf 3293443)) (node (node (lf 11342766215) (lf 1080966174814896186) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 140746615259144) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 792723698397610020) (lf 15369543845) (lf 15369543845)) (lf 3244349))) (node (node (node (lf 13355835527) (lf 107215269134371) (lf 13355835527) (lf 13355835527)) (node (lf 16040419471) (lf 6863008542915004121128) (lf 16040419471) (lf 16040419471)) (node (lf 1712209) (lf 8560226073697495678984) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 8560145030894435418160) (lf 16040911055) (lf 16040911055))) (node (node (lf 114910844559503) (lf 105564660326464) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015777091735) (lf 7527172402059630149686) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777815) (lf 1044949469739221004) (lf 1777815) (lf 1777815)) (node (lf 17248887001) (lf 1099005860212703292) (lf 17248887001) (lf 17248887001))) (node (node (lf 34636696870927) (lf 1080976068271767619) (lf 34636696870927) (lf 34636696870927)) (node (lf 175926223028272) (lf 950352990869733412) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214430691488) (lf 747687708834709540) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3244303)) (node (node (lf 57727112224777) (lf 1008919575893114958) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 7674512142180183867400) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 7674728330355460833316) (lf 62129453998121) (lf 62129453998121)) (lf 3424585)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 6789194545579406164104) (lf 1008900885134966814) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893214411) (lf 1153012773199069192) (lf 13893214411) (lf 13893214411)) (node (lf 8255266859) (lf 1062940778772791334) (lf 8255266859) (lf 8255266859))) (node (node (lf 900812294115631238) (lf 112163273441356) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11879653521) (lf 837769597792239670) (lf 11879653521) (lf 11879653521)) (node (lf 123709085556937) (lf 90170691190796) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 1044932977064640562) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220755) (lf 1008906383028650038) (lf 1220755) (lf 1220755)) (node (lf 34638710399003) (lf 8265060181606887161914) (lf 34638710399003) (lf 34638710399003)) (node (lf 761883) (lf 7674584203072756809742) (lf 761883) (lf 761883)) (node (lf 1711434936395464764) (lf 1153052359644790852) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 319523) (lf 837761899331797032) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 116010826219570) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 107762877497404) (lf 1892515) (lf 1892515)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 15772115115) (lf 7379562407478526738462) (lf 15772115115) (lf 15772115115)) (node (lf 100344827939109294114947084) (lf 1153018270757289992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 8560145027595900534826) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1207006482449645572) (lf 837759151492251678) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12550824083) (lf 1080969475228827712) (lf 12550824083) (lf 12550824083)) (node (lf 696403) (lf 1062940778772611084) (lf 696403) (lf 696403)) (node (lf 141303419117745) (lf 936856486981271620) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 153933104447496) (lf 954865386523361338) (lf 153933104447496) (lf 153933104447496)) (node (lf 9224227823600260169882) (lf 8265096213702441074752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 1044913185855340558) (lf 1810525) (lf 1810525)) (lf 17248952513)) (node (node (lf 11342749829) (lf 837769595913191478) (lf 11342749829) (lf 11342749829)) (node (lf 8412670172895966150788) (lf 666607512983797768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 1071971071261786192) (lf 7852564549) (lf 7852564549)) (lf 3309873))) (node (node (node (lf 13221798021) (lf 3277175) (lf 13221798021) (lf 13221798021)) (node (lf 16040468651) (lf 8265096195010743402526) (lf 16040468651) (lf 16040468651)) (node (lf 44535523139599) (lf 1071931485487333384) (lf 44535523139599) (lf 44535523139599)) (node (lf 1648379043718709326) (lf 1044936280431722544) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 113810124955787) (lf 837761894164414504) (lf 113810124955787) (lf 113810124955787)) (node (lf 134152768077972) (lf 7379535399074901999670) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002018649834406036) (lf 17181376524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662549) (lf 140750239547452) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550660251) (lf 1008913531800387648) (lf 12550660251) (lf 12550660251)) (node (lf 12819325111) (lf 116009885581324) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 6493992585651732906004) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 15503646887) (lf 954868683783176256) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 6493893499862860808200) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 8560081973902582349860) (lf 7047274535) (lf 7047274535)) (lf 3408193))) (node (node (node (lf 1122313) (lf 107213659177000) (lf 1122313) (lf 1122313)) (node (lf 16040583311) (lf 7379535391378320605224) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412361) (lf 1153035862943596552) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946257) (lf 8560172052492199690288) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114910844690577) (lf 113262785298510) (lf 114910844690577) (lf 114910844690577)) (node (lf 855785096552530086) (lf 8265060179407863906358) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 118761350283414) (lf 1099005860212703244) (lf 118761350283414) (lf 118761350283414)) (node (lf 140753864818904) (lf 140753326932028) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 105014166282391) (lf 1080980466318344259) (lf 105014166282391) (lf 105014166282391)) (node (lf 141300197744801) (lf 116010826121254) (lf 141300197744801) (lf 141300197744801)) (node (lf 876645) (lf 1071946882005975076) (lf 876645) (lf 876645)) (lf 3277077)) (node (node (lf 92919941079177) (lf 1080987065535823968) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 87970057519112) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960348811304) (lf 8707800041680603316260) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 7379517371482252951582) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893197963) (lf 7231889363602151653384) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 1153051258119880742) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812045835) (lf 116561319952468) (lf 1812045835) (lf 1812045835)) (node (lf 97318390276241) (lf 1008906383632629814) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085556881) (lf 130852622024716) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419363537) (lf 1153025970157371442) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1745045) (lf 864793387331960867) (lf 1745045) (lf 1745045)) (node (lf 34638576115755) (lf 8855392020763685584954) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 7231889366900686536718) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249034431) (lf 9003056057440805912656) (lf 17249034431) (lf 17249034431))) (node (node (lf 1368227) (lf 954855489643642920) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 130856045183086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 130852622024764) (lf 1990851) (lf 1990851)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 8265006123018195828766) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871749) (lf 8781451894593591590920) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 8560172049193664806954) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789794823) (lf 918823944785068062) (lf 43432789794823) (lf 43432789794823)) (node (lf 8929061901273685835922) (lf 1008916279237279816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 96761050169356) (lf 1745107) (lf 1745107)) (node (lf 9445818464107209818288) (lf 1062963873617641552) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 153937533648904) (lf 1008908582051905594) (lf 153937533648904) (lf 153937533648904)) (node (lf 35738356244535) (lf 8855355999663247949896) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 7674728318260832927758) (lf 6241820749) (lf 6241820749)) (lf 3162371)) (node (node (lf 15369281669) (lf 1008906381753581622) (lf 15369281669) (lf 15369281669)) (node (lf 6912860231) (lf 101164196659208) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 828753601907441700) (lf 16443580645) (lf 16443580645)) (lf 3227955))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 12819243151) (lf 837764099965665320) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465358) (lf 7674701293364533772296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 140749837828144) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 878307491728326696) (lf 13892706439) (lf 13892706439)) (node (lf 34638307680295) (lf 8264979114614571089974) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 129749620326412) (lf 729111) (lf 729111)) (node (lf 2007253) (lf 1071964470836232252) (lf 2007253) (lf 2007253))) (node (node (lf 14832378005) (lf 927851487487967304) (lf 14832378005) (lf 14832378005)) (node (lf 12819292319) (lf 116010825924622) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 8560081965106489327636) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326217)) (node (node (lf 26940786663461) (lf 927851484065415240) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874249) (lf 8781289765007005958152) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1153018272636338212) (lf 15638257831) (lf 15638257831)) (lf 3547567))) (node (node (node (lf 4899020805) (lf 100065222352950) (lf 4899020805) (lf 4899020805)) (node (lf 1071961176731369614) (lf 8264979106917989695528) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843418185) (lf 1153051256106614792) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 8707800048277673082928) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 936845490254913678) (lf 123156846370912) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 855784546461073558) (lf 8855392018564662329398) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 729173) (lf 140753461166092) (lf 729173) (lf 729173)) (node (lf 140753059381432) (lf 8560172060188781084734) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 855771900802154638) (lf 94568604368926) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1153027620231119024) (lf 950363986388828202) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 843843) (lf 101166882226224) (lf 843843) (lf 843843)) (lf 3490073)) (node (node (lf 128105521160359) (lf 7084306415907579953182) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 828752500516749320) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257833) (lf 8781713118765142343716) (lf 15638257833) (lf 15638257833)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 1342130966965346338) (lf 8855256897381701435422) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 42336231399437) (lf 828759097586614280) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 1153019372550635562) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 131954482741360) (lf 11476787339) (lf 11476787339)) (node (lf 8855301943827363070096) (lf 954865387127341114) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178546321) (lf 882795691481792524) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856721) (lf 114361557975100) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691241495) (lf 900827140340645946) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 7822320312737077985344) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810587) (lf 7231916388498450808846) (lf 1810587) (lf 1810587)) (node (lf 17181917374) (lf 1153051260938453072) (lf 17181917374) (lf 17181917374))) (node (node (lf 55528088969221) (lf 102266125287482) (lf 55528088969221) (lf 55528088969221)) (node (lf 112713432342661) (lf 130856044576828) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1062953976402378814) (lf 1876069) (lf 1876069)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693907620) (lf 7822320294045380313118) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306960629957) (lf 1044936277747367944) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218401956012) (lf 9003056036550084984874) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9731956875) (lf 1008895937332641822) (lf 9731956875) (lf 9731956875)) (node (lf 12013838485) (lf 1008918478260535372) (lf 12013838485) (lf 12013838485)) (node (lf 1744981) (lf 1062946276330831884) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 1071984267011932264) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080595979) (lf 1080971125435793466) (lf 2080595979) (lf 2080595979)) (node (lf 1432179320012849182) (lf 8855365009061525962828) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15101305037) (lf 9002947934765865107470) (lf 15101305037) (lf 15101305037)) (lf 3227907)) (node (node (lf 10847144904496058220550) (lf 918836588229263418) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503843527) (lf 936823494652559368) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 8560036937906308562980) (lf 15906676933) (lf 15906676933)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 11476983951) (lf 927836092513239080) (lf 11476983951) (lf 11476983951)) (node (lf 936862535504150670) (lf 7674728314962298044424) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040943823) (lf 1062946276330930224) (lf 16040943823) (lf 16040943823))) (node (node (lf 97316511015049) (lf 102266125443130) (lf 97316511015049) (lf 97316511015049)) (node (lf 11437512784544503578646) (lf 7600923349557583544374) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974871) (lf 1044939574134423564) (lf 974871) (lf 974871)) (node (lf 17248985321) (lf 1071971067906097212) (lf 17248985321) (lf 17248985321))) (node (node (lf 14765260954) (lf 954875282128011340) (lf 14765260954) (lf 14765260954)) (node (lf 1581121) (lf 116009886548010) (lf 1581121) (lf 1581121)) (node (lf 141302345441441) (lf 140747420958740) (lf 141302345441441) (lf 141302345441441)) (lf 3293453)) (node (node (lf 57727649128487) (lf 954875280852942924) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 6493920521460625080328) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1062939679261163556) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 110510650499207) (lf 102264245608506) (lf 110510650499207) (lf 110510650499207)) (node (lf 167130062790696) (lf 7822284270745919422504) (lf 167130062790696) (lf 167130062790696)) (node (lf 114912858317001) (lf 747675606019325964) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129454063665) (lf 8707908134668730171440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 837769597188259894) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 7600923351756606799930) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 738678309348737038) (lf 15101272277) (lf 15101272277)) (node (lf 2056435) (lf 9003056047545201262654) (lf 2056435) (lf 2056435))) (node (node (lf 15100813471) (lf 900806796556959774) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 1062965521945559082) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 936846589766008882) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 128104984289445) (lf 8264898036627138740254) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 8560027915313891016712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145161) (lf 8560081975002093977638) (lf 16175145161) (lf 16175145161)) (lf 3424597))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 128105521225897) (lf 900814494077878302) (lf 128105521225897) (lf 128105521225897)) (node (lf 7181279307) (lf 747672308961034248) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 140749837746214) (lf 7449976939) (lf 7449976939))) (node (node (lf 900799099506311300) (lf 109960827043907) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686289) (lf 8265069178910537269288) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353743) (lf 738671705165299724) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312604388730732592) (lf 9003074054247129382960) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5704425491) (lf 927848737836482614) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 8265042167208377647162) (lf 1531963) (lf 1531963)) (node (lf 1777865) (lf 6125057700878335901710) (lf 1777865) (lf 1777865)) (node (lf 7852630077) (lf 1153035866970128452) (lf 7852630077) (lf 7852630077))) (node (node (lf 15101075617) (lf 1080950781652107294) (lf 15101075617) (lf 15101075617)) (node (lf 1630403) (lf 116010826203184) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 127555698163816) (lf 1925351) (lf 1925351)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 7822257243650597011486) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 8560081958509419560968) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194637) (lf 1044928579018129450) (lf 7584194637) (lf 7584194637))) (node (node (lf 1207006482449645572) (lf 107213927727134) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12550856883) (lf 927847087897952320) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906966672) (lf 792724797103849484) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419314385) (lf 882809992917844030) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159239) (lf 927843783054745658) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078618) (lf 8855355995265201438784) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1663131) (lf 7674647253467540111374) (lf 1663131) (lf 1663131)) (node (lf 2105569) (lf 9003083092232709718120) (lf 2105569) (lf 2105569))) (node (node (lf 1315106069256880132) (lf 116559776448596) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7822338331541218279556) (lf 140751649931332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 140750643003460) (lf 7852630117) (lf 7852630117)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (node (lf 11879669927) (lf 8855355976573503766558) (lf 11879669927) (lf 11879669927)) (node (lf 1062970472097464516) (lf 936823494652952584) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856897103) (lf 855785096081817648) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 113810124972175) (lf 107213927809064) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443023509) (lf 1080980470345105492) (lf 16443023509) (lf 16443023509)) (node (lf 134704470204565) (lf 114361557975052) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679253) (lf 882809985133166652) (lf 7852679253) (lf 7852679253))) (node (node (lf 1532059) (lf 927848738507571264) (lf 1532059) (lf 1532059)) (node (lf 1581247) (lf 116007604027400) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 1153051256509267982) (lf 794719) (lf 794719)) (lf 3326211)) (node (node (lf 15503532199) (lf 900825488254632000) (lf 15503532199) (lf 15503532199)) (node (lf 57729259987013) (lf 6051171642093026263048) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 7010555471708161441828) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277119))) (node (node (node (lf 11208417415) (lf 89620802043934) (lf 11208417415) (lf 11208417415)) (node (lf 12819161231) (lf 7084369471799921393704) (lf 12819161231) (lf 12819161231)) (node (lf 44535523156041) (lf 8707800026287440527368) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958095) (lf 8707718983484380266544) (lf 1958095) (lf 1958095))) (node (node (lf 97317584773257) (lf 105564659540032) (lf 97317584773257) (lf 97317584773257)) (node (lf 101717107859607) (lf 7600959378354602573878) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 1071971067906097164) (lf 1728711) (lf 1728711)) (node (lf 17248886969) (lf 140753058463804) (lf 17248886969) (lf 17248886969))) (node (node (lf 10551960965571011592206) (lf 954876383787122766) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223011888) (lf 950356289404665892) (lf 175926223011888) (lf 175926223011888)) (node (lf 1153045214430625952) (lf 792723705108496420) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3293455)) (node (node (lf 57727649128457) (lf 1080977169931173966) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 8781316786604770230280) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040680) (lf 8781532974780047196196) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 1080958479173025822) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15772262603) (lf 6494019600652427411464) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 140748628918310) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812294115631236) (lf 113259361976387) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16174686377) (lf 864791195556511798) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579145) (lf 96767761055756) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363561) (lf 1062947375842558002) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408787) (lf 1008913531129298998) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 8265069188806141919290) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007691) (lf 8781388847497343172622) (lf 1007691) (lf 1007691)) (node (lf 1711434935858593852) (lf 1153055658179723332) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 352291) (lf 864783497096069160) (lf 352291) (lf 352291)) (node (lf 46734143692805) (lf 14161477692) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990891) (lf 114359947362364) (lf 1990891) (lf 1990891)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 7527136360068471586846) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939107644646129676) (lf 801715504489578504) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 8707718980185845383210) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 147339658502148) (lf 878304192522305566) (lf 147339658502148) (lf 147339658502148)) (node (lf 16308986035) (lf 918844286689706056) (lf 16308986035) (lf 16308986035)) (node (lf 680003) (lf 882798990016725004) (lf 680003) (lf 680003)) (node (lf 9445818464107210014928) (lf 1044942878038360132) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1261056275651919880) (lf 954865381221621818) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362575931) (lf 8855392024062220468288) (lf 4362575931) (lf 4362575931)) (node (lf 6510321749) (lf 1062927584633257998) (lf 6510321749) (lf 6510321749)) (lf 17248821441)) (node (node (lf 15369314469) (lf 864791193677463606) (lf 15369314469) (lf 15369314469)) (node (lf 1630279) (lf 738665108095467528) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 140751448309840) (lf 7852564517) (lf 7852564517)) (lf 3326257))) (node (node (node (lf 882795696851320965) (lf 3449251) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 12819243175) (lf 8855392005370522796062) (lf 12819243175) (lf 12819243175)) (node (lf 61028331806735) (lf 1098953083654209544) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648379043718676558) (lf 1062950678941237296) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 13892706443) (lf 878304193193394216) (lf 13892706443) (lf 13892706443)) (node (lf 134152365310100) (lf 7527109351664846848054) (lf 134152365310100) (lf 134152365310100)) (node (lf 9002984002601856041108) (lf 107756703416332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007283) (lf 936856480001851452) (lf 2007283) (lf 2007283))) (node (node (lf 12550627475) (lf 1080969474624847936) (lf 12550627475) (lf 12550627475)) (node (lf 12819325087) (lf 14161477644) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 7231862348601457147924) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529)) (node (node (lf 15503515783) (lf 1008911879311720512) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745221) (lf 639585917903945736) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 8707655926492527198244) (lf 7449927719) (lf 7449927719)) (lf 3440961))) (node (node (node (lf 2751537159) (lf 11544060048) (lf 2751537159) (lf 2751537159)) (node (lf 855780697633505422) (lf 7527109343968265453608) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843434569) (lf 8781695088973470040072) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946225) (lf 8707746005082144538672) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 792721505079378056) (lf 116559776604244) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 855785096552530070) (lf 8855355989767643299894) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1777753) (lf 140753058463756) (lf 1777753) (lf 1777753)) (node (lf 140753864818872) (lf 140753461166140) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 720663361889681550) (lf 1080980471888609364) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 106115288670369) (lf 950356289807319082) (lf 106115288670369) (lf 106115288670369)) (node (lf 942181) (lf 140748495519780) (lf 942181) (lf 942181)) (lf 3375385)) (node (node (lf 128104447402149) (lf 774711505487986718) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 936836692550746120) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960214593576) (lf 8781587017975575740452) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3440973)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 7527091324072197799966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8634004080183119200394) (lf 7674611221371986198536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 7231916403891613597738) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 123154966773827) (lf 2885787659) (lf 2885787659)) (node (lf 132503030833321) (lf 1080963977670688822) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579089) (lf 17181179916) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363505) (lf 1153035865762168882) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 8855446063959214129210) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810643) (lf 8560054940210190172174) (lf 1810643) (lf 1810643)) (node (lf 17248936127) (lf 1153049061915164752) (lf 17248936127) (lf 17248936127))) (node (node (lf 1400995) (lf 1008898685172187176) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 134154580066420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 17181179964) (lf 1990819) (lf 1990819)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 8855301933377975222302) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301381) (lf 101164197052424) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994218402152652) (lf 1153029268155433002) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1215988393071165446) (lf 918841536971112478) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12416606373) (lf 1080973873275338824) (lf 12416606373) (lf 12416606373)) (node (lf 1728707) (lf 882802288551657484) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 1098992670636671056) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 153937533632520) (lf 1008908577555374138) (lf 153937533632520) (lf 153937533632520)) (node (lf 35738356244511) (lf 7822347338732888768584) (lf 35738356244511) (lf 35738356244511)) (node (lf 761941) (lf 8781532962685419290638) (lf 761941) (lf 761941)) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 1080963975791640630) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893181639) (lf 74770817318920) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 7010510435711887654948) (lf 15638241477) (lf 15638241477)) (lf 3277107))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 16040583345) (lf 864785697729937448) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929432590) (lf 8560145008904202862600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 882802288551755824) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892837519) (lf 954870334661230632) (lf 13892837519) (lf 13892837519)) (node (lf 65424633258023) (lf 8855274924974350483510) (lf 65424633258023) (lf 65424633258023)) (node (lf 680007) (lf 130849266171916) (lf 680007) (lf 680007)) (node (lf 7986896951) (lf 140750642249788) (lf 7986896951) (lf 7986896951))) (node (node (lf 10738679956) (lf 954873085252239432) (lf 10738679956) (lf 10738679956)) (node (lf 1564855) (lf 936826793389326350) (lf 1564855) (lf 1564855)) (node (lf 1585320401457315920) (lf 140749837598740) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178765)) (node (node (lf 22542605918217) (lf 954873081829687368) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 1152999579059339272) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 1044936279626416164) (lf 16040911015) (lf 16040911015)) (lf 3178821))) (node (node (node (lf 4899282953) (lf 107214598701110) (lf 4899282953) (lf 4899282953)) (node (lf 1071961176731336846) (lf 8855274917277769089064) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192781) (lf 9003083039456151584776) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 8781587024572645507120) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936845490254913672) (lf 123156845822019) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12953526455) (lf 8855446061760190873654) (lf 12953526455) (lf 12953526455)) (node (lf 6510288969) (lf 6272559595874242691086) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 8560226103384309628990) (lf 2056315) (lf 2056315))) (node (node (lf 855771350710796430) (lf 819742003264143390) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231119008) (lf 950367284923760682) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942187) (lf 96767761154096) (lf 942187) (lf 942187)) (lf 3522841)) (node (node (lf 128104447402121) (lf 7379454321087469649950) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 738665109706276872) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145189) (lf 828759099599880230) (lf 16175145189) (lf 16175145189)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 1342130965958639626) (lf 7084387480700872769566) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928820162629) (lf 792708305234821128) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 882806693443436586) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 756691601501478942) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1008908582655885370) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 936838887815544844) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856689) (lf 127555697705020) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546515) (lf 918836583665713187) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610987) (lf 8265042170506912530496) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728715) (lf 7674638246268285353998) (lf 1728715) (lf 1728715)) (node (lf 140754267521214) (lf 1153052360450097232) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 1315073083908046852) (lf 105564660170816) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 117111478853765) (lf 17180549180) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 1071961175657136190) (lf 7315726437) (lf 7315726437)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907620) (lf 8265042151815214858270) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132676) (lf 1062950676256882696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 828760199782613040) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113809185431691) (lf 1008913529518686238) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443138213) (lf 1080976072298594380) (lf 16443138213) (lf 16443138213)) (node (lf 64327135043605) (lf 1071953475719790604) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 140753059119208) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959676955) (lf 900825489529700416) (lf 3959676955) (lf 3959676955)) (node (lf 12953575611) (lf 8265096220299510841420) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 1153035863346249742) (lf 1843421) (lf 1843421)) (lf 3252619)) (node (node (lf 88859811120682653817520134) (lf 927843787484020794) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165191) (lf 1044909887320064008) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 1153012775078117412) (lf 15906676901) (lf 15906676901)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 16040419495) (lf 954857690277511208) (lf 16040419495) (lf 16040419495)) (node (lf 1071971074416656526) (lf 8560172030501967134728) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1958123) (lf 1071953475719888944) (lf 1958123) (lf 1958123))) (node (node (lf 114908697059465) (lf 102266124656698) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437512784544503480342) (lf 7822284278442500816950) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038938879508502) (lf 936856480001851404) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17248985305) (lf 140751447654460) (lf 17248985305) (lf 17248985305))) (node (node (lf 14765211796) (lf 954875284275494988) (lf 14765211796) (lf 14765211796)) (node (lf 35738356260913) (lf 14161477792) (lf 35738356260913) (lf 35738356260913)) (node (lf 141302345375905) (lf 8560145015501272629268) (lf 141302345375905) (lf 141302345375905)) (lf 3326221)) (node (node (lf 57727112241161) (lf 1008918476381487180) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 666607515668217864) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454243913) (lf 140748494700580) (lf 62129454243913) (lf 62129454243913)) (lf 3293509))) (node (node (node (lf 92918464454789) (lf 107214867136570) (lf 92918464454789) (lf 92918464454789)) (node (lf 1369155863667154984) (lf 8265006128515753967656) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085573325) (lf 792711602964119564) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992464) (lf 8781695110963702595632) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 878304194132918326) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 7822284280641524072506) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 792721504877281294) (lf 14564368585) (lf 14564368585)) (node (lf 2056427) (lf 8781713133058793504830) (lf 2056427) (lf 2056427))) (node (node (lf 106113677910161) (lf 918821195066474526) (lf 106113677910161) (lf 106113677910161)) (node (lf 565315) (lf 1071972721200316458) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 12349341756) (lf 1925349) (lf 1925349)) (lf 3473695)) (node (node (lf 101716168319113) (lf 8855193846986918133790) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 8781388844198808289288) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145129) (lf 8707655927592038826022) (lf 16175145129) (lf 16175145129)) (lf 3473749))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 128104984289417) (lf 918828892587393054) (lf 128104984289417) (lf 128104984289417)) (node (lf 5167996939) (lf 7674593206973476683784) (lf 5167996939) (lf 5167996939)) (node (lf 7315742763) (lf 936839987327369254) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454313395251101828) (lf 109964250185800) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174686381) (lf 8855364989270316662824) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573265) (lf 882786895388639244) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107241) (lf 1153051258790969392) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5704425477) (lf 954863187500105782) (lf 5704425477) (lf 5704425477)) (node (lf 34638710399027) (lf 8855337977568157040698) (lf 34638710399027) (lf 34638710399027)) (node (lf 761931) (lf 6493992582353198022670) (lf 761931) (lf 761931)) (node (lf 1711434936395595868) (lf 1153049061109858372) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1008911880453079184) (lf 94569275457576) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663171) (lf 101166881693744) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 129754721419372) (lf 1990887) (lf 1990887)) (lf 3260709))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 8264979101420431556638) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 8781442887394336833544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749317144652) (lf 1062942977796046890) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1207006482449645572) (lf 819744752982736926) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12282388627) (lf 954868685662224448) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609906933904) (lf 91263491948556) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419314353) (lf 1044939579503476798) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 819742003734659206) (lf 927848738104918074) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126004372998013082) (lf 8265069192104676802624) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056347) (lf 882806691564388366) (lf 2056347) (lf 2056347)) (node (lf 2105537) (lf 1153052362060709992) (lf 2105537) (lf 2105537))) (node (node (lf 11611218085) (lf 123156846215264) (lf 11611218085) (lf 11611218085)) (node (lf 8412634141899923931268) (lf 140753327775852) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 1044949473497514064) (lf 7315693637) (lf 7315693637)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3277173) (lf 11074183301) (lf 11074183301)) (node (lf 12819243179) (lf 8265069173412979130398) (lf 12819243179) (lf 12819243179)) (node (lf 1062970472298815684) (lf 1044909887320457224) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1648379043718709350) (lf 882806693846089776) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 13892722831) (lf 837761893560287267) (lf 13892722831) (lf 13892722831)) (node (lf 101167016476820) (lf 1080987067414872160) (lf 101167016476820) (lf 101167016476820)) (node (lf 9003002018649834406084) (lf 127555697704972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852564565) (lf 1044939574134423612) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671579283) (lf 954870336271843392) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 950373879711924232) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 882793497827508244) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 127005875314855) (lf 918839886764146752) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 6124958618387998687240) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 7231916400593078714404) (lf 7449944167) (lf 7449944167)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 86871082819614) (lf 13356032135) (lf 13356032135)) (node (lf 16040583335) (lf 8264961092519480180776) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412365) (lf 8781587002582412951560) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 8781505959779352690736) (lf 1974385) (lf 1974385))) (node (node (lf 114909770817673) (lf 107215270019136) (lf 114909770817673) (lf 114909770817673)) (node (lf 100617327796375) (lf 7822320307239519846454) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728663) (lf 140751447654412) (lf 1728663) (lf 1728663)) (node (lf 17248755897) (lf 1071986461069115452) (lf 17248755897) (lf 17248755897))) (node (node (lf 10551960982613777399830) (lf 1008919579315667022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691389105) (lf 1044951123033391140) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214162190496) (lf 882795697656070180) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3326223)) (node (node (lf 97318121824421) (lf 1008922874427998292) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 792721504474628104) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 1153029267752779812) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539273)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 6863008537417445982238) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980235) (lf 828755799051681800) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 8560145025396877279270) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 113262785069134) (lf 1138699) (lf 1138699)) (node (lf 12953460881) (lf 918834391085056054) (lf 12953460881) (lf 12953460881)) (node (lf 114912724066449) (lf 12349341708) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192074449) (lf 140749434224690) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220741) (lf 1080963977066709046) (lf 1220741) (lf 1220741)) (node (lf 33539064487963) (lf 8855364999165921312826) (lf 33539064487963) (lf 33539064487963)) (node (lf 614427) (lf 747675607495917582) (lf 614427) (lf 614427)) (node (lf 1711431637323710524) (lf 8707908152260916215888) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 417827) (lf 900812294115098664) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 116011631575108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 127554087092284) (lf 1925315) (lf 1925315)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 7600923336363444011038) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114897932) (lf 7010564463514253410312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 1153025969620500522) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 927851485944463432) (lf 16308920467) (lf 16308920467)) (node (lf 942163) (lf 1044928579017981964) (lf 942163) (lf 942163)) (node (lf 9445818464107210014896) (lf 1062957276547874884) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 153937533648916) (lf 954870335869190202) (lf 153937533648916) (lf 153937533648916)) (node (lf 173727132655674) (lf 8855446067257749012544) (lf 173727132655674) (lf 173727132655674)) (node (lf 6510321741) (lf 140747018305550) (lf 6510321741) (lf 6510321741)) (lf 17248952545)) (node (node (lf 11611185285) (lf 900819990696493110) (lf 11611185285) (lf 11611185285)) (node (lf 5302198343) (lf 765686706262343688) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 140753327358060) (lf 6778560549) (lf 6778560549)) (lf 3162419))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 11879637135) (lf 8855446048566051340318) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465414) (lf 140746615652360) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1648378493627318350) (lf 1071957878195994672) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10671480967) (lf 864783491727163427) (lf 10671480967) (lf 10671480967)) (node (lf 134152767963284) (lf 7600896327959819272246) (lf 134152767963284) (lf 134152767963284)) (node (lf 9003002017000365523092) (lf 114354578489356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 1044942872669356092) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627467) (lf 1080971125838446656) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 17181597708) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600517712) (lf 8560054943508725055508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227913)) (node (node (lf 8486322021408760414342) (lf 1080969473349779520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166948361) (lf 7231763262812585050120) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 8781442902787499622436) (lf 16040927463) (lf 16040927463)) (lf 3506497))) (node (node (node (lf 4899020807) (lf 11543904323) (lf 4899020807) (lf 4899020807)) (node (lf 1071961176731369638) (lf 7600896320263237877800) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192783) (lf 1153049057083326472) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913489) (lf 1153029268558086192) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936836693155233928) (lf 116561320181844) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 828762948696850582) (lf 8855364996966898057270) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510288981) (lf 1071986461069115404) (lf 6510288981) (lf 6510288981)) (node (lf 140753864687800) (lf 140753863868476) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 855771900802187414) (lf 1080987068958376032) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197630113) (lf 116010826154026) (lf 141300197630113) (lf 141300197630113)) (node (lf 876647) (lf 936839992696242214) (lf 876647) (lf 876647)) (lf 3408153)) (node (node (lf 101716705222823) (lf 6715371534432717832222) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107668971721) (lf 6125057697579801018376) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145191) (lf 1153035864822644772) (lf 16175145191) (lf 16175145191)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 7822239229252087496734) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8560054936911655288840) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 8560081977201117233194) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 123158389719136) (lf 5033271307) (lf 5033271307)) (node (lf 132503030833297) (lf 864793394579767354) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353737) (lf 747687700647411724) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 8781695112063214223410) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253975) (lf 864793387533336634) (lf 253975) (lf 253975)) (node (lf 94905178124558541550600218) (lf 7527172407557188288576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810635) (lf 9002776797980024717326) (lf 1810635) (lf 1810635)) (node (lf 16846282943) (lf 8781713142954398154832) (lf 16846282943) (lf 16846282943))) (node (node (lf 1466531) (lf 1080956279210246184) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 116012436029500) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 936853186835775550) (lf 1597603) (lf 1597603)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 7527172388865490616350) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 882806691161735176) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152620) (lf 8560226092389193351210) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1216014781350232070) (lf 927848736225869854) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12416606357) (lf 927853684967718988) (lf 12416606357) (lf 12416606357)) (node (lf 1990867) (lf 936845484885409804) (lf 1990867) (lf 1990867)) (node (lf 9445818463007429755056) (lf 140751448506448) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 8265069196502723313736) (lf 35738356211743) (lf 35738356211743)) (node (lf 761933) (lf 1153029266276384782) (lf 761933) (lf 761933)) (lf 3195139)) (node (node (lf 10846928731713944436742) (lf 864793392700719162) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15503794375) (lf 855758700151930888) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 7231871364596804927524) (lf 15638241445) (lf 15638241445)) (lf 3309875))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 16040468623) (lf 900814494748966952) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967695) (lf 8781505937789120135176) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974511) (lf 936845484885508144) (lf 1974511) (lf 1974511))) (node (node (lf 7600770206283894702214) (lf 100067102187574) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437260579116744491030) (lf 7379562420672666271798) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974919) (lf 17180360716) (lf 974919) (lf 974919)) (node (lf 7986798647) (lf 1044949469739221052) (lf 7986798647) (lf 7986798647))) (node (node (lf 120957017735316) (lf 1080973874818842696) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819292319) (lf 936826794194632718) (lf 12819292319) (lf 12819292319)) (node (lf 123709890896033) (lf 1044916484390223892) (lf 123709890896033) (lf 123709890896033)) (lf 3195149)) (node (node (lf 57727112241189) (lf 1008916277358231624) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 720657313366704136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 140749837729828) (lf 15503777959) (lf 15503777959)) (lf 3195205))) (node (node (node (lf 9740205152082650513412) (lf 102264245534755) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1450033) (lf 7379562412976084877352) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 1153055654153191432) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 9002947953457562779696) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1204243) (lf 123158389948512) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 7379562422871689527354) (lf 12416639145) (lf 12416639145)) (node (lf 794713) (lf 6493920524759159963662) (lf 794713) (lf 794713)) (node (lf 1007731) (lf 8707908142365311565886) (lf 1007731) (lf 1007731))) (node (node (lf 10805829777) (lf 837756401773658142) (lf 10805829777) (lf 10805829777)) (node (lf 1153027620231053472) (lf 950373881993625642) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 876611) (lf 882802294725836848) (lf 876611) (lf 876611)) (lf 3359007)) (node (node (lf 101716705222821) (lf 7527028273677414498334) (lf 101716705222821) (lf 101716705222821)) (node (lf 7969930299079227113608) (lf 7231862342004387381256) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241481) (lf 7010555472807673069606) (lf 15638241481) (lf 15638241481)) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 10994736881380117200906) (lf 7379535385880762466334) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535388872717) (lf 7010555456314998652936) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1044936280029069354) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 756691603313459230) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357227327522) (lf 1080966176693944378) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8855446076609906966728) (lf 1044925280483049484) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419347153) (lf 129754720993340) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282159251) (lf 918836589504331834) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 8855337980866691924032) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 8560081961807954444302) (lf 2056403) (lf 2056403)) (node (lf 17181819070) (lf 1153055658985029712) (lf 17181819070) (lf 17181819070))) (node (node (lf 1315106069458231330) (lf 109962706681928) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 125907571875973) (lf 17181597756) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 140750240350270) (lf 7852597349) (lf 7852597349)) (lf 3260715))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 129754184655018) (lf 8855337962174994251806) (lf 129754184655018) (lf 129754184655018)) (node (lf 990906280989769924) (lf 140749837500424) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080994217999302828) (lf 7010564485504485965872) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 87420906365063) (lf 1080953531370700830) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416491669) (lf 954876382243618894) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400632900) (lf 140749299908620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 1099008063799459948) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 900827140743299136) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 950349690455752712) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 8781695092272004923406) (lf 14832804045) (lf 14832804045)) (lf 3260675)) (node (node (lf 10847144912192639614982) (lf 954865385248292922) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503777927) (lf 1071931485486940168) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 6567833613938326896676) (lf 16443547845) (lf 16443547845)) (lf 3506491))) (node (node (node (lf 10134610055) (lf 10939924547) (lf 10134610055) (lf 10134610055)) (node (lf 12819193999) (lf 1008900885806055464) (lf 12819193999) (lf 12819193999)) (node (lf 1071971074416623758) (lf 8781532959386884407304) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911055) (lf 140749300006960) (lf 16040911055) (lf 16040911055))) (node (node (lf 97317584773263) (lf 107214867365946) (lf 97317584773263) (lf 97317584773263)) (node (lf 101717107957927) (lf 8265006136212335362102) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777875) (lf 1071964470836232204) (lf 1777875) (lf 1777875)) (node (lf 17248985273) (lf 1062977062656868412) (lf 17248985273) (lf 17248985273))) (node (node (lf 14765260948) (lf 1008918477656555596) (lf 14765260948) (lf 14765260948)) (node (lf 175926223028284) (lf 14161281084) (lf 175926223028284) (lf 175926223028284)) (node (lf 1153045214430691536) (lf 8781587009179482718228) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3162383)) (node (node (lf 26940786647049) (lf 1080976070419546188) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 7010429355525432049672) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273269289) (lf 7674701308757696561188) (lf 57731273269289) (lf 57731273269289)) (lf 3342661))) (node (node (node (lf 110510650499205) (lf 105564056191040) (lf 110510650499205) (lf 110510650499205)) (node (lf 167133284016168) (lf 8855301938875533361192) (lf 167133284016168) (lf 167133284016168)) (node (lf 132505178595533) (lf 78069352218636) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992432) (lf 9003056039848619868208) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 864791188308672547) (lf 12013723795) (lf 12013723795)) (node (lf 12953526441) (lf 8265006138411358617658) (lf 12953526441) (lf 12953526441)) (node (lf 1777877) (lf 936836692953399310) (lf 1777877) (lf 1777877)) (node (lf 2056379) (lf 1153051259730493502) (lf 2056379) (lf 2056379))) (node (node (lf 123705863954577) (lf 927828394321231902) (lf 123705863954577) (lf 123705863954577)) (node (lf 581699) (lf 1098994318964588586) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 104465953980478) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 128105521160357) (lf 819749700785061918) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 1153011673687425032) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638012073) (lf 1153018272770555942) (lf 15638012073) (lf 15638012073)) (lf 3490133))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 128105521160329) (lf 954857689606422558) (lf 128105521160329) (lf 128105521160329)) (node (lf 7181295691) (lf 8560036922513145774088) (lf 7181295691) (lf 7181295691)) (node (lf 7449960491) (lf 1044926379994873894) (lf 7449960491) (lf 7449960491))) (node (node (lf 900812293645844612) (lf 112159850332227) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953460905) (lf 8265096200508301541416) (lf 12953460905) (lf 12953460905)) (node (lf 132505178595473) (lf 1044916484389896204) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 1153052358302613552) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1243039678052057092) (lf 954870335600754742) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638710399019) (lf 7822338323837052616762) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007709) (lf 7231862345302922264590) (lf 1007709) (lf 1007709)) (node (lf 1711434936395595836) (lf 1153051260133146692) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 303139) (lf 819747500822282280) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 116010288382000) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 17181376672) (lf 1892547) (lf 1892547)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 8855274911780210950174) (lf 12550758539) (lf 12550758539)) (node (lf 100344827885064449117683724) (lf 9002803816279254106120) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 140748897353770) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 147339658502154) (lf 878301993499017246) (lf 147339658502154) (lf 147339658502154)) (node (lf 16308953267) (lf 1008911881190768704) (lf 16308953267) (lf 16308953267)) (node (lf 8855446076609772716176) (lf 855775192826560524) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 140750240546878) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675913) (lf 954865381221548067) (lf 1543675913) (lf 1543675913)) (node (lf 1126002723126591642) (lf 8855365002464456196160) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126020867216195738) (lf 882783596854083598) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 17248952545) (lf 1153052362329145452) (lf 17248952545) (lf 17248952545))) (node (node (lf 95119098552453) (lf 131952939237488) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 639585914816921608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 1062963872007028816) (lf 7315693605) (lf 7315693605)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 11879669903) (lf 8855364983772758523934) (lf 11879669903) (lf 11879669903)) (node (lf 1695823) (lf 1062924286098374664) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995278) (lf 936849889374634032) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671480971) (lf 837761900606865448) (lf 10671480971) (lf 10671480971)) (node (lf 134152768077988) (lf 7084387493895012302902) (lf 134152768077988) (lf 134152768077988)) (node (lf 8117540287063797563540) (lf 129754720993292) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1675403390463279188) (lf 1062953972912341052) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10671579275) (lf 1008911880586788928) (lf 10671579275) (lf 10671579275)) (node (lf 12819325111) (lf 1044951121154342920) (lf 12819325111) (lf 12819325111)) (node (lf 778271) (lf 936836693356052500) (lf 778271) (lf 778271)) (lf 3547567)) (node (node (lf 12282290311) (lf 927847086018904128) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 6272532570977943535624) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 7674638258362913259556) (lf 7986815079) (lf 7986815079)) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 107212988088350) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040386703) (lf 7084387486198430908456) (lf 16040386703) (lf 16040386703)) (node (lf 62127843434573) (lf 9002947931467330224136) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 7674728336952530599984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114910844559497) (lf 112163273670732) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015642742935) (lf 8265042165009354391606) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 1071984262045827084) (lf 1630359) (lf 1630359)) (node (lf 15638143161) (lf 1099008059235991612) (lf 15638143161) (lf 15638143161))) (node (node (lf 10551960982613777367054) (lf 1008922877850550356) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691323553) (lf 950352991003951142) (lf 106115691323553) (lf 106115691323553)) (node (lf 843877) (lf 936838893184614436) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 101716168335525) (lf 1080980468466057300) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 101165808287752) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282128667113555558440) (lf 8560226089090658467876) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 8560118005452542083208) (lf 7084369466302363254814) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772278987) (lf 765686707470549000) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 1153035864956862502) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 116559172468820) (lf 1006739467) (lf 1006739467)) (node (lf 16174686353) (lf 954863188104085558) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353741) (lf 114359947362316) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 8707718984583891894322) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408773) (lf 1080971125167358006) (lf 14295408773) (lf 14295408773)) (node (lf 67624059232307) (lf 8265096210403906191418) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007643) (lf 7674593210272011567118) (lf 1007643) (lf 1007643)) (node (lf 17249034479) (lf 8781695128555888640080) (lf 17249034479) (lf 17249034479))) (node (node (lf 1351843) (lf 927833891879370792) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 129756533555308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 129753110380604) (lf 1925283) (lf 1925283)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 7822284265248361283614) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 7674647250169005228040) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 7674728333653995716650) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43432789794827) (lf 900827138461597726) (lf 43432789794827) (lf 43432789794827)) (node (lf 133603213631667) (lf 954873083708735560) (lf 133603213631667) (lf 133603213631667)) (node (lf 679955) (lf 101166881308684) (lf 679955) (lf 679955)) (node (lf 8892402629997261095088) (lf 140750643200068) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1261056275651919880) (lf 1008908577555300387) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564735) (lf 7600977402648716738632) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 8560145012202737745934) (lf 794717) (lf 794717)) (lf 17248821441)) (node (node (lf 15369347237) (lf 954863186225037366) (lf 15369347237) (lf 15369347237)) (node (lf 4899528711) (lf 792708304429219848) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 6494001601647080685604) (lf 15906709733) (lf 15906709733)) (lf 3195187))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 16040468647) (lf 819749701456150568) (lf 16040468647) (lf 16040468647)) (node (lf 100948774286038799349235726) (lf 7231979435594699227144) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194347) (lf 1098979475960266800) (lf 16175194347) (lf 16175194347))) (node (node (lf 113810124955783) (lf 864783491928686632) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 127550328635404) (lf 729159) (lf 729159)) (node (lf 2007269) (lf 1062957271447273532) (lf 2007269) (lf 2007269))) (node (node (lf 10805797013) (lf 918844288233209928) (lf 10805797013) (lf 10805797013)) (node (lf 12819325087) (lf 950352989393338382) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348696) (lf 7231916391796985692180) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293449)) (node (node (lf 1384489) (lf 918844284810657864) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 7674485120582419595272) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 9002803831672416895012) (lf 15638257863) (lf 15638257863)) (lf 3522881))) (node (node (node (lf 2751537157) (lf 13087637648) (lf 2751537157) (lf 2751537157)) (node (lf 1071953479747289230) (lf 7822257249148155150376) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750395977) (lf 8781713103371979554824) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 8560226095687728234544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 936845489248256136) (lf 123156845821987) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 855785096552431766) (lf 8265096208204882935862) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973385289) (lf 140753326931980) (lf 5973385289) (lf 5973385289)) (node (lf 134155989614776) (lf 7674728344649111994430) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 855771900802187406) (lf 756691608480841758) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 869299194036617376) (lf 116009885728810) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 942183) (lf 936842191719497770) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 128104984289447) (lf 6862945487022662680606) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 6493992579054663139336) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 1153049058962374692) (lf 15638257865) (lf 15638257865)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 1342104577679573002) (lf 8264961087021922041886) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 44535388921925) (lf 9002776794681489833992) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 8707664936990316838954) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 131951059927107) (lf 2885804043) (lf 2885804043)) (node (lf 132503030800529) (lf 900822191598796858) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709085524113) (lf 792723697592205324) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347177) (lf 107764488110140) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 450583) (lf 878307492936286266) (lf 450583) (lf 450583)) (node (lf 105015911276715) (lf 7600959383852160712768) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 828759097989267470) (lf 2056413) (lf 2056413)) (node (lf 17181917422) (lf 9003074071839315427408) (lf 17181917422) (lf 17181917422))) (node (node (lf 1351717) (lf 100067102031926) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 129756532932668) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1044939577892864062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 96768634470564) (lf 7600959365160463040542) (lf 96768634470564) (lf 96768634470564)) (node (lf 130306960662733) (lf 936849886690279432) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855504637150434525356) (lf 1153035865225297962) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87420906365067) (lf 954870333990141982) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443187379) (lf 954875282731991116) (lf 16443187379) (lf 16443187379)) (node (lf 1728659) (lf 1044931877552914444) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 1062977067757174888) (lf 1990771) (lf 1990771))) (node (node (lf 2080595987) (lf 1080966176089964602) (lf 2080595987) (lf 2080595987)) (node (lf 34638576148511) (lf 8855365006862502707272) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305045) (lf 8560226076996030562318) (lf 15101305045) (lf 15101305045)) (lf 3219847)) (node (node (lf 10847144912192706764834) (lf 900822189719748666) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13490512007) (lf 882780298318807048) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 7674593222366639472676) (lf 16443613413) (lf 16443613413)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 12819194023) (lf 918828893258481704) (lf 12819194023) (lf 12819194023)) (node (lf 1071971074416656582) (lf 9002866866674037407752) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194319) (lf 1044931877553012784) (lf 16175194319) (lf 16175194319))) (node (node (lf 88520417992841) (lf 102266124582947) (lf 88520417992841) (lf 88520417992841)) (node (lf 11437512784544503578662) (lf 7527136373262611120182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 581655) (lf 936853181466918924) (lf 581655) (lf 581655)) (node (lf 1684411689229664310) (lf 1062963868517138492) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 120957017735316) (lf 927853686511222860) (lf 120957017735316) (lf 120957017735316)) (node (lf 1564831) (lf 950352989795991572) (lf 1564831) (lf 1564831)) (node (lf 123709622460577) (lf 1062930883168141332) (lf 123709622460577) (lf 123709622460577)) (lf 3244301)) (node (node (lf 26940786663433) (lf 1080973871396290632) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754491495030974873608) (lf 6272559592575707807752) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1071984270166769830) (lf 1044925280483246116) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 102265521307706) (lf 92918464454791) (lf 92918464454791)) (node (lf 62126769446953) (lf 7600923341861002149928) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716465226540220488) (lf 738668406630367244) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129722499121) (lf 1153035865627951152) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3422724115) (lf 131952938975299) (lf 3422724115) (lf 3422724115)) (node (lf 1515703) (lf 7527136375461634375738) (lf 1515703) (lf 1515703)) (node (lf 729161) (lf 7674512145478718750734) (lf 729161) (lf 729161)) (node (lf 1007675) (lf 8781695118660283990078) (lf 1007675) (lf 1007675))) (node (node (lf 12953329823) (lf 864777999537930270) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933327044768) (lf 1044951123436044330) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 106994141370981130044981282) (lf 936845490254381104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 97318121808009) (lf 7822176178857304195102) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 7674584199774221926408) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241449) (lf 7674638259462424887334) (lf 15638241449) (lf 15638241449)) (lf 3391829)))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 10994736881380117200906) (lf 7527109338470707314718) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162573) (lf 7231916385199915925512) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742797) (lf 882798990016872490) (lf 7315742797) (lf 7315742797))) (node (node (lf 909820593553129611) (lf 878294296917508126) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11289920813158002606098) (lf 900825490133680192) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8265082710607389065360) (lf 1062939679260966924) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419347121) (lf 130854232637500) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671546503) (lf 918836583665786938) (lf 10671546503) (lf 10671546503)) (node (lf 855786745484361882) (lf 7822338327135587500096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728667) (lf 9002803819577788989454) (lf 1728667) (lf 1728667)) (node (lf 16779165886) (lf 8781713156148537688168) (lf 16779165886) (lf 16779165886))) (node (node (lf 10773348921001831055364) (lf 112161729937484) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125907840311429) (lf 17180647484) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258181) (lf 936856485370658884) (lf 7047258181) (lf 7047258181)) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 129753983303844) (lf 7822338308443889827870) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062963875027697860) (lf 855758700152324104) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 7231925414389403238448) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 1080971123556745246) (lf 9731956871) (lf 9731956871)) (node (lf 16443187365) (lf 1008919577772163150) (lf 16443187365) (lf 16443187365)) (node (lf 102762089264516544363790356) (lf 104465953177612) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1126034063570387122) (lf 140753327554668) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1269907) (lf 918839888039215168) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 950352988990685192) (lf 12953575607) (lf 12953575607)) (node (lf 1810645) (lf 1153049057485979662) (lf 1810645) (lf 1810645)) (lf 3285391)) (node (node (lf 12282306727) (lf 1008908580776837178) (lf 12282306727) (lf 12282306727)) (node (lf 8486430125394151096454) (lf 1098953083653816328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 828759099465662500) (lf 16443547813) (lf 16443547813)) (lf 3178813))) (node (node (node (lf 11208351879) (lf 107214866432035) (lf 11208351879) (lf 11208351879)) (node (lf 16040583339) (lf 1080958479844114472) (lf 16040583339) (lf 16040583339)) (node (lf 1071970524325265550) (lf 1153029265873731592) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1958119) (lf 7231979457584931782704) (lf 1958119) (lf 1958119))) (node (node (lf 114909770817679) (lf 105564659515427) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015777091751) (lf 8855301946572114755638) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 140750642249740) (lf 1777863) (lf 1777863)) (node (lf 16443580601) (lf 1071984262045827132) (lf 16443580601) (lf 16443580601))) (node (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 116012436684880) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1013430876934635680) (lf 8781695095570539806740) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211535)) (node (node (lf 57727649128485) (lf 954876380364570702) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 7231790284410349322248) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129454227497) (lf 8560145024297365651492) (lf 62129454227497) (lf 62129454227497)) (lf 3408201))) (node (node (node (lf 110512261177481) (lf 105562780491840) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686313) (lf 8855337967672552390696) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 936826793187459084) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510795824) (lf 1153049059767681072) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581241) (lf 8855301948771138011194) (lf 1581241) (lf 1581241)) (node (lf 15101272265) (lf 1071944681774759950) (lf 15101272265) (lf 15101272265)) (node (lf 16846315707) (lf 8707800059272789360708) (lf 16846315707) (lf 16846315707))) (node (node (lf 12953329809) (lf 954849992085504030) (lf 12953329809) (lf 12953329809)) (node (lf 614467) (lf 140751649718314) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 107764488863812) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 128104447385737) (lf 837764099294576670) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 6494001586253917896712) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 882806693175001126) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p28164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f40148bf7030e16ac01c81a30f06211c3ab870318d2318c34f86330c6a10541188bb91eda304a032c19500522fdc5a28c21062e073c0e881df180a318416e85d1039a019403186e709d13e9e1bd84bb07213e8e3cd8f59908e1e0c0d14317862e3d64610831705ba06545a2825b04ae31946288c431f4619bc6308c6903e23ec27accc1318863d643bf884d0f2e3e9c04b8bcf04ce098c6328c511e5b181c7964fa39eb20d6c3c08fa304f53e9e0148bf7030e086c7e28607060e3e9c6324317862e21343bf8f5980522fdc7ac82b718cd3efe0148bf7006a2ee27acc1870b56067218bcc05032a00a45fb81870f160ad415b8be11886319c18b8f5918263f241838c5118d21c4c7b4cc650b96181c7df4f5998863da40148bf7030e3084621803903361e0c42387570f02213c3d28bb91f962f3c04c822d1eb209041308c5118ca0d6c2e5827b037219bc0038c610b5e3f027acc02917ee00e47ac8fcb811e028218bc02917ee061c6108be10072066c3c188470f8230141818fc9062e304a7e4c7970f16086410b856d000e06e218bc303062e31441ad832c9f8f1c0c6214fc5830e085a7e0c02917ee00e412e8c511772310c1ad80a904f610547c4c6650c653d9e36f8c3690db1a142ff4825830e16840d1473780ca07320dbc7a7029b211c4124029805206dc0f38c36829705340a58026836f30dc15981b68e67062c183835b1f1106de6178c050052073c4368c1303163d9c61b81fd18c217247e087990e6e1e340db82d118a23d5c5e787970e661e8c610826918ca19bc13e4fc1980a00a461b81fd18c217244368c13039e3f047e1c30b18853f060c58219042e15cc003800903723df41504fbf83161e2c3cb81b9000e086a7dec84f0ea93eee3cd873b1ead3ee63038c649f6b1cc4005486d90da30da7d0c14b064521b615f8c4318ce21b47b4c6111ed121b66218fa1056630bc1828c51057a2f8407b8029034a0c0c0fe8c6103ce30142e48189039e3d9c0c7822d1ee20974046878d179e03bc5dc873700a621b401987358e6a002a7d0cfa11f693ede2dd86349f433e8401481e7180a062415f82bd18ce2f8435d80f705413e8601481cf03ce30140fe8c610b921ebc39b878d1ee306240db81b905a2014c6288f5984ba2f3a3d6c37b0b5212ec1c94439887210c429340299f42319c61b8fb71ee201145f08fa118ce012462c84bb188600a40078c37035a0acc617818d01ee041c3b387330f5a0a841858f5918251dce09887478e8e1dca7dbc6bb1f6b0acc6174f719ee23ed27c9c52108813dc67b88be1186e310c7d08c67031e16ec0d982330566304c617818b06161aec07b82a11f261ec4423879a9f6b310c7d08f6918cd3ece01980a09f6317440e6806300ca1b842744faf8f2e1ccc7ae43a987020ea27d6c06509d13eae37c86be9f5317342ff47d98fb2211641c88449f4f09946284fa58eaa3e8e42787a49eb32ee462c8f671842063c1818305045a3144308825d18c610fc7ac4fa1857e30da7aec753014120c67ae821a8e8b1d144184f9f909a1e2a7acc4231eb13e760dc8053179d1e3e20a80a88e771cec3c748218aee1d144104f9b8c0a08627ccc6330c1a183c2934f978f1621343d14f958f4609f27c9cbb91f23024c10b4f8f8f1a3e3642787988e7f1cfc3d94f8b82860c8a7c4c093065a085c7b787be9f0f1a7c6344f859ede1d4a7c1c381009217041d24f8184a22f3a7bfc381009217041d34f6f909a1e5a7b3cf6f1ece30da7bec78d109e1eba222c4e105dd10fe2228515087d3dce7a5815a9edf3dbc62c85c1046a318c6218bb9045e304c0d686051ee22f847b98c2f05761c0c6334f7b81523de6417875990161d627bbc4fb1eeb14fc2644f7380660e04049818b061603dc10e87970e661d4c3b380a9020e105425c83a89ee30af461b4f6f977208bc6098093046a318c302818b1886169421180371ede30bc185821d1ebb1e5c3998f5c9edf00dc1bd82b905762f8463384bb01520e4c7b5c7570faf211c3eb4f6783ea3d9462c8f6b005201145f082b3057e30bc6338c43031a03dc35d84bb020e3d9c3b34f6d812602a27b5c1f5031e06cc15f85bb18ce310c7b4c70318c53d9e39987ad05420c2c1828c13048a31427b2c18f009217040d94f63905a3d8642387829ebf186404e822c9ebb1d4c054481d8e7620742bb4f5b8c4a1e5c426882a9eb309d4077899e8c7b14dc27c855e8c7318e42bd863c9eaf062c02981b89eab216c3ba4f5380a217240dc4f51835a043416645598282027429345578ab2155c38b852108ad04be26b812e8fc721043f14f4f89fe125c2af4f4d817a0f9a5fcc1d903a22fe230ac47b081211621f3c13d02d50f761f383dd09d105160a2817307fb051c01343f787fa137c1fb44c38702130c2de83a88c27185430985269e9704fc0a080269e93203c2f5c8550fed17a62f585670bd13d1e42a880e9e8b063c0c8820e9e870ecc204847908b13d0611083249e7f0ecc22e471b8dfa1c6a79ec4890a72157279dc6fd0e3e1fce13083248fab1dd442d876a86431f5442787f2863f0c84292831e828b046c0a281729e730cd47984f378cda19a476e4f358a8613b4295854e9e6704f40b64f3182320592797c4f50a953cb60c5830704313cae0c3819e9e533ca401a802f176d3ca664c802b17e9) (ReplayFast.packedGroup 6 0xc7a7dfc7091b161c342858623089a295c4c283ad091a29527becd9d13d6055c197872506760dcc52882f9066e293a6cec157065e367452987250e321c741ba852504aa05ba6cecd9d1b261b746bd4d9d82ae0cbc1ad832b14a21bf40a48719064a05bc36e82471ae1055e0ab89eb1efa294c36086d114b614bc79a880f10aa214c6ce834f14a23ee637b832b0e1136766ce86dd1af93df63928345185f0bfc1b9415782ae1bcc28785430dee29440a186d114b63cd4406885b0eea3cc4527834905460c8a0abcc2f0d82230446184a90a6613b47be81350276294437e8f35101e1b2c36788550fee214c26087050202055c2a08a570c46297c39087171f0f193c32885969efb150c79a8f71901a216c3ba8f69822a05927a6c85b101905ae08f8f4c828f051c05b816a8f3313c425487989ecf06044c24f479e6a319e1ae8c61902a316640b87cc986f140c2fc86f08e5f14040c1872e985f1b4452d4c0589ea153a5fbc85b0f8e0d725f0c53b0ac12f3e42a88529063151c199813b02c91cbe29d872f0ac11fe61ed87f70fbf21543ef47b390961fe23d8c4a909da13043d7cf491e691e66260812d0f2f1fdc42a876c8f170d3438c433b8dfa1c9419d87188f07173438b477d9e8e214a3b8c5ed0b2e1bec32787168eab205c3be473786ba17563ba885b0f8d15ce19a8d7c833f00f40cf456f89f614fc263456b8a7a0e5426344c380ea1e2c4268748856f175427442638dfa1c6210ec1910baa1cda0ccc2250b2d00a640b8770800b00a40cc8c51000a30841ad8c42805330dc6348029108e098a014cc3718d20014610802917ee1e9c10e827884c70014610802917ee1e0c7ac821d83be1b8c6304065909e1d547e54005833231440328c2f09860194617821d18ce1aec0148bf70b56061c2b78c1304c63014126856b179e025c10f879b108e1e0c3d880050541098e2b78c1300ca30bc10e8c670d7600a45fb819918a2061c168829d0f6620e43c8879d056e2f3c12a8c650c0e172c13142b7812e014c15b821e8adf0194617821d18ce1aec0148bf7033231440c38247048609245e78c0518ca0b4402985cb053a3df40de421d80522fdc2b9821d0b4215ba2b9c19918a20194617802917ee061c2b6856b180a0b442b98c65049209546098bcf0622014c04b81bd0f1a213c3cc82168ae70194617819918a2130c0148bf7030e15ac602856d00ca30bc0cc8c5105a2181c6098247179e014c0de878d109e1ebc2b9829c8ad7090c1278fb9182508760cc8c5100ca30bc10e856b05a2301461b824f18ca171436f8c608ad715ac632824f180a17242b7cf6718c115ae2b7819918a20194617802917ee061c2e58c05048609346098bcf0622025c10f879b108e1ec414e44c3860a310a002c00503450c5e0c383111f3508767df8c4300ca30bc0148bf703323144182818703461dfc426878b0f2e086410e8c13180a091c1688317179d098e0de8007043d066613181991825098e7b4802917ee091412b8c2103a230120cccf6900522fdc0c38199108e1e6c7e38c2103a2301413282631f8906660cc878300522fdc0c38fbf034506663d88065185e00a45fb81870ad606645f080f71f860a820ccc02917ee16ac63385ad18b23da40cc8569030e011c26184151772024c4184f6980522fdc0c38f69180a095c1328263182631945e78f9d0f36211c3c18f589ed33dc4609802917ee3d647c3877f179e21341348f689ee30194617825f18ca172c7b88fc90f1501960328c368137026c2934fc784a63ee40148bf7030e09447e3421d848608746094fc9909a1dfc7ac4fc79e5a2f3a7e2cc65179e3e763038f2c9eb300a45fb81871eb13e1e02981871f0e06e42b3856d033a03f47964f87830e1e2c3c6884d109e1dfc3cc819d0ad23cb27accfbf0335017602e84e88aaf137c2ab4f2d812e086a5a2c5030bfa1bba10ec02917ee061c10e42b78ada06f20d0c37b08460e4a032c06518c60adc7e38c6681fb3dbc3bf406581fa01940a181a0843b3cb47ce821680cb03f4181806500522fdc0c3831d18260ad415b8be118ce00e42d581a30efe21343cb8bb9043a085a0d0c06500522fdc5a281a1082a10e462c8bb90b5a00f410e8f588fb7202c3ed4f5980522fdc0c380a91eb21d5a10ec093011e304c1238bce834303f41818065034208c41928c1317723f240148bf7006a061c3cd88470f060adc7e241a1843a1844032802917ee061c1218249048e30146328bcf0b96014c7c386370b3216e42d78c5918c200f40ea81a103723f367cf877e9f9300a45fb818704a63ee410c4fc598ce16ac0d14fa3830e068a10ecc13177200a45fb80fd060601940c38035012618e434d868918c231942d086071f4608727cec09718ca09545e74f818b92179a18bc053037903f618b802917ee061c15b8c670b560ad45f0803903461e1441c87690efe21343cb8c43032a2d147ce8c051f02075463082f70562004401280f501fa041c25c84bb18b216cc1ee83a69f3b0194127824b048631946288f2d18253e0615a8be100522fdc0c382b718ce16ac01c81a30efe21343c580651f023e742e5824918c93e760148bf7030e091c7ce4f8197721e5c3c58c4300522fdc0c38c130126086c7e4856d060e3d5c7c08c50862f019415a8be118860adc18b8c669f830edc01343178b16)) (q (ReplayFast.packedGroup 6 0x45c797c4f50a8604c45288f2ea05b140c54f84fd154a0bdc0ab80731516045c815c4f51e6a40a63b98818a04f17e43745025818205241a5817502dd408e1aa8fd0a0430394044501f8a7e056280ec3b309d1406e36086ee8f771eec3bb501987c213a2798c5471e620cbc38c44898a7212242af47fd8ffa215a3efc7df0fd1405e2da85fea02b1c8405e478b8dda1bc43658770817b1bf43c540b7816e02f401350138a86153a7b4c5471ed140462348ffaa01f212c3f0500d94a204a2805c4f7026140263b7884b0f960d72803c073133940162318ab8a0070d4c38f4feb8cf6113430e8fea8187030c551500186aa1c627ffc35702d912fe25484be9ffb10042144f758a8e3dd27fdc3ad07b13fe613b83609fef0e241e94ff588e611d42368aa1153e3d0c55147418016202c3a04a578a8e295a7f9c5af0b2d3fc608a812c902f12a408084c08ffb205c3fe4fef90b61fba099c277134d04a609984d1025115ae258856a907f210441f4fed89c21bb239bc5470e6d1756199811506ba17544184fe9979e1f227f2c4090a4d3f8616682dd05953f7e0a182a31fb71bf41914fbf86560d727bec34904c53dde0a181589eeb05942ea83609ee312c47bb47bb90aa1eea7a6c4a9071212f23dbc85b0f6d36661d6880190b6200426d47d1866a1f446cc4bf79eca0b3240ac4b11ee9125624a84ff0ab91f463ba832b17ed1f3e3e887ce8aa3205419585508fe321043f84c59815a0d5c0b74c058926110252fc49b0ac5152e27984750a9529762e885fe94b704841a88f3294b314e4247855c94af3dc46024a558a7212442af4a53825a294640889eb90961dba429c10b004d1cde39b81648aa331641ae44c590aa214c38543778f8e1f3442d88170eea20540b285090a9d055e0ab855114a61c9419d8a51098a295c7a686ed09be138427e85010a06296c52e8a550a5629647be85431fb60ddc4f5813b022a05944608f2e94b3118423a846914be29642048a4f8ca6115a1bbcfdb13d60cbc19b871d06ee3efc5274fdb868a05b429287189e9b154417f8a5291870d1479948c19e9a1dd2262c55114a61cbc52e852d0e4a055c46088c30686131438c871d14aa197c2818fab0bea1ba27d5c6fb0df2165a6cec4b51f5513162a88a530e4a055c1a187190e3a145c28e863f0caa198c52f8a590c4611c42a28401075a11343f7885b0fce10941c3838914b613f42624c618dfa0d3c38f4985896214f426445518aa231843918a5d0a5e1c8452f89851f9e05d4406881113d6216c42584f5022a1dd43b7883114a23f7c6ce84731fae295a6cec551130a31843918a5d09ea05d44f581150a5e3f3c408884b0ede203442d87751062294437e872114be205440b834d0e3e3f7c0a18843101e21543f487ef0a8636746cb8a569b3b18fc6ce862308021094214867b08a211342cf80371f960ec41d68757029a179a7ebc1431b2f15040ad4573896213222a8cc610e46297439089850ae615446cb4fcf8a8630122a8c55106563f5a6cdc54108fe102421e45519fae0cbc52f86f706a6293c2a8885b0eea3f6c6ccc1191061154629785430f8e2034428835f0aa219dc3854d9794be1c7c37986fd0df629441958fe10a5e150c6cd8d9706be1f243e68855102e214c40a870b0cd215426cbc66b0cde36646cb85af0c6915ce630870f0e263f3c7f2832b14a2050c192832304c20a8c0b78a4f0ae627aa7f2cc610e4629742a1852f0e42297c4c2866314b211b42a88815102e210c407885510a6203442d87ef0cbe196c7e7863f1fd2297c7f28d810c3a188c33a8a571b0615042468a550bfe0eb42d9844d1fd70ffc2214fe998c21c8c52e85430a5e15447f3c815102e1f341b14fe59b02297c6c2870b0cf618e431a85b90a1612346bf844d078629527f1c06902613f3e630872314ba150c297871309ea153c40a88170f9a26147e78a5106560d747f0c333066227ac5278fd182423f427e7cc610e4629742a1852f09ea153c408884b0ede0bdc7e74fdf820204b27ecc4b109893f3e0a18a4f022e04b4080815298c33f6438c87171fbe3f3c52e8a5f0a5e150c197834d0cc6294452c832b08da0d7463085509fab205c40a4fcf9faa26140c08fce9fbf3f1c7ecc9851faa145c7ee8a5d0a5e150c37e8a5106563f64527833106ba1f3440b881518093f760c085609fb3055c17b86ec8fab1f540964fd5930a138427e8a5b0a02297479a880d10b61dd47ea8fd91fb70d5c4f54fd9822a20c47ebc34d14a13f5638c86fd14a23f444f58fd3822a20c27e8c1751e653f3e0ab86e9130a15842b284970922145c29b849b14aa295c31c871714b6297c31183890b9a17fc2d98f069f8b0d5c045c6550e390226044800d01151dc62f9877090db17342d7886c9f7f093c17746cd8d921b347b3c65b0cbe165a0abcfbf14ba3d9c0ab4fbf8a5e13d42a1854f101e21544298fbf14a61b047e28fb914a20d3438f86c11f7e294c7e28fb914a20d3446088c302860c9430b865f1f931b2c36785969f8f195438b4fc58de61bf4384832b14a13efe0ab8f7d82fe26126cec66314b1055e0ab8a5d17c314043918be082af1b042a18157065e36744f58f7d14a60ccc19a8a51149e1bf4131871f0dba1c8431f866314be2964297846d0aa22034407885b10aa1fbc4298fbf06b635c41248fc38546) (ReplayFast.packedGroup 6 0x1d9a3d5c8210f553ed67aa880d0aa53ec6200844c9f370a8c1744f91808e0e927accf530149336e1ca88de995f06fc17448e3885e149a46fc5fd07ed00160ba818114022a9c08a800501be039407481a3154a237c2958f2e91bf13d406188e311be2a942958f9d101a203c40885eb13d62ee455081a9195e2a7c0368071071212fc08183011a4a3d646604caf9fde3d5408a80c3039e238c46f83c10902140c2fe83f915460eac423804f015e216c09641a981860c040d482130bfa2fe62d983a0835306ac0d483a8977314ac7ce881113d620347f78f5509ea045420a848d08fe2a7c551806d00e20eb442380af025a030c0e788e311be040c40483010ea61e8c0518279195d00165fc81a303022a9c27a81751402045406188e311be2a942958f9d1022403c4f5812b0202040c0828bb91542001406b807b00fe0e8c54f838907aa336c69883af1eb33f2c0478f538e721d5a5dcc1cf11c2239420a8541177201dc03d8f7297733d645dc8f3b8f0e3cb63ac80aa97f3060455381751402068c27a80c3154a14ac7ce880d101e3d547f785eb17f22a7c7968aa1071212fc25e81010d820c047548f8305993cb65fc8a9f00e201b403481150186105479684bf070e0f146cd8aa3108e02b414480ee9e5b045406188e311be040c1808cc301561d5c39c8139011e058a5fcc069022a030c0e788e311be0f0428185fd20760fec1fb8aa307560e1c42384bf015e02c442dc02d020601d439a874a90ab016c274484f851e1aba426c11d004d212e2338623084a11347f787e6909315147f5478b8e421e2a423c545207921060c88fb086ef150c1bb47718e421dc23d8c52b0f6120ee1a38f3a833f16b40cf483983123cb20d0c5a5034120ce0eb8bf89053076c7a9481f83163e4240dc18b1f3506d60c481b48aa7150c2a9429f831a0a7a14ec18d05390a860c682a0837306240dc41bd831206f210dc18b0435085e0c582168433062c10c421f8316087a1c7c37b071d0e461bd8390871b0dec1c6439386f60e4a0cec1870339113e2a2844e898312a426044bd895212f20b1c54702c5059e2a3816688a71514229444d8a8a1132228c54508a1066e0c3819a8e73211c39c474d908e1d3239ac84f0e691e0642787808fdb21043f644db9096136a3a1c8550e851fa642a87e89007216c40147c58f8a20ea405c7c510511f763e287dc8ec7202c3b1474f90161d3a36bc8390dad1f0e41c87c28ed320e43b44577909a15da404c84d1f69201e42688328ebb21343ae46d790921b5a2bbc81b0aed201640f85768a2320242884803900a14423a1c8070a21136e40184da80171d0c005473d8e7a002a39cc739001506ee2e481890375152e2a1854a82cb04642a381649f3b13d42a6c5430a993ce62a38f38918705dc461456f896215ba3d6c03b0f593d7e0c58f9c87430e041d043a787020e9a35fc4b50d7d03fe25b80fe8367063c0d941cd83220732266c4b10999131e25884c6899712c42654413870a104a1d1c38107450e961c083a4877f0e0c1df422d832608b2158c1950561122627f84889e7b064c7af4ebd89fe3cf2061cebd0185297e29d818114bd3cc629d818109361c9c2b14615818a185275ec54f13353ace021843c8a9f140429d87231fb9030e2a780c313351f8637d86f90ca21dc47e486ea8edf04841a8817281872a9c0618a9f1b0a055c03984f51e6a2044425876f0fc2361c0988175022a28023f0c1570fc21c8455447e180e613d42a184750bc2154c408884b0fc20f641ed83ad070e2a8c6cd8aa10712361655281a389fa068a061c503018617e4264c7210de1030e06184c88fdf18e43118ebe8993140c47088e50dda1bc42d885ef1f923eac32d87168187140c0618aa5034714fc25881110991030e0d18a01154e2aa406181751b02123455087758c72188c6c241a395522a9c0d1846108da11cc5518aa1076610242a0844108ae10f42dc86590c69068e08a902b15523acc0ab806b00de01a479a880f10aa1fa42958aa9091a120455086391546188c2008425022a3cd4408884b0ede203442d87ef0eea203c42a852b0a0613d42a1812d020612ec0d186d91d793ace0ab806b00de01a408a8f351022212c3b7880d10b61fbc3ba880f10aa14ac28184f50a8604b4080810303461b6475984bb17ee3aa2545c115022e28048118a8a952b0e241ea47f782360f9a398c54102a9153e553902d09ea14bc2a1854f1022212c3b782f71516045c09681010e622a9425890328e63150c27a852f0a9e0bdc54581171022212c3b7812d020204c40348157133601cc54f9031155201ac037880f10aa1fa4406885b0fde1dd447088e502063ffc5009039034617bc2fa86e31f561c64798813b069a2a520d1c99b0fd2237c471903b154640dc1d5903d015e002c398884d0efe1d4c05081a3091a2a843118ffc834712a43fb88df07ee0e1c7b284bd0d8a068c64d503d82c614342275037a0762a8c1fd83f9091a0e1c81b8aa0a0770ecc24083faa07311b47fa80c515453ffe554852f027a05d47ff80c31b56123455086391b5b188c6d640c388da030c7fa4fff95521b8c7ff84e707f60fe4230848d09020e1c5508aa3206f188c81ac401084940c62fc849907f60fdc271838720622a94819c53f09931b442645031901e21543fb84a9097a1b0439086e8a05f))) (q (q (ReplayFast.packedGroup 6 0x177e1c3843c82f700140bd85df067e1c9438e817f0caa269a2efc00520ee05ec70d8841000a41c4002817f0bbd21ae295854c8bbf12a42a3833b20ea21ac43785df133a269c4cc852b0dee04ec7fa87771eaa1d0c40683ff0a9a118423482ff13421e2c32984df08ad386e0bf8e1a9183230479a4e1b8e4a269c17f8c3682f700140c1817a8ff717dc375417b82f641d4002417b800a05ec3fd84e105f21c9419f871d05de093c1b84dff8de21c6438e86cf050f17347d5417b82f60a1a2d8c1c7004d0a1e00287fb067e199439282f90de21bb438e85cd0b620a1c2ff47fb800a05fc19d87fa97ef3eac38b47fba0e221042ef89991e6a0cdc09d880d1eaa05920bdc50302f51fbe0df820a8f7f06ac105473383820822340c60b0b2d05ee002817b20e119f600787fa8c433dac1c7436d826a056a114c22906490da62a0852682f7001483b82ff02f50a1e143837086cf1504221417b800a41d479a881113d60014420811502f60d9c2fe87250de10d9e2998f35101e17ac25e8387000a204c41f866506d21c9476086f10d961b3c2ec85ef06da0d9c31c8ebf0c4605fc4cf436786ce09d40bf886b10de165c31084610d0218fc38e46218816150421e436d867a0dc21b4c1570a663cd440785eb097a20444f5800510820454096810502620f0433287251d821b3c1b48e5106ce3a9c75085df06da10543f745df82fe265a1b6cf35102620fc19b832d0f821efc3eb8807071e159c2b486210bbe19f4341846d0c990da60ee81d703c637547018ebb0366174400681cc82f704b43608b450d8205ec37686ef06da0da42f785f50e6521060bf817712e11cce360810109760b241668195054e3d940d98e451d463a5c00a87030b2e330475686110e66386a0bdc1570d8205ec0968101097621045fb8eae90830db4420417b822e04544cb817b13f92106360812d0262040425d82cd1eca39145c681d703c637fc4208eaaa0ef13c427a8ac0a0eb05fc4d250738fba1e22838c17f134519762fd86ea8cb3197432c8596a0df16e41d2506d877e13a2835c6f7100540c68188162a0d316f41d050678e461bb2832c40d0885418e7ea9012a0c31bf438f505f8766115a82ec8571faa3e7282dc401100541662918440a0af16f41d35055875a3ec2829c52b09da11bc1c487dea0a315046cd8409209f0e9c2dc8440a09b05cc825c0c7019a009a202c405080640b2157c2af0d7d41262fb8596a08f198c22f50418b820ea281dcda51ada07546b350338fe2204a818c4d7089d3ff62328fb09feb0cdc09d81649e930cbc797c63f0e3d36b630586369b0b201c3224d838cbe175a3f1c7e30ef51fe61c485310ff212fa3fec7fd0e0935fe29d81589a8b1e5c260412f87b60f6425d812e91cb23941ea4cdb8a42110a5eac3550e3d2aa602a808284c70d5c1314aa789720e2405d8f06902f1b0440b4aa585ea3ff2551c40b0b2d2a861a88ffc953f0a9c35f4a8b8cc6116a07fc11d01fd266e3108704800b00144cd48e589ae04c2470c3b308b12136206843c8acb0eb422740bb80860e8a002c0051e6202ea244c5010e5a1592002c0bb000a23842448aa1155211c454f853b1e9d1856091884c891302ec00284610a7223842b1872714aa137c2448a9f155211ac30a8aa291c3060405d48df8a021cb42ae4853826a18ae080815a82ab3d54406901281873d2425e40bb818600145538a8b15520a5c23088e111ca237c552807700f601fc54f846908de2a8c55084090a82366c7a5844101e2055431580bb10a60e9a552c0c3000a2a2c554829708c203ca545c47508da2a7c551807f1549237e553852f000a118406188df15462f5455485fb15162a7c2378aa10812336c06b865308b5336e553852f11be2a8c00280c317aa2aa40618297000a118406280ee97ab3fd423a80d7153e2a9628185fd20752a2e03f85032075237e27a800508c2030c2348465153e2a8403f88df19b60e1c5528a8b177312fc2f5880f20252a2e061807f000a11842fe850307f60edc46f839911c2239408087fb8a823dca3d5c7ab04f11fb61c484bf084a1fb43fd47df897e17ac407854c824f0f4c3ef8424800b40c4093849b09222a8400286390e4636b45544775827a0562398c13d02a906a608d8026824f2a9c0939031140220444f584f5000a1cc403480db035204aa398c7310eea4102500c4f50aa51dd627a80c30a5640cc2a6880f102217ac4f584c1097e1b045a28a9f07122a84545812b206200140618289177203ac0608a008e63001406188e111ca1dd403b807b00fe3d2c54f81550e6214fc5508aa507460e246a247759b0a40cc0028bd509ea40c4061852b0a9a203c2f584c1097e1b045a28a9f07122a84398813d14020a245dc4127954e361481880050a5640cc0938be71e5e036c0d4c113022a0f9c500412789ea14ac2a6880d1eaa40cc25c8101000a030c0348127035204d409e8a0102c602b414480ea835301a4818800501861cc43ba85fb09320a5c6c18a9f03520f3c6bf477595421dd455450458bb21bba07fc2a501fd114e05683ad08a5410e280853b0abd41060888aa4a07f1004227503d815a058a81cc5a11e5540de2a68f49098140ce18080c2a063030c00283011b010c3e1878802a05b1d0440247978f2e04aa7ffc1bf04e53ff60df82ee9fd7188c33d47679012) (ReplayFast.packedGroup 6 0xbd40d282089c2f385c7158e8f06163b1a70bcebf1c4a0c1470b4ebf86220c1c7454e4d870612cc2744e47849e092c38f4cc99d5e3afc2118cc89a2f391c68b844b1c9910460a08411013d460e0ca819105d93b0629281589aa73b046a984bb1d5d46062d983a89d2738dc749830b1db52d465a884e893c311cc23389e0a2ff12a42988742a0d704ec835517d834a45ee16682c50d7a0ac2453c27702ad229645288a7004d45e6080815291c3120447045738a7615ca8bbc48521ea137c2af50f5818a4226331845c8ae713e40888572823f14c484440f9823e03e4013509d83b243d284cc53521392cde04c90988ff313bc3fc46378c2218da2c3c1910b0d2cbe5978b36a2eb00fc04050378a5640da868c5a121a130162a08c0488f714e423d506780ae424a426c54110993f7e1a48fde833f14048334187830e067a0d0c03703411f7e276852b0fbd3d3e29d8f4e82d705d40b542ab855636721fec45d08b60eec1fe51738a9611d4409883f0d0545c623483ad08993d3e0c08f4e9097100429a884aa2df0e0429f84c78222131a8b6c32b213935c66be835b1ae1428e0ba813d214545ae22f849c86df0a341b7516989ea13c44b350c18a82056231ac58d0afe3c3431a8fd987020e142a0849308793c3e27e90c09e1b1504786453789f214dc7ec4f0d87020e142214dc99e1a39bc3358f0e9b73123421e4c0783ee06ca419cbff1b9220cc6dc81dd180d0c6618c8526929f253c232846f12a1253e4ab8469129d293e24383850706293a6fcc499010137265ff8c231b92074c6fc507d87020e0c83e516789fa14fc263516589fa131a31bc2310c6d412639087169bff43b4319860d0e2d1ff629987fd09811c362f890488e0f14043918dff20cd141e38385070e19458e283850f14ad45860ca8193064d186e30d859690530624414515f80b202028aec37706c13f9e7f38f34a2b71aec1505145806a45128acc13b1ed1454e2da9152a2af1e348aacfbd0149454e0ff8041036544f60f9913ca2a301d48a7c74f0f0d45362e981cca29742547e55149805602828a3c035011e45168978fa2a28700dc7e545878b0e072c01351418ba2073289fc05900aa09ba2d8c2230b6103f67af80fd1f4544f62e8913b80b2073289cc605043544de3018624a26b00fc04251339ec21362869c3c109390c3e7e69116838306540df81c121a61644013430d861a0c3a898c4f3163144be84a80a0a25b1d647e5512b8eb20282894c0512225449e3c087a504f9449604b821aa2470f442f2512186b609e288fc6070435447633785c50bc9446e338827ca233001c03a511780a6444a88ac05303713e5e0038f96a227172c0dc51118cca43b2887c6290b2d1fbe17a87eea21b014c2e481b8a1e7014c879510b9f3a154c28284cf089d21ae276886aa213202c3ca5083812e420c13c44d9806a066a16bc0fd04350b5616b84d905a9441e0ef81e1183144162818086a20700dc880c38f1ed6028a87fc02f1e553d8e2d390fd1ec61892858c5c5216143e604990f8a163168485890fd806a3caa87dc3e51f0543e6303827d2107420c10d50f580a643d287bc27d1f4a029287ac5c921e709f47cbcf97037143c62b3856d0c4943be049821a96730eb4234844e966f2cdc598846916712cbe239846d08ea2cba59bc46508de2cda876c60b0c6543ae06d84a6a1d3015c86b50e787d616cc02183a6a1cb140c37750e38b5e16dc37450e189e6154a86fc5f70ddd437602185b307d60e9286dc6110b7608cc31b50d981ca10f26d7c83f10252ffe5ff81df03b2078c5f64bff9b5e07840ea8bfe9b5f36bc5f750d7807e021a86ac2cd21a703ec15850d183aa0672867c14f0a4d43360ea81d91b85321601c803d006a3212716c30b1c5940de27690369c5338a418883051c4538a6762830b1c5111ee23d855c9b5f076c6d750cba12a3caa864c1770ee9431e282854ca18b14b42a640cf8a5a11cc2a640c9819e032401350c38d6a115435650c18a7e3f6285fc14302b5423e847880ea17b1da4083460f8a2e1464192456b876611541fd43fd8822009a0b8c4fb0ad505763078412821f14fc087815c823702fc07540b7823602dc08d817102de047c1fe50bb817202fc01350b9828204fc85bc07b00ee009a0a9c1530a320572384c6f70e1142d609e8152a1673eac38c50b18bca42be4058788918323040b250ad8b423cac839cfcd03713cce839838e8237046c79950ab8bca01d4854c74f104d429e22a84a2a14b1194228c40108a106a608f81a8a14703040b750a18a2e0d1438c4d998a8a366284fc6550d59427631186f70e15426e03483f495db0d0c38e4aeb95d610045765099845a098484bc6fb0e3d42567b08756a12703e409247d5822a1f547b443ed87da0f7c27450918b9e13a2847c7e90851423623c843ca117045c0965089871212fa843c097042d158e24185629fbb14ec7ee5085844208da841cf8d0f49420619a811906ee0d727edc48d01dd15be0a18fda87370e6c087856ea0ff1d143125007a00e055a83ec5030bf20fca3f0c7190fc21c7283dc49301dd41e65e787768fdb13bc3f65077979e1c2283ac099004d41c62d4902c9d57176413a86828aef15dc3e943c5878a2002753c6111f6d3a8e039815682f700140c1817a9d2f1a842ae4e1b870a149a38dc6550e35)) (q (ReplayFast.packedGroup 6 0xf3c769529f8a061404253440f881e117a94ec62313e9453e8a78186a53714d4847c40108ca188c8478f9ca3f347e473f866d1ced47e6338866f1e2511f62a0840908fa47e294cc04f252f00ac03a44d1840202021ecc4d109ae0f623f9c1490dfa1fcc63052958a0214ec2ae4f2d8c4a3cb4417529383be43f26a5c08f0149321602c81e9010d320e6428d4b190600ec64c4d4b806600dc6a552919b7e374c0ec8db0a51f04f40b7506d856e41b2421c2851f0e1ab241ec83d10863fbc7ea8f9d0aa61414267844ca51b1514296905aa5171bf438b52898056166c2118fbf879e0e3a24dc3311f7d122624d8488a50f14043918560a347044c27391a2a49f3eac903516d8bea17bc7d54fb59f6a456285ac4ed249d047e277811e825f13dc0974aa787822a9a0e0c0fb0381426e0ba90b48fc31c843f04fc18a6a45b227dc6b3086a1ab21cac395073605c427d884d0202042c7e0909b0255277e7ce8f3513bd2cce3319282891718bc2458440908f13cc2768b328cc3198422f477b901a1dec7f78846a50b294c2a95283869a418283bc50f20ee1f22940c655209149fe2fd86f0a4fb1c3410942118386084293dc5ef0de149e6528812aa4ef0884141823ca4af198c92b52758a8242fc0809194a4e716d40f58a5ca4e31c847be526d9faa47da934c4f5210149063b589eb1eaa2044936523d851e49a258ed241247a2c72920c475248149be7ea875524db3f3c2848f68930b13f44c2526b8bf20fda8cac4f5232949a685d80eea05f01cc817526780e2041409548058d861b144024167822a059a932c4f523ed498e086815aa1eb120487a52618de61c124efc46d13bd497e206809e9c3712cc70d525d8a5e1c2a81ed03d01dd496692c89c2a4b7110c21f84090949496623a89cc9d57071c7555199832a466292bc0c508fe4956204845aa4a704ec90d52518dee14bc8fb877d0e15493e29584bca49b12dc25a82b0a4970a3c0774c058c5e3012818c48b0d5d142e7f78f550a1e142c81852499db61c0c78c40d181960342923c5410a46110a2efc1010bbe12fa922c61505dd03fe08480fea18f150431882410b82110a759ceb302b52cde204847920bd1fc659b826c8ef71dec7aa87f1101a431c227509f851e427a921c541097a13041c381012383470421e523d88ea48f2030c28900c149062368b169c570a44715523f9fb2253291ec469164d48ee2dc83a8a2c3050c8b05239805e48de2d38f2aa46b11d42a952338faa3fc42849192a46309843574f959f3e3e52917c3ad21c220347f78ffca0c7418c3e6505188fe4142916c119066a059a842c283210935f61a68d7ca45706b411b522983ae44a287ac3b321e9489e0ca8193063d46f605691bca44b0eb423183d4a447017c0e65221850603aa90fc1a50522090290ec04f10b5461e14192051c5601ec8c3521b866e295a90cd21908ea11a45865219960211b45824eb38a82148c7598f4a980b148c60252178a460562030d0bb01d50176030805c94af14bc52b521588ca2be28cac52f23291eee3dd8314a4270bd4902504fa09e10f28c6c11523193dd619a81191ee94846249843ea41f47dc40889eb22f23fc2906c3ff22e1482e204847f088148262d68fa2a0ab118c82a52079ece400a902c1bf06a60bba816c0af2059480e39d9112a40314cc7dc51ff8286149a8fec2071b4947ee0a190c0a3f318bc22051f78a5e404a8fac663200547ce08a8162a3e309dc1b151ef8442183a81fc465207d47b68c489a286930d2483051eb937e46244d251e98b720e828f3c5351f71479639d87569fd3040416646199fd20d72209c6190825120e29d84829527462454951e38e4e1c6e1a6871a9f830e0c7e051e19f7a1d2a8efc18102a547763e58360a3b70d4c045461f815e02c430f902c8ac709fc3f7455784fe38aa241c7270ca6120c2b185570ab947663a18776a3af1c9c24a51d5808e41ba8e9c3530e394746200917ea39f20a402884c2a39b1d3c03a51cba12a066a715c1bf1c55135626a844ca393126407751c795a2462454851978a2e465a8e2d18f1535470e1ae87370f92143c26251c18a46056a8dfc11102a546f60df828904d53ec62408f3e89a710047f7880309a63ec28d7c579235d46ee1c48b02a08308c431c45118092410226dc4db0a2146e60d282cca36f069486ad0d5058d10b60c78193046d109e2138505085946d60d28236a367050c37e8324a363184431951af8b0618ca8d6c055010146ae11a86389ee314fc15f8f70899b16dc2dc84cc8b1715f42c58632a0d7151c835519b88ca43127b8cf7123350eee1dd845ea35314fc29340d181a2009a8d3c1ad0481189e313859681ff04fc07f47298e520d0c04551a5a17a1cf22d8c2730b6209c23f7c1a50fdd468e0b180ad08bd468602c8084818711bc1c480c30a99467618f82dd04d9425e2db90ed212e18ca309c5270c2646728cfc28106e146763318412867b0bcc19e519b9f0613328ccc18f05890dbe23789d6867b0cf41b751978a4a056a1b7c17f06dd46567f8919394a23f3a8c8d1850745463e19585d4826704cc0ab518d82760ccc7ba518b8c46141a7cdcee90ab63b5a755c3471f35131e29d84f9098d083e1048eab041d46261a686fd1e81461e13f81bf0c2a088c1354f4182863d028c2c10d02a53afe0a081589c57) (ReplayFast.packedGroup 6 0x1ecc43986490a06129421d88991f82222221dc381070a150421d47e79216408c44a464b8502114c2639063027a0cac278849b0f921f2c5e789eb2402422c25d81010c951ece3908fc48c970e046cb8ed312be1c8484c896c898f1404391856088a7192c964864b098e259c8b4906323ee241c40681210c9240041aa8fef0a06149438e895302e618fc23484528c97131c390872312d6259c8b4832b20c647dc48388190c921f3c3728aa123e2234a263c4fd22dd0a063d987230a02192c492837102260a044a183810ac222d490788310eee2f3c26382f712c61bb436092008f6725943f388b50f66249437e8281128613d429791f7101a203c7aa87e90286386c29f854112c6255c7ef8903241e3ce484085030a1a25444a780c307121fae38184248fcf25943d989250dfa0d3c7a088e88f670a044a187b3116a418c481902311191ece14087431285192e7be8263241d0dc62808e4c85030a0419d892485030bfc14088b502ee1c941a2837285031cbc4b2813b0502486c48142818e4a0bfc19f8371050223a2324c1211c99191e28e84e88c5b13cc80846278c9215b4325454b8c5a189a25ec6030c8d119e2ce83cf1f4d049e27886230a6a10042338415088e19941d6838910961094093863f0fce1fac3f485d90bc219bc7f787b3101e152c22784bd015a1b0496589cb093a29ec14483011a2d4b2e28087230dd1212e1d6838910954b161178c06a587181487752c189de1e5c08f52bd857e1ba21bac37502614a9e1ab90a2a4ff1c848ed472d8a021cb493f4489891244a2947c4fd102929562808a549f9b3f3441444899f9a43fa0bec17d09112a860908aa0a0db0d5438e40d58036007c06a89bc9f5b3eb4836499d933e11bc4ce526d8bda1bc2600cc19180207445f84fbf80623efa907c01d004a04947264e019c02077c6f942878e3a0a1c38c500b80e6402a6d9c1df1b6547b609d87d4a00b011c1d14aab955611a48024aab956211945554a5194a2422a3b2c3e32191191e33485cb089602d432387c50ec947764038646a2b70c0c1584fa780763e9a780c04d037138be2e480531c5d07be0f78a5c98cf03dc8ad4c078082301a579c04320dd2bc6015841d1f7d2bae20e89ce828b412c0a24adf818e06a2398c53b02f21cc2569c27f046d2a4e63283cf1e011fd63fa811e94331c8496386e88feb1fd47f7905493671b444c2490fa12217fa1a0c34115262b4a1bac9eb23b90d064d9837506822b7c0ba818114322bcc3a1c13b0666295a1bac9b306ea28643a1832f21451d0e0d18af10a660d0456f832b06ea2864278874315e6319c8094743827a35fa1bac9b303462bc429984a906822b7c37b854702760ccc7e98a570eee2bcc3a1853b0a02157c52a848515d50d063978af309ea26cc0bf8341241e2862146c28d06e91f7e1c4846f22f21f7a486c13b14ad0d064d98177068224344879185016d4076281901ca26b150490b844285d306540c882e89f7f167c7df510982921bf41a783249eaf172c30392a690733e7c7b78f570ada20e2866c4df09ce138c848820507c217fa864c2030bfd38be0dc91090bc534f669e8d33079e2f42609ce2f079e304a794c0311e5143162d78632a01b4b1c3554f3d86ae034c38f85210a4a117c2738172845b4034809409b9e7a184404d822c8cbb0c0432e50a1806a3cde30280931ccb02a4731cf85043537d60ca819306510f4e212866707a52cde37c82b093cf016489a49e584de1c4c1354133826600124efc333066a29824ecce611cca199c73149d3879e440a4e4d0cd1be926f60c8819304dd184e3878612935f13dc84549a3a1220f7427e83a69323264479b8ed50cce3b5a4c8ced91dbe19cc772497f8d1a4b1a395c03f0402183e06c91ac82db169c87e40f9a3da1caa04cc14902da4a3c08680f902b20264307488fa4da215a395c97f13ca223c4e4872b13460d0c140818306e925fe44789c913221c944bf4991911e0d0c4e4497f911e2724297899112fe3f3c4de888f139220347aa89a31fea26bc179919e9323428486448918efa4312315c62b2115223e96289e72586279429791ed137a4b0419589a313a6203c40c8bcf0f9e3f044ec8b3712fe224444789df05ea0d8c13b899093bf04841a989df05d60bbc32d865f054e096c12792bd0b2d2cde1998c6693bf0d4c38f8121254a0bbc0e48259049a4af47d549d39f3a152c4ef847313a6198c59b89d8a58b195496252c3a5960cac961470d86020694386820aa59b1c8c05e52cba3da26f2964c5010ac314ec0bc8560a58b1c8438e83530e424a2c96289bca58f1dc437c9048a58b0cac96092c38a764a1c2ea817912fd4b064d789e520c714bc27a906309354a8e1a892a2a57f1b3c2d786eaa57b06bc318823aa5771194862928d101935c66b88d7a9f773eec41c461b896612d428d851d0c354ae62d983a6a24b181489252b788360f241c747d989763e9c3ec86c685c7138417181cca56b160c2ff52b38ba20732958c62f087d073610e81cd00c613a2187c30f1e554abe1199152a55b19ac89b52ab8cd244da85ec5a91f4612ec85e8784a29f00c48a78074a553025c7af80b50ec61e7a007c00f044606ca3cac7950f424a9e0dc800704354a96090871f0a4a05ca951c12101a641de09e81728a13142483b4dfd83a607746fe52a1989a)))) (q (q (q (ReplayFast.packedGroup 6 0xbf42d581f112162ddc0ea8b67049a2d3c8a38b4892172dfc3718b6c920712cc25b819100b2009c28f851b0102036404f469f8a26137434f8e968bc70dac5ac42fd96fa2db436e8b7e85e7147c289815a83e32dac5b78b6d03e22ddc0ef815705fa00141ad8b7116fe0bcc3898b7a85e707c45bb81df0b4206743c4880b0cde17142f141f196de2dfc5b681f116ce07440ab820705fa2cfc002802f06b62dc43898b7b24521e343c0819a83e32dbc5b681f102ae077459f913d05be2dc41ad82f300091a0625a84b30b5e1a0247dc0e916b123a628e8e4691cf19e413e4477809e01d2190c38f064211da468c5410881232e029844b117f445c45bc7930ec602d2459c4b1235122be2778f4c85c30b8432348ad8a82413a20dc41b19be3c0c20f8f0691570f24575441b88363c6420e8cee8837106c2118ce49147330c663841b1981227e1e0906e8a7314e4876431b8c0e44a47c7821a86330c6c18c44bd80a6023c25e488d934e188c4cf486f8d2a429a430c03921791fce1a787f28c5700f431544d18b4a4ada061c0e309a1008629680c2803f008400f485f84663a9a41ec0691e51104e0208c84813b02742094823949e049a40ec2f5230d16c64de85b0900b0d1c8ce47ef82ea03c23f6c415154d1f9e27892668fb313d4919467d8a621fb200fc01f0cf91eae27992348dff13d47f8464b82223dc2324c1c905dd0abe37f82ae8c6b150429f83a88c5716b479981868bcf179c84a816c8bcf00d420f80a48b1b16a43ec44d38b1a134c948458d9c0236c2269c1d103aa3922257cc3d03a63752256cf2b0ace44521b4c75d0ea50866303830b04310a063318f3c82c3023c0588f58824f058409382810e4614047ee887a85034b340b0c161024e24d41a68161024e24d437e8f4111e9058631a92a706d2058409387ab124105861b486350c56192c09382810fde20742c6857f0c66188c42f84650a5a10041c083791f3a423c406880f0fd22f3c212803702c2245c2f3863f0c82190c256850f02721c1405086c10eb23c3c402892c895b1194200852d1f3a203c3f48425179e20347aa885f06f23ce447d90030de604543f3870502c612b425785a9016240b20b0cfef0a8a0d0c39286490e323bf422886f302c2134a40ec3690c6a18ac3f782810c960cec941863f0c461194296838107063e74917883d101a204433d8fef13d617647fe84d7099e179c49e85031fc60fe22f3c62308ca20f433d84010a5a3e7440787e9084a167c8478037101a3fbc7fe83b108a202bc33f922f04ee179c4118fbd01411fbe140812712721194941863f245e25542818fdf241d192e09388ab2506192c14088b30c7e119491788af0a06483a325c8bf050222cc232852d024e22ac32588ad103a0d2431f87130fde3e7441e880d0cfe3fbc451827708a208848de889e903b049c7be88aa8c97049c19d88aa8c570a0409383690c6a195440e864b12422464279919b102227ac325891909e6412493f85170a4a18ac47d484989e641547f788e8903b1c8494547ef8c4622ca3d5d18911cd18d6093887b231221ba1b4c3690c6a049c43d46498c7e22da31ac64906d2049c27a8fd91216246490c90e1102227ac31a8115204622aa31ac12712162464098806900e6232c71586348c930da409384f5004a23ec08b8fd91216246490c90e1102227ac8458131020201cc465830122fa18d2316c5e11ff514f629e916484c71c8413143698dfa0e14259814306d1176e25d8d568a9b12a427692ba8877145c76043d388da21ac408900f101e1fa429584f3075a10041c483d3245d101e0909076861b124c9584309827a240a146c3552549030e27680c2824f049c17f8127051a21bc158c72511a50a36093872502fe0d0c1464127911a10ec18182810702252444082b1127a11a4093923f1e1a150430e86350dee14bc870880d101e20444098fef179e403c41f87050d823c3c4a286c50d862204430838106f21644141830922e617642f088d106021fbc8db430986121904321866f103a18b43d3807304f10c2623483ad22e2212420385e10bb61eaa093c88d087625244a0852d05021004158893d08d2151437b8127115a04ec7ce880f22fe0c22093c2b10f6610ec4a08281127a2534093830983462512158c43b111a252427a886106060a042a2838106f216342c880250afe140c3258e4d129a044c23686f70a5e1534406880f179e242c4a08633080242643118705124a068c45689450c9212a48bf82b1061a0c241ab8e8e924b188c7aa852f0dee11b42a2813b02c602bc058928d09a6423c25684af17421904321803720e1242e1c08385120f15046dc490382ea4302474c80d2335234e1a1919e916f1c9457648b588da275a452c2530e31223621d872f0a9e2202425c0a51f0a44e23f3c465251a2034500464b893241f2229c2fb154110ee19585d50876114c45d87230a023f74433445388a60cac37b8381070a13d429791f7101e2f3c7dc870b0d82187417b864b1fda1c8445f8fc106ce22ca325c453070214bc27a91f7101e2f3c7dc86c11e1e22dc17b881113d6005400e8e4d0a0622bc902889f220a01cc61a84bb0251114e00a8025004200740928371231e229483188ba8877192c26387e706560a0422985330dee3cd44078bcf0e16187440c87cf0c96131c1ae832f2146) (ReplayFast.packedGroup 6 0x46d2569c1a504422b4a663d0450d05330e1238e26990b06440c78208838b07141054a5989e22c7a393c72714b130d6318910e8be72ddc0ab45ed85ee1c8437585ed0be61dc47d58a9e9857006c0c88013031e3d14105829701052e8633181271ecd2c2e90c8b1324322c0c90c846b16152dfe0e18faa8c5b11ac316477796ce1dda5bcc4730cfd2c7e804908a960f18bc3574adf8d5e156c35644c5898a1f223f2c62d00e61dce3b987e4956f0d4c2ab80d71039131630e84c4947f19d46d2495ba1c637fa1b9c66d1cad05ee0bd837292b3145c290843c823b047405c90b691a716d42df86ee9187117c09343458c52089411e4177844244220b7c16f147e2c1c58f82ff0e4a234c55b416f96f205dc8c2895b12b20d1409e817702de2b7c4614b7996f22c7a5bec6c11f712de65838a3f16774a9c07c4b0796762c1c8c48ab696772de43a18b3a96f7060407c4b798a9e03e2173c2e71f5918b627b80730c592dde6268ddb03c23b8a5bac41f114508b627a822c96e714641934b7180a217248554b6f8a2a146404f4967879e259a55ac1eb0ba2488a556c7630f51115e1c1838508ae049a457c2a91f4114c629888ae95572aac55f8ab508de2ab25b6c11520552dae32b81271f0d2d9e2a291d096cb077473f442788e20e2421347bb82761eec7fa4b6189ca0baa5acc4010cf92d5e0a18324969f197c9414b498df21c7a5a3c5210e2a117a59fce4903ba374a59ec52f1f8211cc82e44cb874a132a576c4731fd50ca637e832895d7140c390902691cb13dc80789eb11c92a9e33391369543169401b838e937b16ec11a8c07086a26f2527d1550e9526f611a8f7f1eca07e41fd49958b420784795496d80a2074c03a496783b6259a4b5c09303a60c6a4b3c02b239d259627e84e892c716d40fc85fe92bf049c8594311987e303c1888c2a92af1be47b3871c92a73b244a98e8c92ab06440c9826c92a70c44713489188e6224484c49518c462cb24a7c07320551df63be8704929b004404246cd8d9a1b7438e49499c523a224a2c2671c15250e144821292830d2c826493d8602437a49ccfa504f924d6335860308461892496c4230149245e0c984b50966245a490c92103be07745a34921967a078c5b249198a3612c428985111efe0f8c22049178c223fca485c1d9221915c602981891f3e20242b8911492071d643da48fb83b2479488648e98b563e8a3b2c66f21f115d62ba821a8d3f181c88f866f0b8a1e843e286448d03447c896879e8c57014c05945e59f5e447a2f1c037012608ea17ec6071cc907c602081fb010107b63ee875b0155065e06b91ac80732db401c8b61057a0bca01ccb6d03da0bf45bb803916ae00fc0cb82010e56240c5a78b6703aa1724029907321a100e65ac85e3169e00e417e8b77032e07c45b3819b83aa17240299073033507c60f680e316da0804044836b05fa138c26e890300860fcc28f84e5049605cc48b8184832f07c40cb82368bc707c40cb82370a3a094412a871e894b010c91d44598b4207542e485e485fb0bf40f684b121ce2dcc2d6803d16da081c04483c107de3e8c5ba87870fb60e3c20e8b4885fb2d640cb81f103da038c11b423b814a3dac3d641ed8d3e18ac2528b75167e178c5a7804f09c6146c22c823b16d62db417e820303da00bc0cd898f13261e1c23491cc8c5707c411d828316d5178e59f823b16d609345b381d3005e1a02252c23b16d62cfc01784a5049a2d9c0e98680894b08ec5b58b6d0bc60bf411d8b6b0d4e2db410181ed0a36138c28988e90d3e2d643b28b730c560f0425384a508be17342f4925a8c57147c28d84e309ca18ac20a8185094605cc129845e8ecb1a9c28d84e307c616cc3b284a50b9a117a474c23b11f62daa34fcb3f03a62d9c11d88e916d50bf617e8b768d03066c3bf8f9f12590bf659f802f04762dac0f0819b0f0e1d3c17e8b750efe3e7c0f881970d02246411f468180ea013c4968b4e85fb0f4403a804f00a22d3c1268b6684772cfc01781dd03361e043d282fd16ea08ec88d8b7a84772cfc17e8b75005e07740cd878910161e1c3a7823b16ee168433c83d10bca11dc2e48b4f04ce2d9a11dcb3f05fa2dd401781dd03361e1c3a784b10b9a08ec340819100262d9c028807507820f2495c8b72847709d40f8819704750bf659f82750d3e0bf44858b768d3f2cfc01781dd03361e1c3a7827516da11dc5a7807500a22d9c490869f16ed24865b58b4904ce2dec33790b085fb07c40cb8919047507b60f682fd167d245e2ad8b7e85fb2dac49082fc8d3f1b8c5bf45e98b5e1a642ff42fd805e07740cd878910162db428984dd16ea157417e81dd0cf20f442f441ed967e00bc5b6869f122e073c10181ed03362ddc5b3878700a21d3c4908b7507a24a5c5a4492192422dfa48cc4b107820f3c5b9843523d11a7e01786650d3e2de42d3891916ee07840cd878910162dfc34986a916f62dd42e291229233144c26e86a50d4e157248bc91916fe248459f802f122e066c5ba851b09c61dfc3c38f9f0e9e24b45a78459009e263c4ca846b00e924b612a824d16f644a45b349258b9a1a02490c55b16b1246614181f0922f2cfc5b681e105fb1b8c5bb41f196da07c449081ed16ce080c5bb8919167e0bf42d5802f122e3f347954921922e055a48cc91703e22db41008156922f)) (q (ReplayFast.packedGroup 6 0x3563328c4d0052152406a8edb0d4e1a547718eeb071a111c24f8295052e0384696808f08b63b4c7c185f288b7166c21189d2871b180c77185c5189a0e347698f831bb62ddc91c91dd0efd0e3630185c5251247743e940d5883e035414789ce81ab107c332802b07a20f247718ed30d1e3e0c7758ddb0c06169c7964065989a3354014854901aa0194771838d1db6129c07480e102a634b4027845b23aa3b4a22dd1ab189a0f3c6268ddb099a453a1c6ccd501aa07bc0328ee3189a00a42308b2f07a20e34239841d0e36275c769853f1f0616e48378f9102b61334087852314fe037422d82911b590e3601580a30eae3d843eb8af11da63e0c38541ef8126023c42b4065989a00ac01485490b5e18dc0f78e271c16024c028838d1db6129c24e80e1088e34b405a80650ebd0e36014838d08e611bc20e89d71da63e0c2668a7f05222aca1c6cc4d0b5e07bc70580510c6e389c049818b005600a405187570ea61f5c3a6892d071a3b4c7c191e920de1334087883901ba34b21c6cc4d06f60f241c68809071e01d408185a9099a35641618eec81ab313466a80291dd2251c06a888d1db50356774841f01aa3b8c33983d116610356774841f005602ac3ab8f610fae13447698f830b66376c0f785a701aa43f24a3c549094e3b6c20f892d93ba11d44e748bb81c6364a45cc41f083a3ba45798ed28e531ca43a9488d81d2364a42bccc31a5920de20f84231db6206e1f28ed28e5b093470544cd989a376c5bb81d30b5e07bc705413384c234b2014c4cd1e9a1334014872d23c6206c79482990266397240dc53b0442206c41b8143173a3e642dd8236906f088411e48358ba2405a40dc2211c4e050c181881b046a33546ed8093006a3ebc10b481b9c4e3ba440d879b0f3e3d843eb8759106a0f0411f853b19aa056c55082c31da615cc28848358112313441a8ddb0b4e00bc7d148359f0633547698093005624b2396c4cd0052478c39648239f063b4a396c02915a618e44468ee88e533dbc40f471b883e10747a244cd80521c6c014918909991c2e4ca8dda892b4274705402980523f1424a4563a5423b8a24ac029092a05e46c944c584462dba24ac563092a13140144563850200a2262c1751b2512564f484a31db627844ed40d583a6382a014c0290ac603521afc9b700e6262206ac4c50a76125452f8d930cca120c32a81271dd6140438e832f0e521c2c1af80d5258e286456f86c10c3a0d743e48bcf0a0d1c2e38583010e591ca632a871d065e1404241897712ea049c32a886312f62864360835d0f922f3c8f3470b8112393462646ad8582465a322c2f71d41131674b8645104613147e3865501161bcc197835d0baa1f244988b09179e4b1c29a870b0c3a427a322c9471d2e208c6c98655051e4b1c35986ad03463b8c24c80e523d23992262ca4123b6289445c88bb1462285c7e3865506621bcc963835d0a6a131484f435f865e09d4128824504960d7c6968e271c161f1c02980970c0e172c7aa8645106e20d439d8f8d037a3fd410f45638e5200a220bcddb09b233520c1c24f1c1500a66c984170052060c0bf8980882f00a420b8d92899b18e473f8ee8882f060c0bf89e902fe26fc0bf8b9b13b614d431190991dd221448358dff21c616e494f8ed3082e3b6a014cd931ece3d642b18181117622e45128a4d1dfa3a9c42b88591dd200a43e7863923e213344fc828314923a24278810121162adc50b4f679b263d642b181811ed63d9c2ea8b129ecf188c7748f671bfe16dc2dc90e31da63c3c28191bb161d3dae2ea8b089ecf3f0483c8fd29eb3158c7ac8f3d14613d662b18f3d17362c845968afd12a214d484c8ee910a241ac6ff85b919aa106476945639d2e3d9c7ac898312f63dac19786231dd218e4433897510c63f04198885912e61f3c4ab91f10b5e158c4b74f6b92f60d743e48bcf1f8225d27accf590baa27027accf590baa26e27b3ce97138a27347acc6231dd214044ad4f4d8302364a7a2cee923d23b4a79ec5011fb93cce3118a2a9e53060c6c94efda1322902760c13b23b13a9e526862314813a5e0c28d929d1f03143c3912d1a593a2666a86391ab200cc2f282370c2218cc2db85b91dda3b4c25d8b291492175458745e5a1b616ec71390ed0126179477544cd8a7e33540888d59099a00cc31986010c22389c0498e63014125464a88b209cff2b143118ab89ccb4a8458d4dbb83ae36ea726c98b00e6270a723d213132d25060d8804a855f1b04157414982922502715c62f206116363908e2a88af00ec2c643fd88ae0ff249ec6cf12792a9e2cd8aa68bcf023c2f3486f81c221ba171c4e505c5265601789949543108c55044d18062134200fc5a12525005e00b801e903b0d4c40e49a38af2268a04cd22701313216642927c9c57115c80649f3a3e227ca1a5c1a90695159620085649c533eac38f498587060e14461495792ae1c62265c985099514e6391850121c614e22b2c4630ac9386e1a9900305d22e82155c2ab1c032e849414dd59f9219721a5c149069637526facd9d1741194e32990489bab37d48264db188ca36c48524dd385ee1bba6dcc46f205d36c68198f9c96f3188c5bc4aa3824e42ea2a2c54520b50b1616282c6902f11bc7fb414586a20bac17782a5038e05121cbcc35087e11041cb8aa2858b205c1624d1784fe) (ReplayFast.packedGroup 6 0x169488192ab0126023c0f6ceeb0266389a0d0c14d19aa00dc03283c1005215246ed85ad03423ba40f68e5d06de3b6c1f78ee3003e077c3c387890eb2202c7e5911d1a5a3bac06d86218d0e429a1b7c037083a188405541ed99aa01940a681a11dd207bc6ed85ad078200a42a49103083a3b6c35083ef1dc6410471381ed1dd60dbc31d81d50e5918ee30382d7030d0dbe77585ad19aa00dc07ec0fd1a5907b6437824f1a5a382c0ea88390efe061a0d0c037078220dc0f6414d99aa01941e081a11cba313401b836f1dc6078c2cf814d0eae3f2c0508d2d000e024c03a8e270ea20984405911d1dd505360f1814d0e9a447403a84771dd6179602889451a590dbe66a806503420f04626836f0c76116c77480370d32179231dc3c108b63ba42dd80371db6107405587570ea61f5c7b7838f0ad243bc7138611046618ea22dc037084607b60f68aa086df335472e80371bb607740c3914f0f0e001c89541a180ca06841b7845b0d4246aa2f9c2bf1d41116e1c383f70d3646aa1b7ccd5006e01941e08ee908462a843ee875b1f9602a46968093198506866268cd5006e01941e08ddb0b5a07bc0d08edb03de00a42a4836f1dc626543bf87871ede1d647e58d2d10de091c775911f1c4d0dbe0f78b9d01421d5c7b090ff039e074c7058ea10ba20b8c1f641a1883a440a06ac24d1a59019666a80651cba03540d08ed31f06010c86e8ddb1dc600d400f87870eb23f2c22d8d2d1db6036c55441a181aa019472e8cd503420dbc35585f28e17023c4858053116d1aae02086650d563b6c34c86871dc63bac38587530eb23dbc3d487d31a5a0154411882781b60212411c1cf04f91f4e2dd8f5f1c4e09f411981cf03651c2e2e28041006e3f2c696805501b602140e781e91c1602847cb827c8d5700dc45c845b0eae1d4c3eb8f6f0d563b8c2cf83c7071d1aae34292af1dd6195e7138093223d17ce1b786650342335401b80d500ca39746ed849f0f0e1e043ac87a508b63b6c34c8ee303be09f224fcddb0b5a00dc7d1436f8342335406a8065005215241b790db1c4e127c76d86ab094d127e049803708b60e343a98ee31ede043c88f8eea86df335401b8e5d005215246ed836f0f0e1d647e58d2d08b643ac76d445b917202aa1b7c187003e073c0e88ee31c1616bc52e41a199aa00dc06a80651cba00a477485a508460dbc76d845b0be6127c06d80e5015634b40a987570eb6023c08087d70e8a440c0d0893509e614ac4358eeb101e1a342f584c10d820af4375449f9dd2169472e80370052152424f870b1a5a3f2c3ad8745126a195c775470b8082015486181ff010917ce1b78edb19aa019406a82410be61aae0728d928be73ba4211899e88b70dbc76d8cd51dd2108c2d280651cba00dc06a80290a92129c06d80ab1a5a1d5c3a9875b1ec23dbc3a29125126a389c775845b021e3b8c33a909d04b6382a087c5cd021d116e7d18dda86df335477484230b4a019472e803701aa00a42a48677051e02ac77587570ea61f5c3ae8aa108d20f1c77185cd06de116c02081ff010e013402a86ab1a59116e120865715550dbe55d8241021f07fc80b40d580ca397466a8c4d005603541b78edb08b63b4c7c18ddb03ba1c2c8f4906f021e037c696914b0be51c2e62680651cba116c7698f831bb607741c0836f1db6035466a802b1dd248e43c387591f960284696809301be389c0a991910326011c08590ba88b70dbc76d8c4d00ca397466a870b1dd21f4c33286990d0e3b8c22d8eea8fa733540328e5d189a0dbc3858ee91db6035401580290a92127422387d321b6389c04980a10ea63dbc3ae911f1dd611546968809809e02d23e9ccd5189a00ac72e8ddb03ba16b47478f2a8e3733540158e5d1bb607742d690cb01551c2e76d802b005215242d2842301561d5c3a9875b0fae1d743a28fbf126a3b8c775868d093a111c22a8d2d009e1aae04780b486df035466a8c4d0056019472e802908c203cc0bf817506de3b4c7c18ddb03ba17cc3c387590e9e02ac050846f000e4a5a2f9c4d91bb50dbe1e4841d162a28d4934864515c103560328e5d19aa3134014854901aa0dbc76d84a70d321a1c3328ee31dd6078c22d8ed31f06376c268d127003d116e0f190f91c4e00ac1e7859f223a2dc44138e0b0e9e4a6412c8d2c86df397466a88ab1da63e0c6ed81dd06de199413e91330f4d0dbe496847306dd035666a8c4d00ca39740148ee9128e199406a8edb08b63b4c7c18ddb03ba449c91c445b805231344a3802b070e108c2d289cf01564a843ad8ee30e8a1a3449a8eea81ab3354774841f133a273c12083c910450196032845b15e63b4c0328cd501aa116c3508edb11721a6c77181ef006e0f1c2cf910088b703540328cd508b63b6c073808904023a8222dcee908c222e426880d91a5a023c22d8ee30d56093c705838d1da63e0c6ed81d50bcd0e361e3838c89a322e40448293133d133612a8d2c88b71a3c86e8eeb1da600dc2d2828f81563de495540d580ca3354014854905163b6c59788b901aa3ba449681ef01c603640a991ab007e376c8378ed30b5a440c1e38ee3040a16bc43690cd08b90a2e07384a681ab019466a8029083e22ec496406599aa019406a8ee9051e0a2a1c6c41d052f167c881428b989a1a8476d869b1dc60f444e7841d1da63e0c5bb828b1319))) (q (q (ReplayFast.packedGroup 6 0x3b4c01b8e5d082a0bf477581b71dc6167c1898e27012602a4881875707821cec0428e0b121634b422a812704d2255a042c041031e01640f485d3010a099423f895e862704cc14782fd1dd606dc77181ed0b7601040148cd5086a3b4c01b8e5d046609840d98d2d03d23f2c47d8e0a85fb07b414785bb026601040148cd5086a3b4c01b841505be20e471342df81260bf2147c1ed0052335421a8ed3051e1d5c7b0849e851f0a3c77581ed0052335421a8ed3006e10547e580a91a5a024c2b6428f83da00a46ed8cd5086a3b4c01b8e5d082a127c3bf87871f3e1d647e580a91a5a001c0498e2704b2382c0e8911283db397401484151dd2105c77186750b3607b476d8cd5051e3bac16f8312851f166c553828f105e000c2d1c759014d15b61308e2685bf0b7c774456783b209f20f6cee9082e3b8c2cd8e5d0cea07b40998029082a33542b685671dd6104c189ce0b03b217241898e2704c2427469645679dd200a420b8e5d1dc619d420a86030b8a159a2b6c1330d56206a2b3caa71b0a20aa20bc1ed031e04cc01485b522a608f420b85cd036e185c21f838121ce165c36489b309fa0af4376441783da04cc0ff85b5008200a45ce8eeb082e1ac421f90e707d617fc4d190e91365105e7748e5d19aa04cc0f681ff008200a420a83ef082e34b404780a70eb63a843a282bf255a168c776441780aa209a0dbc3ef036d0c5e01a8f3b003d0c4e302907f0f290b7e133825b1a5a389c3028f5b224907b67748e5d1bb600a420a8cd503da382c16f8ee30cea077c7b186030c0a3bac12d8e2683db00d472e85a7005210540e892370efe1e1c3c48f6f0eb21d1496181ec85bf04cc6ed80351cba169c0148415227a3a8416f82dd1d923a347d1877f0f0e1e247b787590e8a0c5c0f6cfcb255a07b2171c02b011e293c94c413382660b8c6268e5d005210541898edb19aa00ac05587570ea61cec3a68f6f082e159c77181e307a24a5c20f85e48acf00a417181331cba31341898cd50056105405587570e761d4c7b784170ace389c877856d0be6382c02881b983ae06e22f9c5cd0b76063c13381eb10da15c67a1826512bd159e099802905c63974626831319aa00ac20a80ab0eae1cec3a98f6f082e1a1442f441799aa313472e8eeb2452382c32b8eeb1db608cc12c8d2d01de495422589a0862700a420a84351da6335401880ab0eae1d4c3ac873b0fae3dbc3d48fbf1dc60c4c705805103ae48a477584171c4e11e6877856d03710c4e66a84351da6063c20a85d103d617a41e08479071e049c2b485a921de3bb471386111f9104ce1718c4d1cba00a420a8ee919aa00ac05587570ea61d6c3ac873b1ede1d143d492c31c4e0c4c2b38cd5005600a420a80ab0eb61d143a987570e761d643d48f6f2586389c1898edb0cee43c412d8e0b03ae445409945679db63ba477592ab0b4617cc7764313882a0c4c77584178eba00ac1308d2d009e023c12d8e0b03ae06d42b882790166045c09b83350e6d0c4e9568aa70b4a168c7718ed31dda01241f186d120ad0b8e6268e5d005210546ed802f03ba0b8c66a871b1da602ac21a87570ea61d6476d8f610e763dbc3d490ff0ace15a488d8eeb0e5a098412d8d2d222a382a171cc4d1cba376c0ee802f0052105477492370f0e1d640558cd4851700bc8978994836f1a3408741a19b5e033a0a6c0310b3e11dc854911c81ab1a9c1f7828a818744740db827c80cb03fc0134029829a3b4c01480d5094a0b8c6ed814d1da6035486e8ee319aa01941f28edb0052129429f80430702030c72e81df0cf21342061c5a119aa00d40f780a10eae3d8479581d51d42382c0c880591e96030c0ac40d5829a3b4c1898cd5189a00ac0a68ed3005201941e08ddb01aa39740ee81a1082d107e01583dd9f96478423b40d5989a16e41e08cd503de376c01580a10eae1d4c7b0874d1ede265477180d51a5a09344b68e0a81ab1a6c31b8e271bb6335494c8f5f03a6107a014c14d1da60e0403283c119aa3ba401483e50086437441b8edb1dc619cc2cd80d5031e170428886350c121ad44ee807907b918262e092c51c4e04442f3c0930c0a356431280331ef503567718ee91db619cc66a8ddb0c12382c06a82410d6a2aea06ac5e701a918260ea8459215e05b22f3c0350b36179c14781d5083f060c775402999aa01940a68ed31dd20c4c01443dd82223dca189c51105c7192c7504029989a00ac1e08ddb005239740ee923903431e1c3ac874f22320282014cddb189a00ac1e080290a92068476d83e31dc62ddc4ca87870eb23f2c696886f1dd6199c85841a19bb6169c626802b173a107c14780ab1dd61d5c7b08f2b039e2ddc0e98ea10b9a382c17183dc829b01940a683c1034218ec66a8e5d0d563ba441183ef1dc611840148549111a389c04983131a5a036c310869f1dd50c4e2cf809322061064296803717362e7c7e587570ea61cec3eb8f6f12160e4410d911f210e382c43586091dd62034132880306263b22446c5bb10af010441cc233036607ec750482399aa3b6c3e9c41d006e0dbc05585690b3e1d4c7718f6f255e1cb68778e268d570f0422d463b8342053431d8ee90d4316ec11a8c068c77053403283c119aa20dc31d8edb07de3b8c55087db105e1694014854922062a9c0478eeb10de34b21c6c08f071918ee55087db105e) (ReplayFast.packedGroup 6 0x1c8432e472d86620d72203c355080d1c6e1a981bf0fe23ffa355caf91fea2b6234dc66323a5192e65e864b1d091a3e8348bf90dd51a2603986888d1b2e8c5d2842316991a2627b87732449195e62f8bc1084631c2325c4231cd9060e5bf81828c8b0d4c4ab46218a66188231dc11101f1104611184108c6f01cc96046278e52000a312c0c124410ca61a683288c4314d40b7460f805e07841e89151132918261198f648bcf14b46dc431d863a179a302d2631159168e2d1846f08ca2c5a301d2bf17ed0c4e331812703260c4a2f9d1991f91026e8ff809a8bcf3b5462183cf1d9517962a091c08b5313f436486e88b4f1504759459b8b36054a2d1cb1b08c62c922cdc15b027a06122bbc3ef204104ce0998e4081fb03f46e08c1b03c2395a2b8c1eb07de01048d040dd81ba363a2b6c05710a913360289296897b13f42818f7e895b145c7c9449f914a1c5a24ac51719b5122628c905888ab1504905441785861baa1f3c5b51f510e962a08fe4815316441c28ba101510c7618e8ecd07a231021c7c09322050c761e383c918890c5e25889648627097c4ab429785661afa147d2bd0de106ce2e081b283f3068c28841f383520f9a0b9c1a902e507be1e7847683db0c7459b41e58082457a055c61505d9029e04781f28007029c00180aa838f147438b41b38092068c1d3418389be175c5fb414d9ede3d5a032c1c700c904ce74d81e3186503f607e8bf303c6375a07ec1df03ba3112054c3831185028e1e083a4810b0f3c0a64029810a02a405186890c1600a411a8fb6805302a404280a3005210546ed80fd039e04cc626824f1c160754771886d07820fac76981e5007a16b41c78e270fba1d6c0f641339bb6074c0c140fd9bb6028c05480850052105407e8c4d03ca389c66a803502da1d5c7b08f2b030e16847698ee3040a0fac43640fd9bb602a404280a30d1200a420a80fd1c1601440f28e2719aa05b409987571dc61d342d785cd252e0f048648ea08147021401484151dd206cc771859b19aa07bc0518c4d1d4207e476d843f0ce6170496282bd0bce389a0fcc0a9010a028c62681f9039e00a47748cd5082a039c12a82491a5a389c04791390f3e1d647b68037103602220fcc08501523ba40d981f91dc5028e0d98ee301fa382c0148cd5005610541478d2d011e028c3ab873b10510a3e0428255015107e61278e0b0b92092471386051f7613320d9cee901520214014868f0b9a33540f789630366021405482491c4e024c01484150056212a0f7c02919aa3ba420a8ddb03ca428471341e5810a092405441b3989a06dc1f5843e81fb02a412780848153021401484151dd603f405486a1189a06cc77181e51c16076c66a81ef0056455c89441f380560a3a0f2c1b31dc6021407e80a90d4208d4014841503ca3d9466a8ed3254207bc14b41b3810a03f405485bb046a3bac014841503f206cc7b280451da635641bd83131c4e062c30383171c16172c75082bf05663bb474685a903e50c5e05480fd010a08d42dd81f9036600343229140862702a407e80850d36217a17ec16d212a43f2099c029082a265417e87868153376c775808500521054054813285fb1d640f6c16d19a902a604280fd1bb63bac0148415048e34b41218e0b00a633540f7803501521d5c3a9875d03da3b4c21a8edb089602d20f6cf61241104ce66a8e2703de181c731816c81fb3bac77480850052105407e8ee3154e20ac4168f6f0fae04cc0f68c4d03ee010417e8e271ebe183c69642fda58a16fc2e08eed1da61eb475082bd1ab107b67758029082a2a9c417875910563e7c0f688291c1507b60428029082a090c7138cd5012600ac05441339dd600a420a8aa710563dbc7cf80851bb604cc7138f5f1a5a093470581d51ead05b601a8f6c826700a420a8aa7105a3d846ed81331c1607540b68cd481fb3ba477580850052105407e85b519aa07b462692c51c4e024c18b911e83db021466a8eeb0052105401581ed03f216d43018243045e382c0d98f650312172c0228ed31ab23a841bd85a5057e0acc7768e8d03e71eb435d857681fb3ba401484151bb6335401a80fd03db3cdc71340fd810a3bac77480fd189a335410282431c16091c69684bd1db6039c1f7808881fb376c2d38eeb010a07cc71381ed005e169c12680fc83e7169c09981ed9c16074c24441338486021672e80851db60c4c771867903e60bf40f681330052105466a84171c4e024c05387530eb23dbc3d4881f04fa073c0ec8e0b1d4201648a6826505ba254a20bc5bb008208cc13081b31a5a07a424a431383e60bf40428edb03da04cc0ff886d19aa0f041f587d31da507ce6ed8e5d03e63b8c0148415062507ce6ed8e5d005204cc0f682fd03e6382c0e88415082e389c66a803501561d5c3a98f611ede3cac2b490ee83e717342d7819103e621b41338570882f0bf472e8029082a335401a80ab0eae3d8439d82611a5a096c70581d109590bf67758029082a105c17e81ed0b76215c09944179c4e181c66a90ef01260c5e2d1879e86270c5c66a42fd9bb60bf47758e5d1a5a021476d844b0ce200a420a8cd5011e029c3a988070c4d0bf60428edb1cba3bac3388029082a0bf470581d119aa00d449c80aa85fb3bac014841504b2389c66a803505bd0a3e8ab9116810b07b414785bb0266063c0148cd5086a)) (q (ReplayFast.packedGroup 6 0x1edc4f587cf2116418c1ce83351e7248b48b18361026a143409c83290bee002c16a81b906f20a8216ac189031a0b52150c27511ee135445341b9809e040c01684a9022e04143a087610f26013c3db80b50542200416d83b103710a863da87930da61b5415081b905a9002e05d81172056013c83184f51e6a20444f5908b020600b440c87cf101e2f3c4068fef0a5612a446b88db153a002c39a88370c9e1d7c05a91711b32190c32086d3104117de2fb838a865306540c9832911b117de05d8f3509ea20444f5908b0b87040439091971f8d0e7605d833d000a418c1c584f51e6a20444f5908b02020e7484d901513fd0e7605d84f507163cd440889eb211604041ce909b14150e7695380bb067a00141c58f3520c6204c41f8117205601a44ff88a102861bf41a682ab20c20c9431f825b04c209241cf8157114e25145bc8a031fb628121c5c1650a7e0cf400280bb09ea0e2c845810102b604d40a1813d073a0cd452b439d867a001405d906313fd0e2e05d89eb102247da1acc49924d50d3e79a881113d6045c1a1c4f502590cf619e8725068630ba19ec33b02fe21044cb817f0176494c4cc42ff835620ba14cc46f152906c6276852b0ef902ee05d872301764b240d880bb1e7a25c20d8c1b1000a463c05d92cd1e7a26620d8c72f0177269417f800501764a9c5044161905a229204dcc610c2e0d3c37e88af0a062d3c155833d1f9217d40d8839d0b860fcc31c8437085e026a05dd1c51fbe2a440af835902c22a4480a81a302ca13c40ab8335022a0d6456280bb05323fe43e387cb1eaa27ac916900b026202b455889a500d23f6c73f86390715058650480050fa22a6c19a81150602068c0b284f10a6605842fb834d2506096c8d945f784ea23c4155839f860217dc3df43238346059217fc2ff06b20d0c0bd416186c21f2c4f5812d020205840c28d7c82c30c8c0b040bb958a229c1ac88f111ea0a6405d8e4117062ae419585411536050c37e8fdf0a4e2a44205840d069a4a0c5a782ab1c8646cc7e4833504c228240b9810d10720e7c4a0438b958a0bfc180800502ae229c14c8e591d0a0cac3718a9b1cf20d3494191b30ade096c1598dfb03aa372a14cc00505324a9c504918f071502ee20a88f111ea02ec281878b158a39fc31c88a71d3a392c195838b95360d349418249236502ee0ab841503460594558838900e60e2c3908ac51cfe18e445385e108e230ec05d8e4b01aa3ada1c5c68f1d5d0c8e7ef8a91066a068c0b284f1022a23c447a832307161ffc3e7874706c204c413a806909a90c8e478850306450e2e180841503460594558853107121b043a282cd1cfe18e47bf8eac82c3068c0b284f106023f7c5488335022a23bc4798ab90a8242fc080810d0f3204b43ea86c10ed61db409b8b451eaa17ac5589051245a12fc55f838b02c20d3465f417b800a068c392817a8c9f3fe4845885b026102ee1e084b907123bfc8348511017640141668c6306023a8a26ac30105564a0c32d857d035632121a5c6c10e06331a19ec227069505960b28ac116f605945f08ac082cb059459d8a0685b31f1c3e68fef1faa442a0b2c165000a0b64547833d01f10b660b2800506760b620b2c9cf151e059416cd2531531059637e82d902ca2b0a191c93d05550b664e78a8f066a046447688eb20921c8432786511baa3f240ab8aeb2482402c557416582861bf44e78a8f066a04641a6928316660c8c31f8abd053611b4500880d1eaa1edc7f7816505b2143426a49cf9fbe1d0c54c477b875a11a427981150ef643824d1c275134626ca4ded1f91d0e3c9433c8f1a905320a47378e790cd239ea414c8290ce619b47404829905239c24d9cdc90ce219dc78f49a38cde19e478a499f9cd2354425d8e7c933b2594138471b97421c6a4cdc10110ad26162498b0692db145490b44c5898a3afa4b2c0c51545243e370890e842317c4108494d85d225324b1c1a301f125360329244820b04140818738928f04fc8bd481d8a6220748294945822e253a49ccd970c5e12223bec6230efa033a49ac5471d824562496c6731cad240e16680fb058d230e61a91a69177140c93d42b185fe0ac245cd019121d052e37e814b064922de296852b02dd22ae7168e90914b22ac4528dfd1b7522b61da83b9094122ae4528bfd03a23022452cc291bfa3742447c4350481223627884c090df464c37f485f89ea04548148fce90af13d408a92791f9d02a609380c501510a7e6a58903053d212e324924e8333090411e81af0331006600c894c815315fc0544839808200fc16648378d8a266a1b4c369016920be36782cc905b1b8c419482b832a063c16348298cce39ca413d28304924422175c2a705d5070e0e1825b1c51208e31f8b78903b1b047f4471b86921c6a40dc02b1f9502160f1808483cb07a40f24145a30605123f2c4f70fc91b361a986cc8b6326142d8480783b62dc23fdc52d1b611fc64de85108e03076471740d381a6049c82542298e0208a238ac3010d9e1fea0c1c72106021d142fd8fc70d9e132404587150305047640e8557023a484a3eec4ed22610aae70086cb05551eee19b87ba8e1314bc38445ed8e420bdc2f68fed23051f4e2818dd305ee0d4c17485f522da0bdc3b9479580e611d42f0812e8c8b191434d81268ee7386c3adc6cb153d1c2644787088e8b) (ReplayFast.packedGroup 6 0x22fa17dc2fb0ce219dc79342fb9e3219ac78d41c585f60712420c1d91b6520de1e0808686430f1c01b859f083a0c82416cde3079e2fea414c3830e3d209e86b90e910a9208e8978f2a90032cfc40081e11b7d08ee01b823a886f10dc4714821807e37e486b481581be0612400c1e3167d1ffe4e5847313991fce4e689cb08da271a3f0c7210e311f4e27a8fb48f9b3a0c73a86731cf91efe3418daf0aa51ed641489a30cea26ca3d7c5b50d5d1e2e2eb83768efb167c1e788068ee3088c04f43258f5e42d2002c325000910462088004898b13140024015802a00123b6c9850009122e24580048c9f193c0024761927200123afd1a700091d1e44780048e83301400246258c4a001239ace2b00091c9668b80048c2b1854002417782ee00121a2c34500091c6e91580048e1b46e4002454b8a960012186c30d00091c1e90f80048b2b165400245918b22001223ec47d00091b5693b80048da7421400246cda18e001208ec11d00091a6e8f780048aaf155c00245b18b620012347cf51000918a63148004846b08d400241a7834e00120d6c1ad000908ce1198004845f08bc002423184620012112c2250009088e1118004834b06940024295852a0012149c29300090a1614280048c5f18bc002424184820012318c631000906be0d78004846f08dc0024291852200120ccc199000917de150868e8b7b14fc1a984fd22ca20542de85f70d92190a347c68f165a463c52692a713d11a3e0029189162519661508a328ca70a24513414d9f3e05321cbc61706ed005600a83968ca300544a6464f802a230a0ccc0150331034600a80d0819300540644643802a212a2f6c0150bd9060e00a8182838700540e14641802a1f4a301c0150c0517ce00a85f28b4f00542d34065802a0192055c015015507ce00a81f282e700540b94639802a2fda30ac0151869051600a8144829300540a445ff802a255a2fbc0150d99152e00a854a850f005414341a9802a06a22efc015258d165e00a897e8b2b00543864099802a02622c8c015108515fe00a916c8aa3005490344d5802a48f2259c0151909018600a8060823b005408e44af802a42e2253c0150c2910b600a8706816f005405b43b1802a1f821cec0150cb10e2e00a8fc8870b00543b84383802a3eaa1c0c0151ee50de600a8f4a86ef00542cb4027802a009a0a5c01502950886110800486e30d043118ad686ab0f042ff433f963a2c6c592846b16590cf692c89ca865312bc7014325802a49b42a5432384b203aa045c72101150bc60c8819506aa048417842f98dfa4582172c42d000908e611c800485073d04002427f837248b211fc015032641d2107d0e31741068627a8115066a4904098412784fe0012054c1a116f100961c48da10ab63c1200ec2830009005600a85950151005600e8015024e120c44a401d802a0a8409385910b2a15fc390865316d61bf438e832f110221ec831890d10e641b44334015824e009400e80150a764a1c391837102f21a6c0924083878e314a00ac895002a020c44489630542220479a880f179e22641078fc110f5083e59981268107049c1c083850a82423200ac2a1112a226411f8005002a12cc1c1801d010622143d584751022204c80789eb107e0be42a08f0d0c3a068c07c859b020240dc4d786c10f2a21cc43482fb034a13a416382e5041d0be644a8899110a1eac40889eb201e2224253896308ea0e0401083890f2a21a41808ea8847f00141c084fd0a06226444a80f9110a1eac23a8811201e27ac17c8889047e4a7c010838902021b043ca8f0310d21b948dc42f98a06221444c82a1112a1eac40889eb201e11d427e80f9002a007404180050a82166c0809037135e1e54439855710d10ac6130823c85430ac40024289a312001211ec23d000908fe44480f9112a414c442417b847e00120b2c96501d5055e2a0848d12da177c0a9409b8d9e234c166400b868e3f0a002c0051fbe002a002c00b0136001419f82f902f502ee2a891f68137055c04d855124ca02ea04dc157001602ec27a809b022a0ddc0b28361114e49fc54e41658016266446c82fb06a606fc222828882af0a84199899905420ccc46e88d9022a0cbc00580bb09ea47dc40889eb064613840d1816505120bdc0ab894f025a2a5c08087d3232e1b3c3658e1a85130bd449e82890e360a9c6574323864a2a5c19180bb129e2a940ab432591ba236417b87d30c920bac367924e85430cbc00582a11fa2002c93f800b0136282c45080bb09ea47dc195870910321b043e791f102ae06fc17d8289195e111486f82a70e350a8604d8971001649fc00580bb25462684197812120ee02b44d3846d05b20a840ab832b23e10a8609082cf1c8d026e4ff800b20462662005c00b0176152419e809b030a0a8416dc4f523ee20444f591792115026e1508117017613d48fb881113d604c416d910906ae489c14081270016098c3f9882720ee1394273809b00d2135480342db867a0014150800b0176418c4cc42a1932e002e19e800b05422a2416d92a713f90b6e002874301750a86191800b067a02ec79a8813107e0b6c546800501760a8480a928310460d0216dc0bb23f605d493a89fc85431bf40a188d504ea4054155834d25060d0419288a704b60e7a005c33d000a02ec27a8543022e0e2c79a902b101a204440c80691eaa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7432782510df62d1c456838a800b14ec00282410e4614040cf8169057e1bc20b4c19f0b7e1c8c01182870dbe14042ae80050a9e006c36886cb02d20ddc3c185cd0b9e22ec2908f7f038e097422f8364838f001411e41698b0618e41cb823c800b00143918501003611ec4ad4005841e08dc00287230a02438c0cf83130d5a193a002c20f046e08540e387230a0208642ae92870a9e008c00d86f1085a080c250842f04be0c6430185d10be242440b4854f01121c8c39782630652193c011842d0a9e00144c4426381123934600898a8407008c21685010e461bc42bf8202841f067c10782c3232d083e011820f0a021c8c378819f0c9e1e0c305838a8433006c28b85390c9d083e15f819e838f1c8c0e38501004612d4107420384be193a0cfc7231e7a067c180820304c64b2c14685170e4614042ae86fd0a3a086413192cb00360b844ad85e908f64244089829c85c302241af42198406098c9658219051b006c39187190c9e21b41f3825f0471086639787230a02145c2ae92870a4a148428e83030406098c965802300360bb4197833b12b610d42f4847b0a6e424408981691b2e0404170828c800b0d4c379801b0656001410c87bb06810cee1018241033e0af48cb42ed8e3a0a1c33186cd0941080e131819f25961c8c280820305da438c19d849f0a2e4a1c044836b1c9a0ff219dd2cb033e080c39182ed0a02438c131849f0dfa022419d835f86be0ff21b2c44309410cee13a918d0e464b2c00d8501093e145c2ae826305da438c2d985210886128433180050e390be608b811512e50bb60cf92cb0406098c011801b0e46140414390c9065e0d941288783169e173c1ab85170a4a191c5a3855d022612840d18d9702020a3414e82e181f213c4096876b1eaa20c4002429d938226dc4c4859113750a364da8e4d139a262c094876b1eaa456451485911459098e96580230e4615fc24f801b259617d42f780230e460a1c31c825f033e140475e895b04720acc6fa4023898e1c8c2808fdd0e5e21f417c87230a023f74431918f10ed006e3918501090614ec2b0929523ae098c00d858900460efc17286950d4e412438e84c90c8e0b8409242638e464a543be85971f8e1ab4965400586ae0d4c10c87230a0225cc4c1853b0906123c8eb897d12f6258c4bc811707120014344896e84330cac391918f12e6126c75087c90f960c045e789eb12de3f0438a897b1d7a25e20a2c68f028905c60888d968293049c42d410b8a3e15b41bc40bd829221c405e810b02be152492988790676061416d4149817a042c27a84ab06fe14bc8fb880d20d60862085c2a110fe0a744458865017a0df41bf9265101a3fbc085889708da1134227863f015a3184146887920c621c2085c2a110fe02f4932881113d6203c5e785eb101a3fbc27a852f053a222c432885d06f60df41bf8263015a40fc2278b39110e11844418aeb0d8242d47dc80f910f20e540b8839b0226042c0a44263854221fc05e886504c621e4831840710e10a76140886482f3069440e40bd912614ec05e886502f24a1a05ec2a110fe224c39180bd231e21e210ccfdf10f1027e28f851b013e13e201cc38f043200e41f582ed0586234a01cc1a5043216943048039096214440c784b50c2a10d422d84e309ba0a741fd45a58432137448c82ed05861bba176c21909620bb222dc219009212c428885c1031e147c25b84e309ba1fc422d822f12320f942d2824f049a186c92f85868b4b147c2d2825524be13e22d2c4e30b491a06289815889cb2594077445b8962144428d84e30a2613743f88440871f086425885110a3e0af46cb42ed8a22147c6cb429d924a174445f421987820bcc15e8219171a116c5a5421985e60ae415e84e5071e2d84176821904ae00e210cc4e505e60af415c838f05da0b3c0d282c3008a063c10a8b8b17262e3c5c486bb061622bc14e89250e7e2e443ce8218871f1a041c780388d030bcc15e8233171d0e3e1c781a505e60b0c15e8045031e138c27284dd042a08f44618b4b171a024c01b88af124a2ad45c8868116a122be27184dd07f20fcc457805922e9230e46188d389ba1bba461c215047a249445f82150a3e144c137819702b122fe5a58b8316d22d045c8809303ae0c6a1c7c2f3046a08bc01c82bd078222fc5c6838f169522fe17982bd171d16962eb861a871f1694211838e915f147c28d84b700f2036c04f8026914f016442a48a18212259244cc1cb0bad225607d8026911f01140a944f989ca138c25b84f880cf137c27080669113054c860803f06f1221635386990481205e23290348fcb13d4528926482bb02740ae82388efb1c8429d850111be165c378464f8e461c5a27ec4f3102d132e27e84ca8027004c32741c58be207123b6c0310ef9118e2318b588e2b045c805465d852a1db2208c03d24110e5e0c9839685ff0c0417f40cb819610422c8c46b0fc901960c88064828b04840a240058bf61c5432e83010d9630ac00285909103152c142819890f7145c5b9485b834a0902393c307061638f227cc067004d123e247872709fe13e442d8f7f10e718bc21f486994d20cac53a48678302295242dc62f050a09021fecc4d18ea1c0c638423f80aa08fa00ccf3f00320ff242ac10d0212009a3d7c5bb0f5d130e02884c324510e5e2e6839690970984078484380a6) (ReplayFast.packedGroup 6 0x334431f8ed70896037462381b51dba26441908ecf01ea3a7200cc019131d03d6021803b0402006414289e281bb34ac668808f1dae03740e980b481bb34ac46580b584863822052c22f1c4902160c580848077007401d4085814a1d5c3a987391ede15d2029c2b31d1500ee12080dd1a5639640bf8e090312014c04281d703b2311c74e8edd00820afc15e85b519a2023c01d8ecf07d6132c873408581ba34ac0298e5901ea3b9488b878d0f263ef43a78763035219c476b829f188e3b5c06e8d2b010a3344075808f00564a647cd80b50782111c3c7849c8353037469580f51dca172c8798e5882ff03746958e59010a3344047817f07c20eec0d48a7f106a3b74186802b079e3b3c7c1841521ed0eee0bf83e10352037407a8fb1078233446958ee5010a2a142258ed7053e0eea1f0ccd101ba34ac72c80f51dca0214338847b1dae07ac41a83c107de0eee20f8c4682ff03d40bf847b036b06d4774417f839e3964042817f106a3b740f1830d8826311a0bfc23d04ae3b1c07a8e5901ba3ec40bf8ee9053e311c0f182b19dba06d63718e9c82ff08f407a8ee501ba34ac0428ed701e2112c0bf8b2704421fbc5868333148d06a60f38e9c81eb03d41fe8e0881eb363c06e8d2b1cb2014c0d480e5048208f462381d701ea1d247cf81b504be3b1c1688e8b05663a7207ac0f50352090466880e5188e00ac72c81d701ba34ac042847707820f9c0fe8e9c835303d42e6823901ba02145cb80ef048208f4020810f0b6a185c1e0807907c20fc41f5839707161adc2748561044606a42539092854b0b0c15c8df483b739642b38edc81eb363c76e80f5188e396406e8d2b12163e7c3d181d901ca239c76b40f59cb20374695890b0f261d3c3c68fbd03b23344120802b011e4a644b383c11d9e1e3c7c140dd861a363c06b8c4719a200ac06e823d1dae396407a8ecf07920a9207acd8f01ae311c668802b01ba08f472c80f507820ac477281db0b2d0ac606e82b081eb037411e80f501ba363c11e82411f06105466880d7188e3b5c72c85970ce200ac0eb859c854b09641308e091dca076e0eb84c281eb098477240858b0209d404280f50776076a042c2a51d9e03d462385e71dd23b7435486911cb23b940428d2b061b037c6c742a581ea076c18682a51dba180c1ddc3bb04790c3618684991dd23e0c32742a58bb2076c1528d2b04ce213a152c0f5015a492a07ac28501ea0a7e0728d8e81eb163c0ed8191061a3b5c35785d121ba44f476782cf19a2090411e841d006e01043d7825704b208941bb85b1054a34ac35b80f5053e3a2a2c7c1db07fb096c11e41db861a38240ed8c4707fa3b3c86e82851dba39640ec85c90cca43cc2e743fd9c12076c62385bf0b1e3b740ed8c471cb2176c69580d701b60ff411e45db8b3e199438045bf8c36179c18685bf19a100ee1bd82b3057a11647458d5701ee00ec8d245bf9dae0e1c20e8e9d057e1164787816e8b3b43dc13e800724061e9a22cc2bf057a176c77341db88b2075c0ed8e590c063b7222cc30d0b3a11641e085bf1d9e3e0c3238edd07a23b5c774864f8d520902323c30d1f06186e77486a5048116fe332876d07923b742f38ed68b3b00ac668445980a2199403a8751101616fc76e8459100e37642ce8ee7057e3a722dfc5bf0c071a9477445bf9cb2130c2df45e78d463ba22e7cd2b01ae363a2dfcee50d163ba22c7c0e31b1d0c3618687410b7e163c76e817121cd163e14a8e59047a124c33285d90d5e0984695909d0b1d16fe14a8e59047a124c7748c4720f648c42d286650d1609647728e091f2a48a22d2c1d70b2f0964704458f84b638222c4c61106ed160e57e921515ed16061428e588ac3355c77384571d9d157657d8b2915b6494c517436b90020daa2a7c293042511e602884788a73024c8a44537811e12ae01a8822858f0bdc1c582a7058d0dce72a83731cb50bd62c0858f0c6608e208ec2f506a60ba408e449f9e0e19d478241d183a2377a05bd185016d020e0418c511dde0f3c77940838106313c1e88ef081070f24041449b893619dc496449b9daa19d472a447b9cb23b743378ee488b707340b0444d9a3e346425d8cf4885b344468a84bb19e50ff642586ae877f1b24947436593b20d9433a866b1ded0d961b28ef48777096407741d19c1a0744730439b914610745ba8eac872b13d4942438f89c612d43c5437f95aa008456b437d98621c4c616436b9872441c5f8432384860c8a1b2c66f1df50d7e1af86730cda37c21afcde90cce37aa19dc08f04750ca67228e49079e306218cc2490e3d0bee189871685df0bec7428e870cd239da176c007229d0b8600e81648473063c0c98238853b07a489d428d93960a744e2887d034603e414682e113862bac36586cf232e2dac82442e1935600842f386c10e8a262a14ec29d0f66061214ec721218214947e3428d8e42040482989c315d60b0461b428786021c32131cf531f95034606883bb004d08660c287211b25083e17b82ee84070d348d941c7a32e3e2a0cfc6f105821ba20b4c24702f5008e124817a800b067c3688723000a067c0118169038e0e2c10182c1232e127a101c723252a14042a7819f0d82006c37888bb0b9e1e0c25086470a4a365c089810101f214cc3cc41c78df6127a0b4c723252a1404002854f033e008c00d847b0cc6)) (q (ReplayFast.packedGroup 6 0x404c486880d101e20441978f5520d6403c4f583b1003a058c1ff8341015a076c56a862d0f2a2b6492b837e83b70a842f5850321ea2b645b38ad71fb6241c246924307d6406a0e9c52f24ca1d0c437885f101a2064409810100d201cc7aa87cf107e465c5648503036a0cbc3f0871f003a43d41a0865b0cbe2b3413b91f10be611b41a58e4e836b13d408a81d282af05fc0d180dd02ae49d445b84f5022a21bc42f810100e606d20e9d15d02ce09d413b80ad23920d020dac069217e49d40da8341037b09dc8ae832f0d3506d68cb919902861b543698221035a1444193835905520aec57284d50d3a354a0abc2a1034605fc93a88b702ae037456d81890c3a1b520c4c2a109ea404c40889eb201e203c2f587e924ea2b5c47e8901022a062456a837f00e61f9c08f838908de1b0c36283db02060f5421285dd075e10120c4c2a109ea404c409883f101e2f3c3f4880d24ea2b5c47e89010606465408090bf0a2a062456c8465102e12ec2838705015f0cb428587c1015e02c408241898a061204470905f01ae18fc2b585d90bf22bb41a0417f8542001456e918f238d055e8df82a1000a057c0ab8a0f05422b741508adb0a6606220abc00502be03740bf81b5142e285429984f524ca01cc407881116b628442f589eb02ae284c0a98c8d0202130409684bf0d82044c20e90e507da36020dac1b50a6601a408a815302021e64360882b230a042417041b595de06a62978189a2f221ba0bfc00502be05fc0c48aef031b14bc42f418982be00140c4817e831701e442a41898a6600140af80dd022a13c45f38b5b1af604c419589eb1022054c932810120ce2b446a291fb0d822ba431b8ae70a064064377417f942e14bc8bc822c82bf0c240af91991056068c31081010d82241444685eb101e49940b4c4c71211057e0ba80f5a13603d401f80c1004503d60ba862481bb03740028a6481bb0a241508a6301aa27b453089df121902de0ba80b681ab4a9c4c340c39cc230741e78e5e816b3aa47588423114502962bd92b481131f3478886751e2d020653389f114f60cfc3e940538282497a026c5a103aa3e0201dd2471b2d00060028000804713140f940018542363c0008ee5004600ec02680531aae166c29f8e9d01f2144476784bb057e3b9a029c2bd1d3901360008ee5082a014c1e0808919a2000c3ab8f610e761d34040804d1bb2029462382e3099a34ac1338e08814b00ec0f28e090b923c0401d81f11d39020620a8cd100061d4c3ae808900760614668803b02be029472c824103c607640408c46814b0004772824904aa093c7128d2b1c12024c315408985623ba2029cee900023b9401d854100a6496c0d9802380460902029c6930d220904439848902e23dfa026c0352071006601a91cb0005000600c8001014a3822000c0b50112311c0208019007600040fb91ac800333440298ed7009a3964338827d0f4e1e9439d8fbd2226000400380a0811333440298ed7009a02d401580c31c12022472c8671098616741e083c9082a3e0c7674089816a08bc0448e2481870064052c0a5049a3962052c01904ea029200cccd100a63b5c02680b50c7e00ec695808f0896210c7048019188e013c9548e25045e3964338827d155a202200cc18f008207a400c405380a63a72052c2590479014e0298c47014a396405a863f018607f40f3847b1c1248a47cf87a303b5030e6c784611f36013401d82a11316363c0298c47014a3964230863f132606140af813d09ea154c40c87cf06ba0cbc06182cf0ede035470492290f221f0c928833881ab0b7412c88051c2e2622061c98b130e0cc4630898880a7013405a8cd1018638242e58e9d01aa34ac88a808f0f1a3ef402940d5807601540f840c3816a01040528e59009a18fc01d81e9234215c41e083e51dba11ec767859f0185029605a822f016a389405281f51d3902963038cd10126086c3cd879f0e761d640528c4701ba1e3c6c7803b1dd20294623860719a2024c10d87a10f8a156c35480d509463b7422385c50c990376026803b000200cc01b91131aae3b3c70483e513cd014e02980b4814b181c668809304361e7c3ac80891c12093440d8d2a8113013418d809319a101360268d8e80a702840018037082a43ec767404d80a634ac02680b519a208bc71280a501123b5a052cf5f0f3e1d64047844b014200049544089839e00ec02680a500a634ac05a822f1c4a3d7c3cd87d719a202242bb83c107ca3b747678e9d006e167c22c8390814b013405a80a500a634ac6238cd11ebe1e7c3ac881a809b013474e408183ca3822026c0b501ba311c02080531a5633440e7803b057a0acc6ab8e8b01ee063401980bd011e3f2c3ab8739009a020206ece59047a02d40f181d71dba38242da85d104ae02d40c7863f044a2d241bb405381ea311c0298e590b4a08f2029c0f51d3a02d4623824d1c12014406e8cd1048e09447128ec70c0e024c10d879b0e7606f4168805281eb02d40e7803b008246b206ec5cb01b902d605a8169048103761268e08816b34ac6ec8cd1048205ec06e80b501ea311c353804f006a023c01d82431c12074c4219117088e1e4c3a780750782128420a80a681eb090405a803b07de081404440b582f609046ec8edd01ea075405a40f582f609041218dd91dba16846688035061e382206ec1931a56) (ReplayFast.packedGroup 6 0x1cdc284835c88a313fc0a243ed87da0c32225c26104aa08da20fc5ad0955101e18b83a681a7123c1728241080e17e40d9803b226a48440694407847a0904172848f080e098439a81b3007644d4069c0450212034c0c2440784c219720aac50d0a0a055479c44058e5214e21cdceb91dbe0acc15e82bf1d2a357c791830b18ce1cfc3ce881f19cd0cf61f58f43067902d61cd80b485430a842c143fd85421572040c2a101010a36150828c84330a8410c43f1854220521f6c2a10ffd0fae15087f2867b0a8419e433f85420cfa1f0c2a10d550f561508f32877b0a844a843bb8542233a1d8c2a111990ebe150894a87230a8453d437f854221f20c2c2a103090dc61508a2a86b30a8456b434785422c8a19cc2a116410cb6150893e86430a844d5431b854226d2187c2a113950c3615089c485c70a844bb42e18542273216ec2a1164d0b6e1508a7685b30a8457c42d1854228b2158c2a1138d0aa61508b2485470a8457d429f85422ca214ac2a114f909f615089f0848f0a8453c42438542299a113c2a11229084e150891084230a8457b420b85422bf2102c2a1122508061508a3083ef0a8450741f5854228ba0f9c2a1143507c61508b2a83cf0a8457f41e585422b720edd2491e39074e25880391efd071e1c58dd2837b0fdc0a241b58a46146424585230a32110c2208f7f0d521d1a0bfd05f028905f60d2821282d3158c34e831c82bf08f411b81578b7618ca0a2c1450f6605f41448a1d028a05a419581570906057c27a90630e12284436085ec828b05140be8a3d254e05144eb417d82fa05140b48289231e2c120bec00502be170c8ca4145851205140be8a1d254e26dc0a2c17f028a418c0b44145828a05f450892a7028a26b20bec17f028a06d40b4874302f906d60bf8169066a051c13b8289054205a40d08069066a1f64080814704ea49a44348189860206943928211059a08942f9417f800a057a0bec289159105d63118000828b05a40ba8005028a055c0bf817d02ea00140a2816902ae057c59e8a35218214948fa417d854205d40b48005028a055c0af84f5030a05f40bfcb33143905f60b4815706562cf49288a350c3a11520bac00502be0bdc8ca8101232e1d6c70d81af105d05ce19987d2828b101c0568a5b20460b3c0b4815f0cca4a8c0b9814505b205f48f8817482fb101c09e883b204626dc195816882eb0a840c2898d08a626b20b9c15f116a4a8c0a2416b858e0dda0b4c17302d61dd40b44173854205a40b5813d000a057c29f85410fba2c540b981450b46466c4068fef02ea18fc62c845082eb05a428b83570e3d05ce140816882d70a840b48175138505a615089c3054228a40b4828915e905a6150800502be068c58c8f35101a3d5408a893b0276243492986f702c60cbc56a80ad01fe00740b4816b0e3e16c428b852524c505ae15081a3163200140af893b0cc61c3c32f81450eb606642a68615162905a617b87190e3a191437c865f257e06620b2c5fb060206942a7415f82be0a8458d8165231e28ea0b2d2a713a9002e15182f7068e002c75581c7044e21520abc165028a05a451e846d02ae28440d18fdf14722874435832b0dee203c40c8bcf0f9e497430e89790e0e27ca0b4c52f02ae2844932880f179e49c450e8b7d0bd9055e4bc8169030228ec831815682d30b6c0b2c0051475057e1448b0282af0a2450e4145828a001459a4145828a2c040ab8a37204a27420a2c2a1162e0cac0ab8a370346211c831870915c61b0417b814482af0a2458082a10e862c5a0a3c11909ea457205bc6970d3202da096cc4108462eca07ac38b0dd503061de88988177088c11b40b79da631341e48eda813304f40b940898416096c11b402581ba055c01281a3000a026405b834101120d048ca810109ea04540a990bf037a0a8493a852f15b60dc40c44089854214bc7e7880d1eaa217c0398069232a040408a919701122b6c56a8ac70dee04ec0b180ad21ea00747ed8ad90a9a2b5a044c52f1f9e204c41f88190f9e217c03984f5022a463c13b91f11592457419790f5003a1c6438f8acd0dc61b7431f846d015219fc565861d0e06123404440b781ba055c0128005013214bc7e7880d1eaa217c0398069232a040408a80b7052a465c05d918f159206d419787e081770a8456a8ac7093204ec81e40b782ae00940028099232a040485f86d304420acc43d409985422b748c7815f15a100960ab80dd0132009405b8f31142d02de0ba817d230a242405b402583460d0401281750175009650a8a171e9e219c0c08f3d208628448c88a130dc6178401240bb82d203d204cc1570132037205bc16b01820a143fb87ef02ca126486b8152813313d40d180bb068204b418488b72026204440c89eb0f9e05fc0ba827723e20d8484d832b065e02dc04c88f8825b0a841a08a0f142a499413b88191fce1f3c1958361141a0cbc36982b30add02ee27a81a301760c2445b9013102227ac0ba918502d6426c14a810102120b940968147004d05fe150816b02ea23fc84d810110aa04b40a3c113028d02ee27a80bb141a057e3698221057a0acc43d90be81770a8450780bb065e022a0abc2a101ba057c0028157141e285c93288190f9e0a24506832b23e23a84390834082af0a840d180dd02fe055c0e98adb05422b1c09d86f7095214bc47f84f5022a))) (q (q (ReplayFast.packedGroup 6 0x9aa0b9c5f713f60a540b98a7285f7062c05f848d092603d403080df013e0a3c0c7854102b610dc022823302121c3c388899c813f063c2a084dd0a3e056c02282bd058608cc04f92730ddd070e12b81c285f30f3c62a4061851e062c0c790c10046223c09f806081eb03d4147c0bf01d225b42468541046a110c8df8f7e83972f4c69a83cf1a7d03d60c580bf091a063c2a081ad034a06bc01180df05f603d4832844300761254187840b05860ae415e86bf0dda1bac1bb85d100cd03d60c580bf0926069401180df091a06b40c785410c5208cc029830f0636465c17c828f00ce072c30a80f507160a5a17cc5e90ba20be218dc2c3057a1bb437580670ba217a2187c85507010bee21a8f7f0222465c11e81af05f502fe05f843f0bca01140c5818f046a228407742e39cce0f3c73740bf8a8202fc244815b0092062c0c78109003a139205fc4310092074c0c5818f0a8208d407780bf0a0601741c0837905860af421c857f0ddd02fe0c580ef0092063c2a0904f022202fc1c0418b831e1504020818b0a4612bc1bc807900b6015c17185bb0d42008c20390d8861b3b6c7058d2d1cba3b8c33c909c85c7063c0c584af0912039c07280228317062c2a0815901ca056c020818f02120b8c03c807f004e2134206860911a10b8e2a0815b0222062c0ac80e51efe08cc21f418b8a82056c0ac80d701ca038c0208867047a497c0c5841302220ae415e860520a218bc290832705c6279475042e3857a0b8a17cc3e704dd0b8e171833f06562c2a171c9e51d69062e0c7818a85c30fe40a2428d970e2e544928671173108fe76d86711dd505a65f48d8d079e3622087cc1b02d2395a078ce23079e387a052c1810179021e12085b70279008e0a98281007e0b94084802312ca46b2011c0bd047e361c052828102a600fc172808706f201e402d805700b2050c09a8023047e25b408584eb0dc203c4269904702a60a0403480050202043c19783530102009414689f920c627ba146c1191e7208663bc89eb0255043e11f80051ae2083c040827d04860cdc01240f185ca054c140803f010e0294002810b0db61b841bc807900b601640788111087625b415c8f7f035e1afc087849d226a360c30a410f873a117a052c72102a608fc078828d010e0a0401f82e506f2043c12088850d0e184406080f4810f0a040a980f1010e208402d8059047e0b9414680a5021e090444286870c22175c07a410f82a608fc21d82e505860ae437586bf070902963908087a18203c40a9823f050200fc002896d05c2021c37784df0a060862043c3ef014a021c24e90c500b6117c08782408047054c140803f05ca008a170c6cf058604f2160c0f1017908fe0a982bd046e0a0401f8109047e0b84160811105c602f4170828102a600fc17280790dca209c085868085e309f48ca839085c7340464980bd00f235ac8a385990b5616b41d38f0a85c3054c15e823705ca088c42a42cf817e02f213fc109021a09fa158c87b1eed0a9e12e823681e703cc05e428d847a08dc34e8699082d0a0608d82e5017a03ac0a980b910a909fe4b280bc8237046c05e4219a08e1272075c0eb017906a619180bc830b17240ea90ac82d30f3c72940b7816e05a20bbcc491da20f3c76f414987ee0c740a240f98932051206aced1083a334a067c3cf0289031e6cb81a5128d02f614480d5018e02f44b98149019d02f607c8185019e02f4002918f137e06844b140f992c6031c0678185066a00140a1830301aa0be405e81a101f21b040bb8452830b0a2406780c712ea418c002898081f3031c07c901f0ae6061209ec241236208da090c32b24a103e606781210656035409e80f90242033c19580bd034200148f541a1866a13c42a388c11e6a051c93787e5034204e440687b91eaa0b5413f4177819e0cac8f5413d851226a2090c0f901aa033c090813d051205268c789a8827b13c408a8533019e0cd49348b1f0e6e470c08081350c46365c00289da8243033c063812124d2001410c85f6824303540638341000a086206ac00501a9005617b882b0d1e374c0908387257212fc2f78101002a0a9c164412192b210fc426843d0eb61854253851b21210356063818501aa0014067812106563f7c4df412185ee35ea06ac1a9019e3f7c17b80c712ea0cac6bd40cf800a031c0c280c705c600140d4830e819b1b0432040c98dea1b0c0d840c7818e0b3c06684c7051a032406a83ed019d035609e8d96819f0334263830f034603e4435880f0fd2033c144831a819f033406382cf098e0a34170830d0c460c3c08b80c9019e068c07c852f0dee06c425d881705020ac2067c4c7061e13d414682e1027a365c1868a53019d032616781a302020dfc263828d021a04240648117061e03e4435881113d60d0a064c3ed07d6032419e40cd800a031c066817701aa26fc31d832b0662040452c40d58e6226fc1988731027a1ecc19585f70c3242646cb89da819b0a24063811709ea499440889eb02621f940809063027a02f443a87b313820a041ab89bb034603e48cb871f0c7e365c4dc929b07a602a43fd808f04ee4872063c4c702ee031c4d889a9034603e406687b306810336190832b09e2494430e8f3510321f3c8f8814901a9031e1a8813d0ede0bc406680c7024221541078267232e2f521d9c3b30289116680e814488a7) (ReplayFast.packedGroup 6 0xb8e240814480fb01f40a242df8bf2051203fc07f02890b5e2f7814485ab17d40a242af87be0512123c3ef028908e61f4814480f301e40a241c3876e05120ccc3b5028906062818144823b08e40cc40cd85d2190a038c1910385007600285f700e20d040129265101a3d547e98fdf05ee24dc8ca8101232e1d6c00e832f0e3e196c32f85510be606bc166401d80e20d0401280bd24ca20347aa8fd31fbe465408091970eb624dc17b8353003a0474801865f0aa229cc32d81990be606bc2d78fe1012d01c600285f7004a1f4403880cd0a7e03be19a87e510a6295a066c289162101c60388145017a1f442978119066a13b479a8f4702aa4574406880f102209d47aa87e913d648b409881a1015a01a41bd8fdb01de0c944b084610fd501c605e87d10a5e046419a84f302aa45748fb908104ea203440788111eaa1edc3f489eb1ed248b416a89af026204d409b8139015a013c080806900e2365c0ad80ef0a7e118406681a106f625843f58324819b041c4b48766804b009400285f6804b1964012834120c6194a040d26509ea045c8144025817a00947a785f705ae13d40664025817a0b5c0a281810bee00941238b9516ba03945a18073010227ea0c0c0bd0a7606044338a4323be10ec08091772006291c8df863f0fea292a012c145004a0a2432c8a43028a091c27991f7102227ac2a4852f017a22f4190861d0e0e27ec18e900b11ca08b40898389020216f4525402589e619648fb88190f9e20347f780bd05ae009415783210c3a090413a8362855f150437e814306920e94293863f241a291a123c4f30cb247dc4078bcf017a0b5c45e846f08d2290c52384551b3618742dc83210a0e0abc12340cd9fbe289c066870885af19641958fdf144d0a461dc8660851f0404437408185ee06944a18291010208220eccc4517660764118823318362fcc07e866f09a107666228029051e303c5d982d7046a300c60d81d90ec90b5e6078bb3012600a45a182d7046a306c16f869f18890b7e0d292730ba2140c36c864103990b5e11e82d3803a02f2147cc0f0c0e2ecc0498bf3006a0b5c7d188250b56311436c8c4a848f0e741a4423b8bfa05120e8c145092e02f20dfc49b000106ce12c818b81de02f20b9cc13078e0f44608416b9c6a38c41e48c14824b0fdc0a2812502d60b8c610416b878e0f4460f412587ee05147378c23079239a2084cf2118e20f3c78340cf87ee033a07bc1bf024e069407a8595038a0b1a07ac225046d03c664e8c771216325205fc4f10f2e12fa059c6850bbd025e0e888411391020e6368b651bdd02062e88191046e090430885af02d500e6271803922d5018e0a1832680c3020c0de402b8a562ee2012c541031e02fc246802b0366419401d8443092a06b40d782c30572042420586bf06ee161c07a8867017e124c015848d034a06cc24a803b05860ae435f818f0a82419415e8101051e01849238171035e06b411e80df028a11840c5830909f2018c48783970156044c38f8025065e020404b80b121c217dc05982771ff22e1460c8df31c8a38ec5c087c705a60f341e240b384160ff4100813b09e21f52058c81113d61c5204bc02b0da9020605f84930056219c0d2848d036600ec1618495051e06bc15c86bf047a0af403183970e3e0cbc080847f08c20c2436a814502e60204033809f09ee1f648f68a7080cf000474f866b1c81018e01580bf00c2037c0c5818f0a82419401d82c310aa00ce03386ee80630cc419b827c805702fc21a85bb034a018406f828f01ea124c23f848d08c2062c0c788670612105417d8135028604fc0a78233063649cc015803100c6025c6088bcd176e2f7c001803305be1d4c62e8f6f0e26421c1838c4e812f025c058862717522e9c8438bb10f361b743eb87ad177d025e04b80b1978e2eb45eb808f0476305c36e8c0c812f0c1c1858085176a2eec5d38713012e1a7c5de4085806e0b7c049837d0576021411d8be30e262f72042cc730e26315a031c145082a2ecc6078c4117962f6c3148003006e0b7c049875302ee3dbc2e987130476421c1bb8c4b0d7a0c42018c02b24e6051420a806301e202141e780311aaa333c16f809302ee08ec20287131dc20aec4a440859d9a349c66581e3009e025c00184050ea61d643ae87a90166175413c4063828a00ac939854100c64594042807307220cac5384085828a438440680731eaa02141ad8f69013d01960d68064813f0cac4f740859eaa0514279808105e2090c12383bb04fa0b6c1d8802d060e12a41928337022a058c36180b11b32040c6558e31011e171c36b873c80c70514939809f0a8210541e79165010a1b6c36e8fad00c604941738e1d198a3a941838404810b0f3c0428e39195a353419d8d12810b00c41e78085190e33a425d87ad0fb601cc3d48279150e27dc3a18a6e810b000c16f80930eae1d4c3eb8f6f0736085c10d8713060e15a477c8d5b09760e4a015d273028a043c191809f0a82105419e833f1c2632cc68c8d4f012600ac027808501ee38fc1598328867f0f3c73e8e15196e178c6a8433d831e1b6c7d68063035a0e02191c415183e2ebc6058bc917b2023c00187570ea61f5c7b787ad1ebe309c61282bb0e261c9c10b43218242289a18dc23300c202fc06f828f01ea0c6c389826e863b01cc0b9431b8466018405f80df051e)) (q (ReplayFast.packedGroup 6 0x14ec28080a50abe038414040af863207cc08a81a3054613c42548213044e02bc1428533003600347e7880d101e20447f787e90bd6403c4f580c903160d2419e80f904220b641d688491b3214c43f390530712159427e85c50d721b14081861f0649032610280af050a068c15181670a660c640f9801b001a3f3c4068fef1eaa045405683f1018a03240b182d90a8214343bd82a1089e060416f83ab0289059e075827f02a503b61678854815f068c15180ed05b2001400680af063207cc2958fcf101a3fbc7aa8115040a068410882d3031602b40648167214a145c7a441a183460a8c002800d015e0c640f9852b1f9e20347aa8115040a15040cfc0c903130b4c0c540c9815a02e4167816310aa0db2057c1a3054603b416c8005063207cc006852b1f9e2044807801d015e0844173862d04860a3c0c440af83460a8c002831903e600342958fcf101e2f3c3f4880d05b200742368213044e0f4c0cf862301920c9422b81b1015e141a0cfc00d03460a8c295886e81db007406281a305460b4c0c580ed06620b8c108800d0042414c3d581011022062480789eb0f2a090a0b2c165003905f6093817c830703e40de415581f2007208dc2d30235051e0e184e882870034016c02d0b861f92065c285003901ae0d281c5046e090430882c70a9500360658a71041601ac006827724fe0072006c00d00d60c64512811505a6068c587853305ee29c44988c1900e606040a186ef05aa0b5c1c1877282870bdc36086cf0d961e6408091971c350036035813704160c645128115126201a407180d701ca068c17b8b0f1ca213c43908375065e04e4006810d008220e42d38086827303fc32885b10282088c32d925f02bd034e0cc8310817f0a14317834901a621cc35a90e7031501ae538831904162b440358a25022a24c4940872103461be48cb8b0f070a0404299819f030201cc31b80bf16120e1c1a48872826f0b4c01140cb8416032c568806b1262060a077c0e51099032e49880f6810300fc03b802680d7020419a806b014a45e4052853b01961f5409a8d7e819713ac27b806f83a2157a035c01d005a020419a893103462c3c278806b02023fc44f587cb06c23fe413a8a71034a0c0405d885500ee1cca035c01d005a020408b833503462c3c29984f1125e24cc06581350a1a143c09b81391b2e2c2431182d301a229c47fc82770f921f2c1ba87e9179e27ac037806b0e0a422c39c84bb0eae028421540d1834a0bfc09e40cb822e3ce47ba877904ee27ac538813100d20622040c02d0632289429d80a5003a054c4b681010102287c3119043066207445108463237e288a040c3430c7a157c220843d08a218c40238320805b045c00e906306321f94040802d020201a42a08d9701de22a416980ed1442032c2c881c681970b9c0c585e5059e0ba41bc402d8632418c27a854324ca1f94040880d1eaa00b448f891b143e0cd40a38a5701de059c09c853f037205ba016c01d05a60b943118473010201a43f281010632418c0a181a1018a032c331818b05c601cc016853f01de056c4f78523027e4a3c06881a7010d00b6040807324ca203c3f480690fca040429784f5005a0e242128155038f06244f7402da4ca203c3f4852f09ea24ac511802d02aa10a20d0d265101e1fa4297831909ea2884491815501de0684214853f0059050e00e862308e61f94080919724ca204c41f88190f9e203c5e787e9010201a418c906325360c941bd838722ce00b425d81a12316062404f8ff904ee0cbc797867e805b49944068f5501021f94016892714460cd452b8167026e04e4027826281db0cfc062818a804b05148c08308803b0c6400285f7003a14bc01284f5022a3f3c40889eb01da0d047ef82f703ce2434197814309c20604222921305d60a5406680730d9e04ac08081af1fc1050e0128115000a17dc00e852f1f9e20347aa81a303e203b41a08fdf03ce04ec0b180ad095241ac1ff8811201e0ebc0a182dd0cc647d41488a8b08be1bec19f82e30756071c1a385d909f9050e00e8005004a17dc2978fcf01da0d0417b881113d6045427a83af028604ac080919701361d6c2a84143803a001401285f70a5e3f3c40785eb034607c407683411fbe079c37b84a9027620342a2834709ea41ac0a182e7022a3d540b1844900d2155c18e41438a8214bc00ad2430d820052076c005004a17dc00e852f1f9e20444f583af24a6079c37e8143069a2d3c941820304520aac12d856f071609141cf82950e2a060416a885f0dde01a41598160817b03b405e42e785ce02f2171c2e3017901f603e80bc81f303e405e407f80fe02f203cc07901790d2624980bc8687124405e433f88fe02f219ec48701790cc624280bc81bf037c05e40e981d202f2070c0e10179038e07180bc81b7036c05e40e581ca02f2073c0e7017901ee03d80bc818b031405e407780ee02f205cc0b90179035e06b80bc81b3036405e4319a54e02f2069c62f01a5031e7eb80c68073146c01c4189824e0622122c2450631027e04f827c828f0cd40a341b58c5e06d2194c1d708f10b1e2c982c6864f176440040cd86a60332015c4ed00550c9629688168297489c0a5432387820e82190c3c1074d0c6e1e083a2828b0fec0a2431187e60512184c3f502890bee1f1814485e30f940a242e987320512173c48d0289) (ReplayFast.packedGroup 6 0x19bc8fe40b5815a02f2037c22f046635dc0798da7004607fc03740af846607fc00d406f8cee28fa036cd6f061635e2035c56d106d00b67ef800c8057073c01140218656003200dc7b50d5e007200ac31f0019004e0068015069e414c0098a1305ee155c00d89f48027005401587b10d823cd440889eb101e17ac2778013025201cc1e4810d005a0c04010402d869e3cd440c87cf01ba027c17b8fe706ba35ec74c8275065e037c1a4813880431a3c2a081a5024e155c0108903058a08dc10481ed249a15640e040218aae031a00ac1010026040479a880f0bd620440068153002a0bdc2ab801b113a226c4fa846f0712207447281f91d52037c036401b80e60cac61940159e6a20444f5900f09de0054039894f0e2a135c14c8a12802b3cd440785eb005a03741808a1302f20372009c00d09de004c00e9063038e00540d080dc802b365c291919702a63cd440785eb05ee1d6c00a80e90d9a386a00ac2f704220052009c3490ec1003618c80130346006c052800d09ea0084035852b1e6a204480780af00de01cc0e3894f0406217c116801d09ae040417b8299187a287c0da8d96815f008405740a987660b8c184406f830200840d18013039e01bc00e82df038a0a1439080f9037a051426480bf03f208740b0406f8302006c052800d00d63cd4409883f10321f3c4078bcf0bd614ac27a80130632050c13b91f10152283417b80b5143e11cc03786230696498205ac181019102a600d80a5001a01ac79a88190f9e004c13b8361065e20347aa852b004213d40a1811510de04048cb871f0c7e02a405a88f915961504173819e81930b9c00a40b5a32e060417b809b0ee501ae00d80a5001a13d40d180130632050c1518a23159e01ac45b816f202621bc42f8819020201cc3e7919700df071400e827701523d241b0406b8346050c5678319144624a400d80a5001a004c2a0806b00e60604173919502020bcc0ad8017028e1792035c3190346288c00d80a5031a0032010c01b014a00340d1831900d200840c68a228043006c0d18319014a0034034820301c60b9406b80e509ea14ac79a902b045a217c40788110226135c08085eb201e465c17980ff05ee1d6c0108a1f0532060403e8079013613a40dc8381004e066405a858916dd008617985a7042215b200dc013039e04da009c1a3002600840358541003601ec03b80c9024e0b941208889061e18c403740c980ee01ec2a0818f03562224187806f864203ba00dc01300d6004c18081a30036003418c81430aae2b3c50680c70a560a3a035c3010346006c006802109ee050c45b9013101e17ac0358557034a2b3c40e8aca80d701bc07182e500d2006c006802109ee068c45b9013101e17ac180831902860694064881d14462b3c42b806b02020342064c06f01c601a40d1801b001a22dc18c81f3143e266c068406f8036003401084f7034622dc809880f0bd6054c080886f0632288c08f8a1e8037006c05290430686032403d807701ce35fc17a8378804b14ec052806e804308ec03f830102f9004e0a180dd118e038417b8205001a3cd440785eb0026040c535820b025e1ec485a802102020e1c04d91970eb603341098024819b0bdc06682e0804b040c53588c7040a0034121831913de038409780211e6a204c41f85d905be007401286d90052188c0d8868306b6458a012c8c702860374102800d01c204bc3d88101232e1d6c17b80130136040c535802105ae0ddc17981370d1e009406f82af024504be07088c7040a003479a881113d60c644f781e7118e050c06e8205001a040c53580130d82374c10981a305ee1a3c8c085d9026e038479a881113d6403c46488c50136465c179875b004a037c09782d7055e0ddc091c4e90246129c1c0822b16dd04be829838900da04ba012c14301ba0bdc4638205001a040c53580131ba6084c0d1868f2302038401283891d51084e2378473020b0b7c00e40258286037410591970eb60bdc009809b0d1e040c0d18025019b139c06640d385ae034a081c013026e0384463814301ba08140068f35101e17ac29584f10206039400a4103802604dc07088c702860374102800d1e6a203c2f5852b09e200540748102802b15040d180148207050c06e8353020604340d687470095004e09b814301ba0bdc270821301d204141a982eb020619240094105826e084c06f818101c2231c0a180dd040a003479a880f0bd60bdc18c89ef022a23244628a6b20a60e2440e81f9205601b60368cc11a4a206c04781050ead084e109818101c2231c0a180dd040a003479a880f0bd60bdc1138a6b071220740fc8ea8844f0384463814301ba08140068f35102227ac40785eb0a5613c417b831913de079c10842138302231c102800d08de11d42348a6b003a11f45364211a486179436084bd0599082e4638205001a0c644f7811501c201a481542058a0202940649185021635fa101c143159e2db450641f38526050c565891d00d5050e18c814303e60014006852f10be01a40574143800a050a0f8c62f0d61079e08086fe828f04fc1748027094e051a0e3c0730f5611d42f08811201e27ac1ec900a838b060416f82f7099101be228806e834f03140d341b98a2220bc1d441a787660b8c22e41a18602031a081c2f70ca2088c05c805281c3068c53740c981920b4c05280ea8193)))) (q (q (q (ReplayFast.packedGroup 6 0x16bc110800d00ba016c01180c706aa039406f858504e60cbc37b806b09e643842979251101e2f3c38286c10112243404f408982c2229486a87111c3501ae19783550b0a003400e806b0722080415491590fc618b2035c00d065600a437186d90e22154486a406180ee222202dc2d30482005411b85f1122e16bc172805d0c7201c402d405d85a609042d78015046e0b941a482e7124a0c4c12d806f00b71b8c370820901ca15b444440438dc222e200dce5d1dc619e476d40179742051475d8e1d0e260c1c752401585a6010c2f2801b002a011401f844b031500562a08043087a146c2f28017003603b431882e5002a016c02e8313054a08da02ec2e50db21b846fa805d1129016e17281bd00af01e442a401581da18c4172805b0bfe0b9400d80f3031e02940768631002e010c2f28541087a102420a89590a36016c141800d002a09840c5806104b608cc00e831900ae37d436e86db011201aa02bc18b05ca03ec013807700ae0ad4107809709a603740188ddd0032335a030c5cd06260d5436c8077112a37d200ac2e5046e026403082b91bea1b6400a409981ae09ac0f48059106d016e00d865f003603cc0c780a501da18c412f823704d2062c02d80430bca0af4132832f0202187417283190c2a1c4c14485a90dd60c3400686c102f5016e2e681ff06a9010e00d80ed0c620b94024823701de09840c585a70086016c03c8057062e0c8204bc46b08ea026404b8a82802f2134077801681db05cc21f401b81da006c0f8811101de2132088c0ed003a0bbc0c68233022244fc0a1418d846e088407980a501da0074177863102161504006816d087a146c2048111059e062c03c807700ae0d5484886e71d6a11ac23a82a906563a82088c2e510aa006e00d85e481db0b94088823700921794426818d01da062a0c6c2e5227e2152088c54102da088c11085e5087a10fc4ac88730466146c38f801d2006063412b806902020034172831910aa017403b84eb0dc21b9409784d301ba027c7fa8119043101762b6805d031503ce172802301e6056c44440ef82da05cc02485b905ca150422580bb0316011c08880ee831f0d2414288730c5e05ca0bdc32b02f60a7c48681f482f71bdc27887fc81330aa404c8333148905d6144802082db0b4c00d416b8d660072085c6b302d5006e0bd801b04da25541398223059e215400d91970e3d006e0bd81a3009203d40c78049046e064c05181750086439c19083a9071e08e400d804302da042c3888438831f028c0248237031b09740c5417b8092028c0bd8043036608da0bdc191014605d40248635046e09640bd838100b2062a0bdc049046e096405180bb0322229c0c541758b7216cc00d4137835205c207cc32b02e9028e07c80a305e201240bd8137024e06a411b417d8fca27e20bdc04901460bc417d80f905a605c6106802281f3012405180f905ce05c2051c2d3014505e6219853f0635028e0248747048216e40518047027a465c02482410d0e1a7438b4173809209020b8c0e9048216e409e412f825e0dcc33c86711dbd05b627d816b937a00720adc07701e5012602481f8829701e40134143859e062a024c15b031e01240d2814b0b8218d4119816b02da10d411a814282db065c03c8053061d050e0c7818b0172050a0b5c0490b8205aa0adc5c100920b4c0ad82e702d7068c190415b847a1704024863503a6063c25684890ab205c41878321059e01e40c5414b834a01242e08023237e430411a832105ce12220a3c3d7099e0f6a0a2c2bf052d015602a883682870b3c18740ef864201e41874061837a050c0a4806116ae03ba0a1c17302d504a661f83cf1d8500564a98129002904be1b98ed50cde3b62094c8ab060e0c1470c412384c2062a081c5790afa18c408e40ff85120032070c5790afa2202067c221001903361118225004e0e2c1bb82ad0591032625b851b0a3e1dc401340c78d3217441aa40bf8cc6069a05acc6f0ce631aa037c5cd06a901b603f80f2805736ac03780c71ade02d401580bf00da1dfc7b78d81019240ec1278da902a63d7c3958cfc80db031c6b3806d0822367a05fc06d017e03263718d80816b01bc6b78d8b019e02d46bb8d950192094c6d440c9818e359c0368d9f00de061c3bf8d6f029a092c6b640b5818e01bc13a823680db031c0378237016a1e7c3ac806d082a031c6b3806f1ade05b464740b580de35bc6c58c8f0126086c10b8607060e03246d4406d80da43745f5806f018e359c6b780cd191e02d467e824d1ada25ac12a8da8819b01bc063823680db01bc0638237018e359c6d285a100de35bc6c5828502f6323c2dc8093006a01b47d1877f1ede03341838d95237e129405a825119f9033610f86010c6501b6063806f02f63694142801d019a2d7c1748dab0302038407f871108720d340378d8b001a01b40ca837881ff01bc6b78d8b1b2a052c077c307001903860e1856d0289033e197830723660032066c0c71ace16842f0806f018e359c6b7817b191e16e487e87870eb2033420a82fc819b01bc6b780930146011c7d98d468193094c6ca40c780de362c0a982b900da0ac400640bf9b4a2fac0678d9e815f0694011406f817a01bc00e8285058203cc0118261015d02f61698d67191e362c0158d77058203cc15380230896365426c8da906b61e043d2827b1b02) (ReplayFast.packedGroup 6 0x31ea096c387016610741c6844d025907060598cbd071a348207cc5b90279005e88c84aa801b005c006401b80360032037c06f0019034607c800c818f03440064015801a005406340c381860032097c12f0019030600a80c1001906fe00a8322816b02d400641b9837e00320dac28d0019021e0068015010d06ce11f800c816f003400a80b681630054058800c8073005401c800c814f003400a80a683630d7c00641a9893e00320d3c3730019057600a815c83431efc006419f83620032021c043001906663ca800c832b00541ea800c81130054044800c810b0054042800c832347c4006418f884e00320c6d18b0019060e59e800c8107003400a808282f722440064071801a00540384177802a144202ec01500ba00320b7c0150c25027600a809c82d7003400a929c80b7003400a805a80a70054029800c8097003400a804a82cb3f040064161802a43720afc00d002a44420adc66f0019055e13b800c82ab19d400641458cd600320a1c623001904f600a8f89001904e600a8a12825b00540b7412b802a0dc2094c0151481047600a88b0822300541ac4105802a2ba2081c015067103ce00a895c81df005419640ed8ce20032065c471001902ce33c800c815f19cc00640ab8cda0032045c473001901b633d800c80cf1784006405f802a2a0201dc01513e900c63e880fe801b003406582e502a600ec01880bb10a900c60658241001a008c0ad8077006205c402f80ea80c3005444f403b801a032c057403380da008a00cc10d003100360068032803b02941004013820204ac034818a801b005406580a505ca019c00e801300c20ce40b281a3001a0e4414f832300e60e2401d8c5e80c3005400986f701960b9400e8067014a0c6419581a3001a0c8c0558241047a02cc10a813b06660c543de87551fa5004e0338061002a0cac29780cb05ca007418c81650346003419184f323ee04844068f55002a004c7e989f702de01cc0964061802a019c18c81650346003427991f7102201841b8827d03ea11bc03980ec80c32434197808a80273f4c009400d819605540068061031503b61c488e481670054055800114820694096807313f10036082800c80c30124225816c806700cc030406781960b9407280cb007600cc03380b302d50386072802280df199403740d18cca0d52063c66521a5030e33281388183199406840138606004a00ec0e1003900360c1801c8017002c006406380c60032059c0b30039021e3328086813f0c0c04f40b78cca04f2058c66502bd00e63328038815702dc00e40a78cca055a04cc30307f9022e045801c80871994021409786060f82044c66507790216332895a8107199484b40718cca3e62035c30321a9019e2c6801c80c34a0c006405d8cca431202dc665235d014e332858a809719946ff40458dfa003201dc721003900ce32a801c80631a6400e4021979234641e78d1c803306b40254015802a0b4c01182e500c20b4c172801502cd005e6c68d730cde364200ac031002a028c18c80e901be039402d8349003a0b9c1a18415002e08dc0108221001a00cc00c8ef104ae011200cc5e1007619bc66e80191bc500ee65980191b8900ce120801d007617841e7803304ae083402e832b03b205da019c033018500ee02282570076030a022c20d106601741958177188a333c70380a71a5100ee6298cd91a5e377c04781dd083d00ce33782f8804300540748017046e00c4051831901ca016c173834304b60834419822104be0034033832b00b9005e01880150146150407480df01ca016c1a4801700764194022823d05ca00740108257061e0b0c15e803280430d9432f811d05860ae46ce4017851200342dd801501d20b9431480df069208cc029861d0062028c18c854101ca016c00e834305ce105438d81a5061e01ac8cb802100e20cac02e85e1002d01c62b1871300cd00861799197034a0a2400682e5003a09bc06090030e2e0ddc0e68145077e1b2c27582c90536008403882770242463c4fc4071801a007402e85e100e62eec60a808518b50086006801d021e00841fe899f0bc20172035c5bb05720b0c6fa8d9d01821852033c1291d8900c600a80e901ca016c1a482e700ce090411b8631006201c41064031844203a4197831905ca037c072801d00d6096c01885e101060dac38f86e51052030428e91970392424c15b4031801a0cbc018882903920372035c00d065e0c64172883304e600c42ff8ba101ba1c3c3ad4067865e005405180e905ca037c033827304d608cc01d82c3057237d400a80e90205019e197801501d201ac11e85bb00cd01ae00a80a30466096c24a871e80cf069400a80e9068a0cbc05183190a820b9406f80e500b60d2400e82e70686105411e82710c3a10bc14485ff0cbe2e84006870f096a149c0a7853d07161d6c0a286ef09d6019c010830707fa10b403585e100620372035ccad1c7238c419d8d4c80cf04cc03392510721019e199812113f1016e02d81a500b616d418c82d305ca00540518349003a0d0c173846100460d5403780df0ba209bc1398223044208cc197800d00760d9c15c8045057a0ffc0d180ab00d60cac033406b801a0ff425486f70a66017403590e1126a0802035c00d101a02c483581f680bb09f4486839080b70c6416982e5002a0d241a1833f05ce118412082370c3a)) (q (ReplayFast.packedGroup 6 0xcac0b288590f9e00f4199835c807b0c6417b872d142d00d60018d8c805f03f405b8237048216640018ccf1a5214dc6eb402b88c2052406b80e3037204bc305815f0162029c2cc8033199e34a46eb8e5702ae14da013c14f02a201c2010c5b902be05b200fc2e302fd005e15f82d3010d003e172823d04820124325841b001e06a466f8f070b6a05147848261036e005c69a8657088e023c078881a801f0904024841b0c9608f4172800f19de05540a28ceb19e216d400b82e300de07f466440178b9a097c4af400f84820124346841b0c9608f401b842310b6008c06f80e51a86195c40d804f0eae1cec3a6800f1e4204240f18074801f16d400b8e110ba2003c063818100ca4aca00bc1d7222613340378f268013001c0c58ce51cee007c00482370006184402e8f12801331a41198e37012614e43ab87530e763dbc194911f1c1e099c78d4007800e002400b801f9d6a090415f81da802f038c0154009800e33940048231046a036471b8ded1a76024c01a80a10eae1d4c7b08f6f11d23d7c78e8f1b0b6e057a004c009000e339475a802301ae34ec00b8f1302c23c0c01b91430eae1d4c7b08f6f003e08cc9048dec803f339411b8e37103e0acc74940178bb2000c08582370c16029a004c007024e3ad40fd8207046e000c789400780d20c6407380db01ca0b940118153039e01fc03d807702020de46bf81590a5205e429f80070012368c00b838910ae04aa00bc85703e90026034829f02061fe41c4867d0fda000c7368d350806420c7194007832a215c0444003808a168401081df000614dc0ad8033000e334c66680a31996061c3bf8f9f1216096c65240078006008402281df0b4200cc8a3819d0efe1e047cf87a51216001c890825f04b6329a003c1df0b4206743c3874f228e056c67180a319ba00f400380e503de2ef2003c15b1921000e010815b0006002406d80e519fe033c010804503be168400b80030012036c010804503be168463e80350956001c12d81851a19005e0ce87810f4a0cac13c40098006005c118800901d6028c01085d90396156c00a815b008a077c331801e802f00840ad804503be000c0518009003e168412d8017174e2f1401a84ab000e061200bc5a1132a00bc3c3874f002e01d40288c78803f17645e88d331a7a3204176828a801308cc11885d90165000e010804503be16840ad80330006009c00f80350f0e1d3c004801700fa3192004c02102b608c4019800902462a4a004c021008a056c013801f0f0a1da42d081df0956002401a80330b7201840df8047097201f40838d5c804f00cc03e8ce28007008402282330c2208c4019819301f200fc03b807f00f602ac0ef85a10c3a31fc698801f0956021c3c28787011a002404a8d39108a1d640138861000633dc33e80fb0d8e1aec691403f8c2203e4010804503be168411982310c3a00cc01180d7063202945aa8c7f16a634c400f84ab010e1dfc3c28787011a001c0048095012234e47cf88450eb221840018cf7084200fc026883707860f2c33e80590d8e343c37a86b90376136c08c817c809b064c02b40458c2203e4010815b046600cc0268deb1936378412d8db7008a02746844045806608cc02680450157035c05e404d808a00840ad823301ca35a402280e50c2203e41198d6504b601140728021046601346b0809d19110136119804501ca036c67c40458042056c11982310bb2011402680a3105a02ac12d80b481e3013c1b440b581d6029400a8447016a0f3c5e18bab0e162fb205acdb519321c2c68340ab81be099c0b8404d8042056c119803300990116010815b046600cc022804d80fa37aa022c021046608c42ec80a30156011412d8bff009a2f0c5fa8bab17da027601b88fb1f9501362ec883d009a31dc68189671a0d013623b87490e963e7c7de8fcb01e101160ad8de317f6342c650803703c60f72010c233046200cc2ec80211b8e028c6e2804d17de0f3c171809d008a02ae06f8233046209640b84045814637145f783cf010e373c64b8b631a0a03ac40d87570fae1d3423392991a920c9c0228151219d01166e88dc1008a1c4415a8dc3060a36f2026c231004208cc0198dc701ca358a010c021046200cc65a804d175e0394645404d846200840198cb5014632cc1e781e1229e013c63d80df1915008611885d9009a0084092807d02d900860558231009a028c04780b50042346406f8d74816b08cc11885d903c220cc12c8bc88043023c00385d90462013405180b5079e008406f8be4816b08cc118914f179202ce06f8136815f03f460d810f1ca60bb4255404d846200d401980ab000e023c0c280af01b60132057cd1b04b237da055c5a1228901360728cfa806702cc019804d0462184411980ab01f232cc6e285a1228e346406b8d74815701341198231016602ac230807d19763734612828b000e183a03ec231024501360598033015e01340b98e6a809b08bc12480ab015e11842ec8ced036216848a391451a82001c06c860f016900ce01983c70b3e02ac057836f00fa08bc6768c9f049e32a40ea81870f12202c026407d806602bc059859f078e0dbc65c4033878e167c05980ab04620dbc65d82330462064c130822304b6198c0e080870bb20e1c23083c7037a02cc0ae803300f201f406483790e1e05bc4598151190604b46518c970336) (ReplayFast.packedGroup 5 0x187411b800300da18fc2768013034215ec02e801705ee001c4068f55095214b409d906b24a615341ff80dd012e217c49080732346116200bc6cf0afa03fc05d806b0d1e0d4c3284013800e0c04008857b0afa06ac2594011834a02da003c00b063201a4045800f10d620444f584ed0a5a001c17b813110be045c0fb40078016003c07f86f7033e1b040a182e5002206bc00b8181034605dc0d2802301ca034c1c180790082065c064808b000e21ac409883f102227ac27686ef0bb2010c03681130c7e004c80180cd0061005e005808b001e21ac40785eb023e14c408086c1050e002c045800f10d6204480780690712051c03384ed05320eac91280110082015416d802d01ca4222008c00b00d2022c007886b1022403c40785eb09da004408f83890a620a640808147244a1b041d58067050e0b6c33180c508ba0394016401181760b940088513096e147c931814a8023002c0c0856d01ea022c17280ff0176215401d801706020bdc1658023016e02c4120857d0b320b548ad8011032e03940018d3719c2451c6f3403b85ca15b405d8855013602da007c00f0346001407f82f706320262007c00b01fe068c0a1852d0dee022c500880f179e1c14360868f101a3d54002831903ea026409d800f23e500c611b826f053a062a016c7df001703fc018800b065600b418c80a5025204749329063103204e43e78191007500c68c7800a805b45e40058319008a047401f803124ca20643e784f5005a0cac090819101ee05aa022c03f001600c43a1802c807f00c43f28319232a04e2018c005063204a4018800500160c64094803f00be055c8c6802c807f03cc07b4031801600c4082403b81ee00ea005c00b02220c64095803f014a040c92980fe807f054c080803f02a60434077853b008e3afc1878019023500fe18c812b232a040a005c0450016029401f4047814a410a022c00b014a03bc8218019814a039c6bf81530046050409f8080801700640228015020614bc18c812b1f9e20347aa811505ee002c486813b065e058c05691f505a6145c292926301850116081852f1f9e20444f58019008e01a40224047863213dc09581150261006618c812b022a0094081852f09ea3f3c40889eb1fc6009400c8045805a040c297831902563f3c4068f55022a04ec0b180ad031100660128103063200fc09580e901be00b4486832f01460bdc00c80c2807f03bc1698166801703bc005400f86a602b40614009863200f404581a305ee0264435880f0fd21bdc0cf86c50602050c1698007001e008c00480a307e2021402581810dce06bc0c783890396451c6f2403d807a060c07f403d81fe))) (q (q (ReplayFast.packedGroup 4 0xe401e8133004e003c37784df0302103c00a400f801600140a180070002002409e8611046e183418c86c105760634060806310a2060c7aa8fd313f100360058143000e0004004815f05a60032004c00b0286001c00085b70b5e002437781810b7616642bd8053001e049c25980b101ca00d2007c00f04ea038401180df005d003e051800f0046039c0b4400f814603a40728cb1015e3702004c00b007a0012003c175000b0b4c00580ff000a068c003829f0a6a1bdc254800903ca0c641008119066e003c1c88ff5126a1de41ff840113d60aa48058663003d003e18081a5002e0042004c00b05ca03fc002800701ee0bdc01186f703460a7c18c801d0276045400480ad018a058c3bb82a880130d4c00480c301061a3a004c75f0185001e00480b7035a001c17b8353018602e432840078016004c07f800f0dee067c045886b102227ac807880d1eaa001c09d92530a9a037404b8199017d001e00581a3001203fc05b81770026003c37b819f09da05ec0a18319000e022c435881113d6403c40787e9013e07dc0cc8117030202a41ca82d109760c92004c00b00260c64003808b001e13b400280ff0af215ec0d7801705ee090411b861d00ba000c0d0817b00121b94016809f1242116a016c00b01fe1bdc045800f10d6204c41f81af0482) (ReplayFast.packedGroup 3 0x3d40b681b30e3e1b841a9800f156a004c07680d480273b647108ecb199a38140498037029a3d72008c00b000a003413a803d0012050c0038001025e006c389815f1ae23a642dc802a801b002c00680090286001c00082d31caa069c72b860b006602c2006c00b0286001c00085af02be05b400482d31caa394c20e8cb08013002c008800d0286001c0008009027a184402d82d3002603ac06280150476008a009c247046e07fc0634011801600340a180070002002409e86110c1a057c02d80e901be08dc01480390dc2003e801826f03d60732006c0050016050c0038001001204f4308815f001a03a407280df046e)) (q (ReplayFast.packedGroup 2 0x4a001c00902be182c2d78ed505a6000c058400980020744005800500020b4c17280ff0656059437b8851001200640b340098016028c00085350ab603942aa8b9b173e3b4c66a8b9d0ac610642d78803026a01c2000c005001600240a180070002016c006827502ae0b9400885af00ba06d40af860d0c22) (ReplayFast.packedGroup 1 0xb0002000c06580248007000c005800501a203fa001c00700120004001802500420b4c002805b1caa04bc0ab85af00ba031c05b861103d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28164 : (runProg 6 (evenMask 217) (s28164,get4 s28164 0) p28164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h28 h62 h64 h70 h78 h87 h90 h94 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1032,(R Z5212 u22 22),Z1032,Z1032⟩,⟨(R u45 Z1892 45),(R Z6796 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z7526 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R Z188 u76 76),(R Z4012 u8 8),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1229 87),Z5392,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2082,(R Z6898 u70 70),Z2082,Z2082⟩,⟨(R Z2865 u64 64),Z7682,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z459,Z4475,Z459,Z459⟩,⟨(R u124 (R u90 Z1454 90) 124),Z5718,(R u124 (R u90 Z1454 90) 124),(R u124 (R u90 Z1454 90) 124)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7067 u16 16) u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3151 109),Z7820,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z818 78),(R Z4779 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6453 u28 28),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7356 u16 16) u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1070 87),Z5261,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1961,Z6823,Z1961,Z1961⟩,⟨(R u62 Z2745 62),(R Z7599 u94 94),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z4194 u22 22),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R Z1279 u26 26),(R Z5465 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2098,(R Z6943 u70 70),Z2098,Z2098⟩,⟨Z2882,(R (R (R Z7740 u28 28) u64 64) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z557 107),Z4524,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1514 u94 94),Z5763,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2325 109),(R Z7117 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7845 u64 64),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4806 u8 8) u22 22),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1778,Z6637,Z1778,Z1778⟩,⟨(R u49 Z2526 49),(R Z7378 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5287,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z1993 u70 70),(R Z6849 u94 94),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2790,(R (R Z7643 u28 28) u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u87 Z334 87),(R Z4254 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1349 90),(R Z5494 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2178,(R (R Z6994 u28 28) u70 70),Z2178,Z2178⟩,⟨Z2946,(R (R Z7768 u28 28) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4560,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1606 87),(R Z5990 u28 28),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7167,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3325⟩,⟨⟨(R u87 Z968 87),(R Z4855 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1837,(R (R Z6730 u64 64) u70 70),Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R Z7425 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3934,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1190 87),Z5352,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2049,Z6869,Z2049,Z2049⟩,⟨(R u87 Z2832 87),Z7662,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z389,(R Z4330 u22 22),Z389,Z389⟩,⟨Z1392,Z5672,Z1392,Z1392⟩,⟨(R u107 Z2230 107),(R Z7022 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3095 124),(R Z7789 u94 94),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z738,Z4635,Z738,Z738⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6298,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R Z2484 u111 111),(R Z7293 u16 16),(R Z2484 u111 111),(R Z2484 u111 111)⟩,Z3385⟩,⟨⟨Z1005,(R Z4884 u8 8),Z1005,Z1005⟩,⟨Z1873,Z6758,Z1873,Z1873⟩,⟨Z2647,Z7468,Z2647,Z2647⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1036,(R Z5217 u22 22),Z1036,Z1036⟩,⟨(R u109 Z1918 109),(R Z6805 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2699 49),(R Z7535 u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z192 u76 76),(R Z4020 u8 8),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u87 Z1233 87),(R Z5443 u22 22),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2086,(R (R Z6917 u16 16) u70 70),Z2086,Z2086⟩,⟨Z2870,(R Z7700 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4494,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1469,Z5727,Z1469,Z1469⟩,⟨(R u45 Z2301 45),Z7076,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7831 u64 64),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4788 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,(R Z6494 u28 28),Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R (R Z7363 u16 16) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨(R u87 Z1083 87),Z5268,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1967,(R Z6828 u64 64),Z1967,Z1967⟩,⟨Z2770,Z7607,Z2770,Z2770⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4210,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1286 90),(R Z5469 u22 22),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6955 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2886,(R Z7748 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4530,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1518,Z5774,Z1518,Z1518⟩,⟨Z2329,(R Z7140 u94 94),Z2329,Z2329⟩,(R u127 Z3299 127)⟩,⟨⟨(R u90 Z923 90),(R Z4838 u8 8),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1782,(R Z6714 u70 70),Z1782,Z1782⟩,⟨(R u49 Z2530 49),(R Z7385 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1178 87),Z5298,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2000,(R Z6853 u94 94),Z2000,Z2000⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z7647 u28 28),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨Z341,Z4271,Z341,Z341⟩,⟨(R (R u90 Z1356 90) u94 94),Z5654,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2204,(R (R (R Z7000 u28 28) u64 64) u70 70),Z2204,Z2204⟩,⟨(R u124 Z2975 124),(R (R Z7775 u64 64) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4572,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u127 Z1611 127),(R Z6050 u70 70),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2435,Z7190,Z2435,Z2435⟩,Z3351⟩,⟨⟨(R u87 Z980 87),(R Z4862 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1850,Z6736,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z7429,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3615⟩⟩,⟨⟨⟨Z141,(R Z3988 u8 8),Z141,Z141⟩,⟨(R u87 Z1194 87),Z5364,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2054,(R Z6873 u64 64),Z2054,Z2054⟩,⟨Z2843,Z7668,Z2843,Z2843⟩⟩,⟨⟨Z399,(R Z4344 u22 22),Z399,Z399⟩,⟨(R Z1408 u123 123),Z5682,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z7029 u70 70),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z7793 u64 64) u94 94),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z756,Z4679,Z756,Z756⟩,⟨Z1661,(R Z6362 u28 28),Z1661,Z1661⟩,⟨(R u49 Z2491 49),(R Z7304 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3417⟩,⟨⟨Z1018,(R Z4894 u8 8),Z1018,Z1018⟩,⟨Z1878,(R (R Z6770 u16 16) u94 94),Z1878,Z1878⟩,⟨(R Z2653 u60 60),Z7475,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1040,Z5249,Z1040,Z1040⟩,⟨(R u109 Z1931 109),Z6811,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z7563 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4028 u8 8),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1239,(R Z5449 u22 22),Z1239,Z1239⟩,⟨Z2090,(R (R Z6929 u16 16) u70 70),Z2090,Z2090⟩,⟨Z2874,(R Z7711 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4513,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1477,Z5739,Z1477,Z1477⟩,⟨(R u45 Z2312 45),Z7100,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 Z3241 127),Z7835,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4793 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R Z6558 u28 28),Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,Z5272,Z1125,Z1125⟩,⟨Z1975,Z6836,Z1975,Z1975⟩,⟨Z2779,Z7613,Z2779,Z2779⟩⟩,⟨⟨Z318,Z4222,Z318,Z318⟩,⟨Z1306,(R Z5476 u22 22),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6973 u70 70) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2890,(R Z7755 u28 28),Z2890,Z2890⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4534,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1573,Z5792,Z1573,Z1573⟩,⟨(R u45 Z2334 45),Z7152,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3317⟩,⟨⟨(R u90 Z929 90),(R Z4844 u8 8),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u43 Z1801 43),(R (R Z6721 u28 28) u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),(R Z7401 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1182 87),(R Z5316 u22 22),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2020,Z6857,Z2020,Z2020⟩,⟨(R u127 Z2818 127),(R (R Z7651 u28 28) u64 64),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u87 Z345 87),Z4276,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1371,Z5658,Z1371,Z1371⟩,⟨(R u43 Z2214 43),(R (R Z7005 u70 70) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z7779 u94 94),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u78 Z710 78),Z4596,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u87 Z1615 87),(R Z6130 u28 28),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7233,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3359⟩,⟨⟨Z990,(R Z4869 u8 8),Z990,Z990⟩,⟨Z1856,Z6745,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z7433 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4003 u8 8),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u87 Z1198 87),Z5368,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2061,(R Z6880 u64 64),Z2061,Z2061⟩,⟨Z2850,Z7674,Z2850,Z2850⟩⟩,⟨⟨(R Z403 u70 70),(R Z4350 u22 22),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R Z1412 u123 123),Z5694,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7035 u64 64) u70 70),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7798,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R Z775 u111 111),(R (R Z4769 u8 8) u22 22),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1673 u94 94),Z6418,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2497 49),(R (R Z7333 u16 16) u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3437⟩,⟨⟨Z1024,Z5198,Z1024,Z1024⟩,⟨Z1883,(R Z6783 u28 28),Z1883,Z1883⟩,⟨(R u124 Z2663 124),Z7483,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5254,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1950,(R Z6819 u28 28),Z1950,Z1950⟩,⟨(R u113 Z2726 113),(R Z7587 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4036 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1253,(R Z5458 u22 22),Z1253,Z1253⟩,⟨Z2094,(R Z6939 u70 70),Z2094,Z2094⟩,⟨Z2878,(R (R Z7735 u28 28) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z531 43),Z4520,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1506,Z5755,Z1506,Z1506⟩,⟨(R u109 Z2317 109),Z7111,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 (R (R Z3260 u111 111) u123 123) 127),(R Z7839 u64 64),(R u127 (R (R Z3260 u111 111) u123 123) 127),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩⟩,⟨⟨Z899,(R (R Z4802 u8 8) u22 22),Z899,Z899⟩,⟨Z1770,(R Z6590 u94 94),Z1770,Z1770⟩,⟨Z2522,(R Z7373 u16 16),Z2522,Z2522⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u94 94),Z5279,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1986,(R Z6843 u28 28),Z1986,Z1986⟩,⟨(R Z2784 u126 126),Z7625,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u87 Z329 87),Z4234,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1341 90),(R Z5483 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2155,(R Z6978 u70 70),Z2155,Z2155⟩,⟨(R u49 Z2895 49),(R Z7760 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 Z633 45),Z4540,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1598 u23 23) u63 63),Z5819,(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,⟨(R u109 Z2357 109),Z7161,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3321⟩,⟨⟨(R Z959 u23 23),(R Z4851 u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1827 107),(R Z6725 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),Z7406,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1186 87),(R Z5320 u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2044 u111 111),Z6863,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2827 127),(R Z7656 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z385,(R Z4326 u22 22),Z385,Z385⟩,⟨(R Z1383 u28 28),Z5665,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2224 43),(R Z7011 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3089 124),(R Z7784 u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4626,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1625,(R Z6242 u16 16),Z1625,Z1625⟩,⟨Z2480,(R (R Z7264 u64 64) u94 94),Z2480,Z2480⟩,Z3378⟩,⟨⟨Z996,(R Z4877 u8 8),Z996,Z996⟩,⟨Z1862,Z6752,Z1862,Z1862⟩,⟨Z2628,(R Z7457 u94 94),Z2628,Z2628⟩,Z3637⟩⟩,⟨⟨⟨Z174,(R Z4007 u8 8),Z174,Z174⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z5376,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨Z2076,(R Z6887 u70 70),Z2076,Z2076⟩,⟨Z2859,Z7678,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z4470,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1446 124),Z5710,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2269 107),(R Z7053 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7810,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4775 u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1678,Z6434,Z1678,Z1678⟩,⟨(R u113 Z2506 113),(R Z7347 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩,⟨⟨Z1028,Z5203,Z1028,Z1028⟩,⟨Z1887,Z6788,Z1887,Z1887⟩,⟨(R u124 Z2671 124),Z7507,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1033,(R Z5213 u22 22),Z1033,Z1033⟩,⟨(R u45 Z1898 45),(R Z6797 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2682 49),(R (R Z7530 u28 28) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4015 u8 8),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u87 Z1230 87),Z5398,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2083,(R Z6902 u70 70),Z2083,Z2083⟩,⟨(R Z2866 u64 64),Z7683,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u12 Z463 12),Z4488,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1466,Z5720,Z1466,Z1466⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7068,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u62 Z3176 62),(R Z7822 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4780 u8 8),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6454 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z7357 u16 16) u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1071 87),Z5262,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1962,Z6824,Z1962,Z1962⟩,⟨(R u62 Z2748 62),(R Z7600 u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4196 u22 22),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u90 Z1281 90),(R Z5466 u22 22),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2099,(R Z6947 u70 70),Z2099,Z2099⟩,⟨Z2883,(R Z7741 u28 28),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z558 107),Z4527,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1515 u94 94),Z5764,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2326 109),Z7122,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7846,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4807 u8 8) u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1779,(R Z6650 u64 64),Z1779,Z1779⟩,⟨(R u49 Z2527 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1175 87),Z5288,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1994 u70 70),(R Z6850 u94 94),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2793,(R Z7644 u28 28),Z2793,Z2793⟩⟩,⟨⟨Z335,(R Z4256 u22 22),Z335,Z335⟩,⟨(R u90 Z1353 90),(R Z5495 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2201,(R (R Z6995 u28 28) u70 70),Z2201,Z2201⟩,⟨(R u62 Z2952 62),(R Z7769 u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4564,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z5994 u94 94),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7169 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3327⟩,⟨⟨(R u87 Z969 87),(R Z4859 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1840,Z6733,Z1840,Z1840⟩,⟨Z2574,Z7426,Z2574,Z2574⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3982 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1191 87),Z5353,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2050,Z6870,Z2050,Z2050⟩,⟨(R u127 (R u87 Z2833 87) 127),Z7663,(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨Z396,(R Z4331 u22 22),Z396,Z396⟩,⟨Z1394,Z5673,Z1394,Z1394⟩,⟨(R u107 Z2232 107),(R Z7024 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3096 124),(R (R Z7790 u64 64) u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4652,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6302,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R Z2485 u111 111),(R Z7295 u16 16),(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3388⟩,⟨⟨Z1008,(R Z4885 u8 8),Z1008,Z1008⟩,⟨Z1875,Z6761,Z1875,Z1875⟩,⟨(R Z2650 u60 60),Z7471,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1037,(R Z5218 u22 22),Z1037,Z1037⟩,⟨(R u109 Z1924 109),Z6806,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),(R (R Z7538 u64 64) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4023 u8 8),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u87 Z1234 87),(R Z5444 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2087,(R (R Z6920 u16 16) u70 70),Z2087,Z2087⟩,⟨Z2871,(R Z7701 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z492 78),Z4496,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1471,Z5733,Z1471,Z1471⟩,⟨(R u45 Z2309 45),Z7079,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7832 u64 64),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4789 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1746,(R (R Z6534 u28 28) u94 94),Z1746,Z1746⟩,⟨(R u113 Z2515 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1084 87),Z5269,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1968,(R Z6830 u94 94),Z1968,Z1968⟩,⟨Z2772,Z7608,Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z4212,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1287 90),(R Z5473 u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6964 u70 70),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2887,(R Z7749 u28 28),Z2887,Z2887⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4531,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u62 Z1523 62),Z5775,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2330 45),(R Z7141 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u90 Z924 90),(R Z4839 u8 8),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1784,(R Z6716 u70 70),Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3551⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3861,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z1179 87),Z5299,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2006,(R Z6854 u94 94),Z2006,Z2006⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z7648 u28 28),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R u87 Z342 87),Z4272,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5655,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2205,(R (R Z7002 u70 70) u94 94),Z2205,Z2205⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z7776 u94 94),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4574,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1612 87),(R (R Z6062 u28 28) u70 70),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2456 u64 64),Z7195,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3352⟩,⟨⟨(R u87 Z981 87),(R Z4863 u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1851,(R Z6739 u94 94),Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z7430,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z3990 u8 8) u22 22),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u87 Z1195 87),Z5365,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2055,Z6875,Z2055,Z2055⟩,⟨Z2844,Z7669,Z2844,Z2844⟩⟩,⟨⟨(R Z400 u70 70),(R Z4346 u22 22),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R Z1409 u123 123),Z5683,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2242,(R (R Z7030 u64 64) u70 70),Z2242,Z2242⟩,⟨(R u124 (R Z3100 u123 123) 124),(R (R Z7795 u64 64) u94 94),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R Z772 u111 111),Z4680,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1668,Z6402,Z1668,Z1668⟩,⟨(R u49 Z2492 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3432⟩,⟨⟨Z1019,(R Z5193 u22 22),Z1019,Z1019⟩,⟨Z1879,(R Z6773 u16 16),Z1879,Z1879⟩,⟨(R Z2654 u60 60),Z7476,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,Z5250,Z1041,Z1041⟩,⟨Z1939,Z6812,Z1939,Z1939⟩,⟨(R u113 Z2718 113),Z7571,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4031 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1240,(R Z5450 u22 22),Z1240,Z1240⟩,⟨Z2091,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2091,Z2091⟩,⟨Z2875,(R Z7722 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z512,Z4514,Z512,Z512⟩,⟨Z1480,Z5743,Z1480,Z1480⟩,⟨(R u109 Z2314 109),Z7102,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 Z3246 127),(R Z7836 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4794 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R Z6562 u28 28),Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,Z5273,Z1128,Z1128⟩,⟨Z1980,(R (R Z6839 u28 28) u94 94),Z1980,Z1980⟩,⟨(R Z2781 u126 126),(R Z7617 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4224,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u90 Z1335 90),(R Z5477 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6975 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2891,(R Z7757 u28 28),Z2891,Z2891⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4535,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1575,Z5796,Z1575,Z1575⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7155,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3318⟩,⟨⟨Z932,(R Z4845 u8 8),Z932,Z932⟩,⟨(R u107 Z1815 107),(R (R Z6722 u70 70) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z7403,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1183 87),(R Z5317 u22 22),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2021,Z6858,Z2021,Z2021⟩,⟨(R u127 Z2821 127),(R Z7653 u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u87 Z346 87),Z4292,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1375,Z5659,Z1375,Z1375⟩,⟨(R u43 Z2216 43),(R (R Z7006 u70 70) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3015 43),(R (R Z7781 u64 64) u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4600,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R u127 (R u87 Z1616 87) 127),Z6145,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7256 u28 28) u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3372⟩,⟨⟨Z992,(R Z4870 u8 8),Z992,Z992⟩,⟨Z1858,(R Z6747 u64 64),Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R Z7448 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4004 u8 8),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1199 87),Z5369,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2063,Z6881,Z2063,Z2063⟩,⟨Z2852,Z7675,Z2852,Z2852⟩⟩,⟨⟨(R Z405 u70 70),(R Z4351 u22 22),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u90 Z1440 90),Z5698,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2247 43),Z7040,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3105,Z7803,Z3105,Z3105⟩⟩,⟨⟨(R Z776 u111 111),(R Z4772 u8 8),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1674 u94 94),Z6422,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2499 49),(R (R Z7334 u16 16) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3439⟩,⟨⟨Z1025,Z5199,Z1025,Z1025⟩,⟨Z1884,(R Z6784 u94 94),Z1884,Z1884⟩,⟨(R u124 Z2665 124),(R Z7502 u28 28),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5258,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1955,(R Z6820 u94 94),Z1955,Z1955⟩,⟨Z2731,(R Z7590 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z237 65),Z4189,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R Z5459 u22 22),Z1254,Z1254⟩,⟨Z2095,(R Z6940 u70 70),Z2095,Z2095⟩,⟨Z2879,(R (R Z7736 u28 28) u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z551 107),Z4521,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1507,Z5756,Z1507,Z1507⟩,⟨(R u109 Z2322 109),Z7112,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7841 u64 64),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4803 u8 8) u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1772,(R (R Z6597 u64 64) u94 94),Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z7374 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u70 70),Z5280,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1990,(R Z6844 u28 28),Z1990,Z1990⟩,⟨(R Z2785 u126 126),(R Z7633 u28 28),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z330,Z4236,Z330,Z330⟩,⟨(R u90 Z1342 90),(R Z5484 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2175,(R Z6979 u70 70),Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R (R Z7762 u28 28) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z634 45),Z4554,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u127 Z1602 127),Z5823,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7162 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3322⟩,⟨⟨Z960,(R Z4852 u8 8),Z960,Z960⟩,⟨(R u107 Z1828 107),(R Z6726 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R Z7410 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1187 87),(R Z5321 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2046 u111 111),Z6864,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 (R u87 Z2828 87) 127),(R Z7657 u94 94),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨Z386,(R Z4327 u22 22),Z386,Z386⟩,⟨(R Z1385 u28 28),Z5666,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2225 43),(R Z7016 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3090 124),(R (R Z7786 u64 64) u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4628,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1627,(R (R Z6254 u16 16) u28 28),Z1627,Z1627⟩,⟨Z2481,Z7267,Z2481,Z2481⟩,Z3380⟩,⟨⟨Z999,(R Z4878 u8 8),Z999,Z999⟩,⟨Z1863,(R Z6755 u94 94),Z1863,Z1863⟩,⟨Z2634,(R (R Z7460 u64 64) u94 94),Z2634,Z2634⟩,Z3639⟩⟩,⟨⟨⟨Z179,(R Z4008 u8 8),Z179,Z179⟩,⟨(R (R Z1223 u22 22) u23 23),Z5377,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2077,(R Z6889 u70 70),Z2077,Z2077⟩,⟨(R Z2861 u64 64),Z7679,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1448 124),Z5711,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2270 107),(R Z7056 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7812,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z811,(R Z4776 u8 8),Z811,Z811⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6438,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩,⟨⟨Z1029,Z5204,Z1029,Z1029⟩,⟨Z1888,Z6790,Z1888,Z1888⟩,⟨(R u124 Z2672 124),Z7508,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1034,(R Z5214 u22 22),Z1034,Z1034⟩,⟨(R u45 Z1899 45),Z6800,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2688 49),(R Z7533 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z190,(R Z4016 u8 8),Z190,Z190⟩,⟨(R u87 Z1231 87),Z5399,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2084,(R Z6910 u70 70),Z2084,Z2084⟩,⟨Z2867,(R Z7684 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z474 12),Z4490,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1467,Z5721,Z1467,Z1467⟩,⟨(R u45 Z2299 45),Z7070,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7826 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z828 u76 76),(R (R Z4784 u8 8) u22 22),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6455 u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7358 u16 16) u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1072 87),Z5263,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1964,Z6826,Z1964,Z1964⟩,⟨(R Z2757 u22 22),(R Z7601 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4206,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1283 90),(R Z5467 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2100,(R (R Z6950 u70 70) u94 94),Z2100,Z2100⟩,⟨Z2884,(R Z7743 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R Z559 u76 76),Z4528,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1516 u94 94),Z5769,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2327 109),(R Z7130 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7847 u64 64),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u90 Z920 90),(R (R Z4808 u8 8) u22 22),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1780,(R Z6698 u64 64),Z1780,Z1780⟩,⟨(R u49 Z2528 49),(R Z7383 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1176 87),Z5293,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1995 u70 70),(R Z6851 u94 94),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z7645 u28 28),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R u87 Z336 87),Z4269,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5499 u22 22),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2202,(R (R Z6996 u28 28) u70 70),Z2202,Z2202⟩,⟨(R u62 Z2963 62),(R Z7771 u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u109 Z657 109),Z4568,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u127 Z1608 127),Z6006,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7181 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3328⟩,⟨⟨Z971,(R Z4860 u8 8),Z971,Z971⟩,⟨Z1841,Z6734,Z1841,Z1841⟩,⟨(R u49 Z2576 49),Z7427,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3983 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1192 87),Z5358,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2051,Z6871,Z2051,Z2051⟩,⟨Z2840,Z7664,Z2840,Z2840⟩⟩,⟨⟨Z397,(R Z4332 u22 22),Z397,Z397⟩,⟨Z1400,Z5674,Z1400,Z1400⟩,⟨(R u107 Z2234 107),(R (R Z7026 u64 64) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3097 124),(R Z7791 u94 94),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4656,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1656,Z6330,Z1656,Z1656⟩,⟨(R Z2486 u111 111),(R Z7300 u16 16),(R Z2486 u111 111),(R Z2486 u111 111)⟩,Z3390⟩,⟨⟨Z1016,(R Z4889 u8 8),Z1016,Z1016⟩,⟨Z1876,(R Z6767 u16 16),Z1876,Z1876⟩,⟨Z2651,(R Z7473 u64 64),Z2651,Z2651⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z5247,Z1038,Z1038⟩,⟨(R u109 Z1925 109),(R Z6808 u28 28),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),Z7541,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z194,(R Z4024 u8 8),Z194,Z194⟩,⟨(R u87 Z1235 87),(R Z5446 u22 22),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2088,(R (R (R Z6922 u16 16) u28 28) u70 70),Z2088,Z2088⟩,⟨Z2872,(R (R Z7704 u64 64) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4498,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1472,Z5734,Z1472,Z1472⟩,⟨(R u45 Z2310 45),(R Z7086 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7833,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4790 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1753,(R Z6542 u28 28),Z1753,Z1753⟩,⟨(R u113 Z2516 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1093,Z5270,Z1093,Z1093⟩,⟨Z1969,Z6831,Z1969,Z1969⟩,⟨Z2773,(R Z7611 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z300,Z4216,Z300,Z300⟩,⟨(R u90 Z1290 90),(R Z5474 u22 22),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6966 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2888,(R Z7750 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4532,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5779,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2331 45),(R (R Z7144 u64 64) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u90 Z926 90),(R Z4840 u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u43 Z1789 43),(R Z6718 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3553⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R u87 Z1180 87),Z5303,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2017,(R (R Z6855 u64 64) u94 94),Z2017,Z2017⟩,⟨(R (R Z2813 u23 23) u63 63),(R Z7649 u28 28),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R u87 Z343 87),Z4273,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5656,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2206,(R (R Z7003 u70 70) u94 94),Z2206,Z2206⟩,⟨(R u124 Z2986 124),(R Z7777 u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4576,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u127 (R u87 Z1613 87) 127),(R (R Z6098 u64 64) u70 70),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R Z2457 u16 16),Z7222,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3353⟩,⟨⟨Z986,(R Z4864 u8 8),Z986,Z986⟩,⟨Z1852,Z6741,Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z7431,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z3991 u8 8) u22 22),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u87 Z1196 87),Z5366,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2057,(R Z6877 u64 64),Z2057,Z2057⟩,⟨Z2846,(R Z7672 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z401 u70 70),(R Z4348 u22 22),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1410 u123 123),Z5689,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u43 Z2243 43),(R Z7031 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R (R Z7796 u64 64) u94 94),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R Z773 u111 111),Z4696,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1671,(R Z6410 u28 28),Z1671,Z1671⟩,⟨(R u49 Z2495 49),(R Z7314 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3433⟩,⟨⟨Z1020,Z5196,Z1020,Z1020⟩,⟨Z1880,Z6779,Z1880,Z1880⟩,⟨(R u124 Z2659 124),(R Z7478 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z5252,Z1042,Z1042⟩,⟨Z1943,Z6813,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z7573,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4032 u8 8),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1243,(R Z5454 u22 22),Z1243,Z1243⟩,⟨Z2092,(R Z6932 u70 70),Z2092,Z2092⟩,⟨Z2876,Z7724,Z2876,Z2876⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4515,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1490,Z5753,Z1490,Z1490⟩,⟨(R u109 Z2315 109),Z7105,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3252 127),Z7837,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4795 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,(R Z6578 u94 94),Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R Z7371 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,Z5277,Z1134,Z1134⟩,⟨Z1981,(R Z6841 u28 28),Z1981,Z1981⟩,⟨(R Z2782 u126 126),Z7618,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4228,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u90 Z1336 90),(R Z5481 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6976 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2892,(R (R Z7758 u28 28) u64 64),Z2892,Z2892⟩⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨Z1578,Z5797,Z1578,Z1578⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7157 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3319⟩,⟨⟨(R Z957 u23 23),(R Z4849 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1818 107),(R Z6723 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z7404,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1184 87),(R Z5318 u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2032,Z6860,Z2032,Z2032⟩,⟨(R u127 (R u87 Z2822 87) 127),(R Z7654 u94 94),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨Z348,(R Z4322 u22 22),Z348,Z348⟩,⟨(R Z1381 u28 28),Z5663,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2222 43),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3019 43),(R Z7782 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4608,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u127 Z1617 127),Z6147,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2476,(R Z7260 u94 94),Z2476,Z2476⟩,Z3373⟩,⟨⟨Z993,(R Z4871 u8 8),Z993,Z993⟩,⟨Z1859,(R Z6748 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z7452 u28 28) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3633⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4005 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1201,Z5373,Z1201,Z1201⟩,⟨Z2066,(R Z6883 u64 64),Z2066,Z2066⟩,⟨Z2853,Z7676,Z2853,Z2853⟩⟩,⟨⟨Z406,(R Z4352 u22 22),Z406,Z406⟩,⟨(R u90 Z1441 90),Z5708,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7041,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7808,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4773 u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1675 u94 94),Z6426,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2500 49),(R Z7336 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3460⟩,⟨⟨Z1026,Z5200,Z1026,Z1026⟩,⟨Z1885,Z6786,Z1885,Z1885⟩,⟨(R u124 Z2668 124),Z7504,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1067 u22 22),Z5259,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1956,Z6821,Z1956,Z1956⟩,⟨Z2734,(R Z7592 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),Z4191,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1276 u26 26),(R Z5460 u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2096,(R Z6941 u70 70),Z2096,Z2096⟩,⟨Z2880,(R (R Z7737 u28 28) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z554 107),Z4522,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1510,Z5757,Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z7113,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u127 (R (R Z3262 u111 111) u123 123) 127),(R Z7842 u64 64),(R u127 (R (R Z3262 u111 111) u123 123) 127),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4804 u8 8) u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1773,(R (R Z6598 u64 64) u94 94),Z1773,Z1773⟩,⟨(R u49 Z2524 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z5281,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z1991 u70 70),(R (R Z6847 u28 28) u64 64),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2786 u126 126),Z7635,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z331,Z4238,Z331,Z331⟩,⟨(R u90 Z1347 90),(R Z5488 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2176,(R (R Z6981 u64 64) u70 70),Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R Z7764 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4556,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1603 87),Z5970,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2360 109),Z7164,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3323⟩,⟨⟨(R Z962 u23 23),(R Z4853 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1830 107),(R Z6728 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),Z7423,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3895 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1188 87),(R Z5322 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2047 u111 111),Z6866,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2830 127),(R (R Z7659 u64 64) u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z387,(R Z4328 u22 22),Z387,Z387⟩,⟨Z1388,Z5667,Z1388,Z1388⟩,⟨(R u107 Z2226 107),(R Z7019 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3091 124),(R Z7787 u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4630,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z6258 u16 16) u94 94),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R Z2482 u111 111),Z7280,(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3382⟩,⟨⟨Z1001,(R Z4879 u8 8),Z1001,Z1001⟩,⟨Z1866,Z6756,Z1866,Z1866⟩,⟨Z2638,Z7462,Z2638,Z2638⟩,Z3641⟩⟩,⟨⟨⟨Z180,(R Z4010 u8 8),Z180,Z180⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z5378,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2078,(R (R Z6892 u70 70) u94 94),Z2078,Z2078⟩,⟨(R Z2862 u64 64),Z7680,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4473,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1450 90),Z5712,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7062 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7814 u64 64),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z812,(R Z4777 u8 8),Z812,Z812⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6442,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7354 u16 16) u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩,⟨⟨Z1030,(R Z5210 u22 22),Z1030,Z1030⟩,⟨Z1889,(R Z6792 u64 64),Z1889,Z1889⟩,⟨(R u124 Z2674 124),(R Z7511 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1035,(R Z5216 u22 22),Z1035,Z1035⟩,⟨(R u45 Z1904 45),Z6801,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2694 49),(R Z7534 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4019 u8 8),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u87 Z1232 87),Z5403,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2085,(R Z6912 u70 70),Z2085,Z2085⟩,⟨Z2869,(R Z7686 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4492,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1468,Z5726,Z1468,Z1468⟩,⟨(R u45 Z2300 45),Z7075,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7829 u64 64),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4787 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,(R Z6458 u94 94),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1082 87),Z5264,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1966,Z6827,Z1966,Z1966⟩,⟨Z2764,(R (R Z7604 u64 64) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4208,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1284 90),(R Z5468 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2101,(R Z6951 u70 70),Z2101,Z2101⟩,⟨Z2885,(R (R Z7747 u28 28) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u12 Z567 12),Z4529,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1517 u94 94),Z5770,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7138 u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u127 Z3298 127),(R Z7850 u64 64),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z921,(R (R Z4809 u8 8) u22 22),Z921,Z921⟩,⟨Z1781,(R Z6713 u70 70),Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R Z7384 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1177 87),Z5294,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1996,(R Z6852 u94 94),Z1996,Z1996⟩,⟨(R Z2810 u23 23),(R Z7646 u28 28),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z340 87),Z4270,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5653,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2203,(R (R Z6997 u28 28) u70 70),Z2203,Z2203⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7772 u94 94),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u109 Z659 109),Z4570,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1609 87),Z6010,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7182 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3339⟩,⟨⟨(R u87 Z979 87),(R Z4861 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1849,Z6735,Z1849,Z1849⟩,⟨(R u49 Z2577 49),Z7428,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3614⟩⟩,⟨⟨⟨Z139,(R Z3984 u8 8),Z139,Z139⟩,⟨(R u87 Z1193 87),Z5363,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2052,Z6872,Z2052,Z2052⟩,⟨Z2841,Z7667,Z2841,Z2841⟩⟩,⟨⟨Z398,(R Z4340 u22 22),Z398,Z398⟩,⟨Z1403,Z5675,Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R Z7028 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3098 124),(R Z7792 u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4676,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1659,Z6350,Z1659,Z1659⟩,⟨(R u49 Z2490 49),(R Z7301 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3412⟩,⟨⟨Z1017,(R Z4890 u8 8),Z1017,Z1017⟩,⟨Z1877,(R (R Z6769 u16 16) u28 28),Z1877,Z1877⟩,⟨(R Z2652 u60 60),Z7474,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1039,Z5248,Z1039,Z1039⟩,⟨(R u109 Z1930 109),(R Z6809 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R Z7556 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4026 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1237 87),(R Z5448 u22 22),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2089,(R (R Z6926 u16 16) u70 70),Z2089,Z2089⟩,⟨Z2873,Z7708,Z2873,Z2873⟩⟩,⟨⟨(R u78 Z503 78),Z4500,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1473,Z5738,Z1473,Z1473⟩,⟨(R u45 Z2311 45),Z7089,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u127 Z3239 127),Z7834,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4792 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,(R Z6554 u28 28),Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1122,Z5271,Z1122,Z1122⟩,⟨Z1972,Z6833,Z1972,Z1972⟩,⟨Z2776,Z7612,Z2776,Z2776⟩⟩,⟨⟨Z315,Z4220,Z315,Z315⟩,⟨Z1293,(R Z5475 u22 22),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6972 u28 28) u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2889,(R (R Z7753 u28 28) u64 64),Z2889,Z2889⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4533,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1572,Z5789,Z1572,Z1572⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7147,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u90 Z927 90),(R Z4843 u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u43 Z1793 43),(R Z6719 u70 70),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2549 113),Z7399,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1181 87),(R Z5315 u22 22),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2018,Z6856,Z2018,Z2018⟩,⟨(R u127 Z2815 127),(R Z7650 u28 28),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z344,Z4275,Z344,Z344⟩,⟨Z1360,Z5657,Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R (R Z7004 u70 70) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z7778 u94 94),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4592,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u127 Z1614 127),Z6118,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7231,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3357⟩,⟨⟨Z989,(R Z4868 u8 8),Z989,Z989⟩,⟨Z1853,Z6742,Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z7432,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z3992 u8 8) u22 22),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u87 Z1197 87),Z5367,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2060,Z6878,Z2060,Z2060⟩,⟨Z2847,Z7673,Z2847,Z2847⟩⟩,⟨⟨(R Z402 u70 70),(R Z4349 u22 22),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R Z1411 u123 123),Z5693,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u43 Z2244 43),(R (R Z7033 u64 64) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7797,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R Z774 u111 111),(R Z4768 u8 8),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1672 u94 94),(R Z6414 u94 94),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2496 49),(R Z7326 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3434⟩,⟨⟨Z1022,Z5197,Z1022,Z1022⟩,⟨Z1882,Z6781,Z1882,Z1882⟩,⟨(R u124 Z2662 124),(R Z7482 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5253,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1944,Z6816,Z1944,Z1944⟩,⟨(R u113 Z2720 113),Z7584,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4035 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1246,(R Z5455 u22 22),Z1246,Z1246⟩,⟨Z2093,(R Z6934 u70 70),Z2093,Z2093⟩,⟨Z2877,(R (R Z7734 u28 28) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4516,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1503,Z5754,Z1503,Z1503⟩,⟨(R u109 Z2316 109),(R Z7108 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u127 (R (R Z3258 u111 111) u123 123) 127),Z7838,(R u127 (R (R Z3258 u111 111) u123 123) 127),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩⟩,⟨⟨Z883,(R (R Z4801 u8 8) u22 22),Z883,Z883⟩,⟨Z1769,(R Z6586 u94 94),Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R Z7372 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1142 u70 70) u94 94),Z5278,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1983,(R Z6842 u28 28),Z1983,Z1983⟩,⟨Z2783,(R Z7622 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z328,Z4232,Z328,Z328⟩,⟨(R u90 Z1337 90),(R Z5482 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6977 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,(R Z7759 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R u45 Z631 45),Z4538,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1584,Z5798,Z1584,Z1584⟩,⟨(R u109 Z2356 109),Z7158,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3320⟩,⟨⟨(R Z958 u23 23),(R Z4850 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1819 107),(R Z6724 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z7405,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1185 87),(R Z5319 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2043 u111 111),Z6861,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u87 Z2823 87),(R Z7655 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z384,(R Z4325 u22 22),Z384,Z384⟩,⟨(R Z1382 u28 28),Z5664,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2223 43),(R Z7010 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7783 u94 94),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4624,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u127 (R u87 Z1618 87) 127),Z6182,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨Z2479,(R Z7261 u94 94),Z2479,Z2479⟩,Z3375⟩,⟨⟨Z995,(R Z4872 u8 8),Z995,Z995⟩,⟨Z1860,Z6751,Z1860,Z1860⟩,⟨(R Z2626 u123 123),(R Z7456 u94 94),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3635⟩⟩,⟨⟨⟨Z173,(R Z4006 u8 8),Z173,Z173⟩,⟨Z1219,Z5375,Z1219,Z1219⟩,⟨(R Z2072 u8 8),(R Z6886 u70 70),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2856,(R Z7677 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z414 1),(R Z4355 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 (R u90 Z1443 90) 124),Z5709,(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7047,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7809,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4774 u8 8),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1676,Z6430,Z1676,Z1676⟩,⟨(R u49 Z2505 49),(R Z7337 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩,⟨⟨Z1027,Z5202,Z1027,Z1027⟩,⟨Z1886,Z6787,Z1886,Z1886⟩,⟨(R u124 Z2669 124),Z7506,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1068 u23 23),Z5260,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1959,Z6822,Z1959,Z1959⟩,⟨(R u62 Z2742 62),(R Z7598 u94 94),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z244 u70 70),Z4192,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1278 u26 26),(R Z5464 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2097,(R Z6942 u70 70),Z2097,Z2097⟩,⟨Z2881,(R (R Z7738 u28 28) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z556 107),Z4523,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1513 u94 94),Z5762,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2324 109),Z7116,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 (R (R Z3263 u111 111) u123 123) 127),Z7843,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4805 u8 8) u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1776,(R (R Z6599 u64 64) u94 94),Z1776,Z1776⟩,⟨(R u49 Z2525 49),(R Z7377 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5286,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z1992 u70 70),(R Z6848 u94 94),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2787,Z7636,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z332 87),Z4240,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1348 90),(R Z5489 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2177,(R (R Z6993 u28 28) u70 70),Z2177,Z2177⟩,⟨(R Z2942 u123 123),(R (R Z7765 u28 28) u64 64),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4558,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u127 Z1605 127),Z5978,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7166 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3324⟩,⟨⟨(R u87 Z967 87),(R Z4854 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1833,(R Z6729 u70 70),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z7424 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3930,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1189 87),(R Z5323 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2048 u111 111),(R Z6868 u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 (R u87 Z2831 87) 127),Z7660,(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨Z388,(R Z4329 u22 22),Z388,Z388⟩,⟨Z1391,Z5668,Z1391,Z1391⟩,⟨(R u107 Z2228 107),(R (R Z7021 u64 64) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3093 124),(R Z7788 u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z724,Z4632,Z724,Z724⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6270 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2483 u111 111),Z7284,(R Z2483 u111 111),(R Z2483 u111 111)⟩,Z3384⟩,⟨⟨Z1002,(R Z4883 u8 8),Z1002,Z1002⟩,⟨Z1869,Z6757,Z1869,Z1869⟩,⟨Z2641,Z7463,Z2641,Z2641⟩,Z3653⟩⟩,⟨⟨⟨Z186,(R Z4011 u8 8),Z186,Z186⟩,⟨(R u87 Z1228 87),Z5386,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2079,(R Z6895 u70 70),Z2079,Z2079⟩,⟨(R Z2864 u64 64),(R Z7681 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z455,Z4474,Z455,Z455⟩,⟨(R u124 (R u90 Z1452 90) 124),Z5713,(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨(R u107 Z2273 107),(R Z7065 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3150 109),Z7819,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z817 78),(R Z4778 u8 8),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6446 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7355 u16 16) u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩,⟨⟨Z1031,(R Z5211 u22 22),Z1031,Z1031⟩,⟨Z1890,Z6794,Z1890,Z1890⟩,⟨Z2677,(R Z7524 u28 28),Z2677,Z2677⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28164 ok28164)
