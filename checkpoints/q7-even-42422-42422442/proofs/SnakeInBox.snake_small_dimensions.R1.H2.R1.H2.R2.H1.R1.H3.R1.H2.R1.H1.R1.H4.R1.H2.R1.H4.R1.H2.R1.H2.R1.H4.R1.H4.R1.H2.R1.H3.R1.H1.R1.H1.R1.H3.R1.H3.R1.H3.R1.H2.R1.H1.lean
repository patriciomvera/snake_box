import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s42087 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92370185240710) (lf 10200776728) (lf 92370185240710) (lf 92370185240710)) (node (lf 15772278987) (lf 1080977171810222158) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915977) (lf 828750301762093068) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (node (lf 2886000655) (lf 8855446045267516456984) (lf 2886000655) (lf 2886000655)) (node (lf 1728707) (lf 8265069192104676802624) (lf 1728707) (lf 1728707)) (node (lf 8523735147) (lf 134149948997646) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013707411) (lf 10200834072) (lf 12013707411) (lf 12013707411)) (node (lf 12416524441) (lf 123151745384476) (lf 12416524441) (lf 12416524441)) (node (lf 1007709) (lf 1004403881503293454) (lf 1007709) (lf 1007709)) (node (lf 139104933028053) (lf 1098986071956291652) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269907) (lf 12885450816) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 7822347315643144585246) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 720652915320127496) (lf 1990885) (lf 1990885)) (node (lf 14020088509751603462204) (lf 936856486444400708) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1089541) (lf 3211577) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378440712) (lf 9150296712871999160344) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 100949364644900102929465414) (lf 139650862661696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 11812306956) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607917) (lf 1134993975837704220) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 1080973869248512072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144045712696983758) (lf 747687708834709540) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295408773) (lf 13087637532) (lf 14295408773) (lf 14295408773)) (node (lf 1126004373065121946) (lf 1117015860944044060) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1728715) (lf 1728672) (lf 1728715) (lf 1728715)) (node (lf 17114800375) (lf 91270471270436) (lf 17114800375) (lf 17114800375))) (node (node (lf 86441664369572064459407374) (lf 16643981347) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026937276495052932) (lf 113260972589096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 1062937482117349384) (lf 7852630117) (lf 7852630117)) (node (lf 140204310388927) (lf 104465953177656) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289417) (lf 105563317338136) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712209) (lf 131955220676686) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 129751768203276) (lf 16846250155) (lf 16846250155))) (node (node (lf 94567463469188) (lf 3178869) (lf 94567463469188) (lf 94567463469188)) (node (lf 12685041813) (lf 116559775957020) (lf 12685041813) (lf 12685041813)) (node (lf 1728711) (lf 8855446074954330406990) (lf 1728711) (lf 1728711)) (node (lf 132507191877809) (lf 882798996190953514) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 31337759285257) (lf 138551552344092) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472877) (lf 9371702681051725103134) (lf 139101174472877) (lf 139101174472877)) (node (lf 6241755165) (lf 14966669354) (lf 6241755165) (lf 6241755165)) (node (lf 136905775456441) (lf 828759099599945766) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123708011454623) (lf 954870336271843392) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 9150485872852442087464) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 1071953477465128968) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178761) (lf 134153170223166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577771) (lf 9298023787849274884120) (lf 130304007577771) (lf 130304007577771)) (node (lf 7583965261) (lf 138555109113976) (lf 7583965261) (lf 7583965261)) (node (lf 132507057873069) (lf 11812323342) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113260302033030) (lf 3416479) (lf 113260302033030) (lf 113260302033030)) (node (lf 1098981675520901284) (lf 927847081589604380) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 6510288921) (lf 122607358771208) (lf 6510288921) (lf 6510288921)) (node (lf 9224480056519836713138) (lf 12349341752) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428072601) (lf 1134996726899245086) (lf 119309428072601) (lf 119309428072601)) (node (lf 175926223028280) (lf 136350046027806) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 1071979319209607224) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599027) (lf 134151559610406) (lf 16980599027) (lf 16980599027))) (node (node (lf 1351717) (lf 113262784528460) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 13825835086) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 129751499767816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1335429) (lf 1335429)) (node (lf 126455045701766) (lf 927825091356753944) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928551710733) (lf 1117009267364134996) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789388489) (lf 1062937482385784844) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793297612932) (lf 3490145) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449436175) (lf 9372080980121890029592) (lf 7449436175) (lf 7449436175)) (node (lf 64327403610181) (lf 9371873836529263165504) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735787) (lf 846764700808478740) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46731190509587) (lf 900809545872900120) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184537) (lf 139646433067036) (lf 136902151184537) (lf 136902151184537)) (node (lf 1007691) (lf 14161133582) (lf 1007691) (lf 1007691)) (node (lf 16712114389) (lf 1071971071261786192) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537050976269) (lf 13826023502) (lf 33537050976269) (lf 33537050976269)) (node (lf 46734412161093) (lf 9150539910550412492830) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 792711608869699592) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703804) (lf 1071971072335528016) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2483134469) (lf 3244349) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 7084306412609045069848) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644899552838074382) (lf 136352864600136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8255283307) (lf 9002857861673805905932) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624270987) (lf 3309933) (lf 13624270987) (lf 13624270987)) (node (lf 131953275011240) (lf 900812289282998300) (lf 131953275011240) (lf 131953275011240)) (node (lf 729111) (lf 9371900862525073948744) (lf 729111) (lf 729111)) (node (lf 62129856913489) (lf 855774099891798052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080579607) (lf 1597468) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311901) (lf 1144046255204073500) (lf 68723839311901) (lf 68723839311901)) (node (lf 1663131) (lf 1071979317867429924) (lf 1663131) (lf 1663131)) (node (lf 1144050661371822310) (lf 1071953479344177188) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 88521357582479) (lf 16912769148) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893181639) (lf 136350717116456) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 792723703497785352) (lf 7852564517) (lf 7852564517)) (node (lf 1148553160883421374) (lf 130854232637496) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 8560081976655523119240) (lf 116558433779736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5436465229) (lf 123159530176596) (lf 5436465229) (lf 5436465229)) (node (lf 68727060930667) (lf 96767761825806) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 122891) (lf 3277175) (lf 122891) (lf 122891)) (node (lf 16443138197) (lf 12885426204) (lf 16443138197) (lf 16443138197)) (node (lf 1826967) (lf 9298239993616737894484) (lf 1826967) (lf 1826967)) (node (lf 132506789224625) (lf 104465417109566) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028832560988168) (lf 10603487262) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523358271) (lf 927836091842150430) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 122608298623038) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933528) (lf 1098975077242667046) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1008911880453079192) (lf 1080971125838446656) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135164195684672269221896) (lf 1116985074618302504) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 8560117987306438590472) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 130855037943876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1677795333) (lf 3375445) (lf 1677795333) (lf 1677795333)) (node (lf 97318390243469) (lf 9150485864056349065240) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096337) (lf 8265042170506912530496) (lf 7584096337) (lf 7584096337)) (node (lf 139104396091565) (lf 8707718964792682594318) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5435940873) (lf 3539325) (lf 5435940873) (lf 5435940873)) (node (lf 1098981675520786580) (lf 1116998268757737500) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 15101272277) (lf 1071979315988381704) (lf 15101272277) (lf 15101272277)) (node (lf 68727329415253) (lf 1044938478381236284) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7969822190145161576596) (lf 11274838056) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691323553) (lf 864777994974527518) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890961569) (lf 14966816828) (lf 123709890961569) (lf 123709890961569)) (node (lf 17114816747) (lf 846777896827060280) (lf 17114816747) (lf 17114816747))) (node (node (lf 1315106069256880132) (lf 136352529055820) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107132035209) (lf 16644407416) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738601) (lf 792711609138135052) (lf 66527500738601) (lf 66527500738601)) (lf 3293467)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1116976278524887064) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 109964048269376) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 90169349013516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 7449600015) (lf 864777994168942620) (lf 7449600015) (lf 7449600015)) (node (lf 102762974726248130400632852) (lf 8855446067257749012544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735759) (lf 828759098391986196) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981044251920580612) (lf 927831143637172248) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819259563) (lf 1117005965339246620) (lf 12819259563) (lf 12819259563)) (node (lf 1827037) (lf 122606687879206) (lf 1827037) (lf 1827037)) (node (lf 16443547861) (lf 1071986464424575084) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478164998020038606860) (lf 15033172003) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115941660810297348) (lf 9150666011339979096094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315)) (node (lf 1139544861982818492) (lf 1099005864239333480) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222821) (lf 9297915701458217795608) (lf 101716705222821) (lf 101716705222821)) (node (lf 131405666967695) (lf 14227767372) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960491) (lf 104463000387596) (lf 7449960491) (lf 7449960491))) (node (node (lf 1946263563) (lf 3375473) (lf 1946263563) (lf 1946263563)) (node (lf 1466419) (lf 1008898681950502940) (lf 1466419) (lf 1466419)) (node (lf 974919) (lf 1135020364117164108) (lf 974919) (lf 974919)) (node (lf 1657386792662171728) (lf 1098968479770247204) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10268893331) (lf 10939367452) (lf 10268893331) (lf 10268893331)) (node (lf 1581245) (lf 7379454321087469649950) (lf 1581245) (lf 1581245)) (node (lf 6510321749) (lf 122607359016998) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 103365099356196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105014031999119) (lf 17046986878) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893165191) (lf 864783492532666408) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 6567788562548890320904) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 127555966140476) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 138548666662936) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 139652204838996) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930637) (lf 10738581518) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 647183) (lf 3449251) (lf 647183) (lf 647183)) (node (lf 12416491669) (lf 14227767324) (lf 12416491669) (lf 12416491669)) (node (lf 9076798002143725928598) (lf 9372026976508780085344) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1085498367919390896) (lf 134152231059572) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 101715631349911) (lf 900809546275553310) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114341567) (lf 1144008873956327454) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 129757338796140) (lf 1040479) (lf 1040479)) (node (lf 1121531562716496056) (lf 8560118003799113007142) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 303139) (lf 109956263641123) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 9371900844932887904296) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 8707718961494147710984) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 130855843250256) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 1008889885857775640) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353737) (lf 9371846814931498893376) (lf 132506252353737) (lf 132506252353737)) (node (lf 1135039063399415980) (lf 107761669537806) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 149538950201356) (lf 3441023) (lf 149538950201356) (lf 149538950201356)) (node (lf 66524816023577) (lf 954873077803057180) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272265) (lf 1044957718492545036) (lf 15101272265) (lf 15101272265)) (node (lf 13724936103172250681444) (lf 882809991307231294) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1269787) (lf 1409059) (lf 1269787) (lf 1269787)) (node (lf 7121298999747529801888) (lf 9298023791147809767454) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8302034753247350751392) (lf 1062977070374420584) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2072701) (lf 12349472824) (lf 2072701) (lf 2072701))) (node (node (lf 11342749829) (lf 1144030866671910996) (lf 11342749829) (lf 11342749829)) (node (lf 8560226109437932765320) (lf 927851485944463432) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 78074720927756) (lf 66527500509225) (lf 66527500509225)) (lf 3473693)))) (node (node (node (node (lf 1597579) (lf 3309867) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 774706007527112728) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 123158187999296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 828759097855115276) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2885804043) (lf 3342691) (lf 2885804043) (lf 2885804043)) (node (lf 1360147564766511118) (lf 954849988058529820) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 9003002018649834406084) (lf 9372062987713613070400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788374758) (lf 103364025614356) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14295408787) (lf 1135014318682636312) (lf 14295408787) (lf 14295408787)) (node (lf 16845791403) (lf 1117009263874179100) (lf 16845791403) (lf 16845791403)) (node (lf 1810587) (lf 122607895838776) (lf 1810587) (lf 1810587)) (node (lf 8523800691) (lf 16375873652) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960965571011592206) (lf 16107044899) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026937276696404162) (lf 11544100904) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8929278100447367282850) (lf 828750301493657608) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544365527102) (lf 15973351534) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160357) (lf 954857689203769368) (lf 128105521160357) (lf 128105521160357)) (node (lf 8191291231262545068174) (lf 16912449612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 8781587004781436207116) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167620109) (lf 3482023) (lf 5167620109) (lf 5167620109)) (node (lf 16308920467) (lf 1144006672784883740) (lf 16308920467) (lf 16308920467)) (node (lf 1777875) (lf 1135043453861691468) (lf 1777875) (lf 1777875)) (node (lf 132507192107217) (lf 846768000148668454) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 116561319460892) (lf 10671546503) (lf 10671546503)) (node (lf 2072765) (lf 8264898036627138740254) (lf 2072765) (lf 2072765)) (node (lf 6241820749) (lf 1004403883382341674) (lf 6241820749) (lf 6241820749)) (node (lf 113643491687329514818043960) (lf 8707800041680603316260) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8191210140627843072142) (lf 105564055633984) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259987013) (lf 9371810772940340330536) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 828759097586679816) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 7674728344649111994430) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3490125) (lf 10134610055) (lf 10134610055)) (node (lf 15771984011) (lf 7600923333064909127704) (lf 15771984011) (lf 15771984011)) (node (lf 62127843418185) (lf 139653010145376) (lf 62127843418185) (lf 62127843418185)) (node (lf 13429734148749317144652) (lf 855780695753605134) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 86871016292486) (lf 3187075) (lf 86871016292486) (lf 86871016292486)) (node (lf 16443220133) (lf 16912449564) (lf 16443220133) (lf 16443220133)) (node (lf 8120901717) (lf 1004379691844468744) (lf 8120901717) (lf 8120901717)) (node (lf 111830139851395719213236274) (lf 936849888300892216) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 119307817394325) (lf 927831144039825438) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581121) (lf 113260301500446) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 1728688) (lf 2089183) (lf 2089183)) (node (lf 8389615723) (lf 8560226090190170095654) (lf 8389615723) (lf 8389615723))) (node (node (lf 1351843) (lf 1008916274136809507) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 9372062974519473537064) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 8560226073697495678984) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 134155988795496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261111943) (lf 3359067) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709976289488486540) (lf 1143997876692156440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131956429430984) (lf 1116998268757835840) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826572574823) (lf 127552879132686) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3422724115) (lf 89620398440472) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058262794264) (lf 1135017065582231580) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14564270233) (lf 1004392886386851854) (lf 14564270233) (lf 14564270233)) (node (lf 139104664576213) (lf 1098982773421408318) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10404098780955983101962) (lf 109962706837576) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 869299194036617376) (lf 9150485867354883948574) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 942115) (lf 15839518828) (lf 942115) (lf 942115)) (node (lf 14020088513050675347548) (lf 1098981674983522364) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412490009117514285188) (lf 1144052856904466556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 123156845822028) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 81373255860236) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408159))))) (node (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 126455112851618) (lf 864774695634042904) (lf 126455112851618) (lf 126455112851618)) (node (lf 13893197963) (lf 1117005968829251662) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915945) (lf 846764700271607820) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 756688309476966532) (lf 3408225) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449436199) (lf 9298167903037351002136) (lf 7449436199) (lf 7449436199)) (node (lf 1990867) (lf 8855365002464456196160) (lf 1990867) (lf 1990867)) (node (lf 8523735143) (lf 738678309751390228) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 131948912148508) (lf 16711622825) (lf 16711622825)) (node (lf 761883) (lf 1004407180038225934) (lf 761883) (lf 761883)) (node (lf 16980582645) (lf 13154648132) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269899) (lf 13087801408) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 9298086841542593069086) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 792710509358055432) (lf 1876163) (lf 1876163)) (node (lf 139105067245805) (lf 13154779204) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 872488965) (lf 3277113) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 9297870665461944008728) (lf 97318121824421) (lf 97318121824421)) (node (lf 100948774286038799349235726) (lf 116561655005256) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579047833768) (lf 7674674273965792755724) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624254603) (lf 3178861) (lf 13624254603) (lf 13624254603)) (node (lf 132504104607913) (lf 1144001175226662940) (lf 132504104607913) (lf 132504104607913)) (node (lf 729171) (lf 1135017065582264392) (lf 729171) (lf 729171)) (node (lf 1974385) (lf 96768030408740) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 286748) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126003272882405530) (lf 1135030259721961500) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056403) (lf 1826976) (lf 2056403) (lf 2056403)) (node (lf 16712130791) (lf 828759099465728036) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521357615255) (lf 16643981379) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 116559507521576) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1071944681372106760) (lf 7315693637) (lf 7315693637)) (node (lf 1148555360443678942) (lf 114361557975096) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160329) (lf 109961363914776) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523156041) (lf 136353267253326) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 130851279847436) (lf 15772246187) (lf 15772246187))) (node (node (lf 11543879818) (lf 3195253) (lf 11543879818) (lf 11543879818)) (node (lf 16443220147) (lf 123156845821980) (lf 16443220147) (lf 16443220147)) (node (lf 2023635) (lf 9372081009808703979598) (lf 2023635) (lf 2023635)) (node (lf 132507057856721) (lf 11409817642) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330428896601853558792) (lf 139651063988252) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091053) (lf 11544018974) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 122607895969848) (lf 8389369885) (lf 8389369885)) (node (lf 136905641238745) (lf 846773498109460518) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123708011454617) (lf 1008911880586788928) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259970569) (lf 9371846801737359360040) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1098975075229401096) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 8707800059272789360708) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 9371810764144247308312) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 139654620758136) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639725) (lf 101164599672846) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927828394254614662) (lf 3441021) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675520901268) (lf 954868679756480540) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8120901705) (lf 950367282642059272) (lf 8120901705) (lf 8120901705)) (node (lf 2007157) (lf 855787294031331388) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007049) (lf 1135014319085289502) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223011896) (lf 138549069316126) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348696) (lf 12617146428) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599019) (lf 11812552746) (lf 16980599019) (lf 16980599019))) (node (node (lf 1315073083908046852) (lf 116561319460940) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 119310502109321) (lf 14228488276) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 130851011411976) (lf 1908841) (lf 1908841)) (lf 3473689)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 954846689523630104) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 1144030865128407124) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388457) (lf 1071944681640542220) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900812294652502150) (lf 3514795) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4228177935) (lf 756691601501437980) (lf 4228177935) (lf 4228177935)) (node (lf 64327135043605) (lf 9150539929242110165056) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192090831) (lf 936836693356052500) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614182553) (lf 954876376337989660) (lf 136901614182553) (lf 136901614182553)) (node (lf 614427) (lf 14966439950) (lf 614427) (lf 614427)) (node (lf 139104664461525) (lf 13959954512) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478020865789331144716) (lf 14227767331) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 55531042086981) (lf 9298113863140357341214) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 7010402333927667777544) (lf 1892547) (lf 1892547)) (node (lf 1139548161054572732) (lf 13960085584) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630618117) (lf 3277117) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289447) (lf 7822176175558769311768) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912858300559) (lf 138551887888456) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742795) (lf 103363488743436) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3342701) (lf 13624500363) (lf 13624500363)) (node (lf 131954281685164) (lf 92364077334556) (lf 131954281685164) (lf 131954281685164)) (node (lf 680007) (lf 9372081006510169096264) (lf 680007) (lf 680007)) (node (lf 62129722695761) (lf 882795697656070180) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910023) (lf 107215269134364) (lf 1677910023) (lf 1677910023)) (node (lf 173727132655644) (lf 1135043453861691420) (lf 173727132655644) (lf 173727132655644)) (node (lf 2056347) (lf 14161313828) (lf 2056347) (lf 2056347)) (node (lf 2039929) (lf 11812503588) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282391) (lf 16912449603) (lf 105014166282391) (lf 105014166282391)) (node (lf 15503794375) (lf 138549740404776) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 8560027915313891016712) (lf 6778560549) (lf 6778560549)) (node (lf 9408965512754617893054) (lf 104466221613116) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 1006706695) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 123155503644696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 53331750412361) (lf 131955623329876) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722712141) (lf 846764700405825550) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 122887) (lf 3375481) (lf 122887) (lf 122887)) (node (lf 12685090981) (lf 13422362652) (lf 12685090981) (lf 12685090981)) (node (lf 2023623) (lf 9372026969911710318676) (lf 2023623) (lf 2023623)) (node (lf 1085498367919587536) (lf 114361021759568) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573028832560971784) (lf 10940039198) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956063) (lf 1080958479173025822) (lf 69823350956063) (lf 69823350956063)) (node (lf 138553499295956) (lf 116012436815952) (lf 138553499295956) (lf 138553499295956)) (node (lf 1121531563521933496) (lf 11812519974) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123158188531870) (lf 1135012670153392192) (lf 123158188531870) (lf 123158188531870)) (node (lf 99135754527527676485877768) (lf 1134999473396219944) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986864231) (lf 101164197019656) (lf 7986864231) (lf 7986864231)) (node (lf 3375377) (lf 127557308317776) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2751668233) (lf 3391829) (lf 2751668233) (lf 2751668233)) (node (lf 130304007577765) (lf 9298059816646293913624) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573321) (lf 8855337980866691924032) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127590573) (lf 8781505941087655018510) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435924489) (lf 3359103) (lf 5435924489) (lf 5435924489)) (node (lf 1515577) (lf 1135012667535654940) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 14161084424) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867093) (lf 1062952876890751036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7969822186296669536392) (lf 13087604776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115557171377) (lf 7600923336363444011038) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890896033) (lf 14966833214) (lf 123709890896033) (lf 123709890896033)) (node (lf 2089211) (lf 936849889374634040) (lf 2089211) (lf 2089211))) (node (node (lf 11611218085) (lf 138551552344140) (lf 11611218085) (lf 11611218085)) (node (lf 128107668906121) (lf 16912842876) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 7010402336126691033100) (lf 66528037642313) (lf 66528037642313)) (lf 3375389)))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 1134990677302804504) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947140) (lf 12885524544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 792724803277864972) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1812045835) (lf 3228003) (lf 1812045835) (lf 1812045835)) (node (lf 1360121175145234446) (lf 900806791724777500) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 134705007206597) (lf 9371954901322555981888) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203773485263) (lf 855780696156258324) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981046451145187332) (lf 954870333587488792) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12819194011) (lf 1135020364117164060) (lf 12819194011) (lf 12819194011)) (node (lf 1810643) (lf 122606956314666) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 1099008062188847212) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10478164998020038557708) (lf 15033720928) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 125908377215173) (lf 9372026940224896368670) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 738678308946083848) (lf 1925283) (lf 1925283)) (node (lf 2089087) (lf 15570698344) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 9371702677753190219800) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532717199) (lf 15033172044) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960235) (lf 7674728317161321299980) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167489035) (lf 3408241) (lf 5167489035) (lf 5167489035)) (node (lf 168228701880338) (lf 1080956277062172700) (lf 168228701880338) (lf 168228701880338)) (node (lf 581655) (lf 1144027563506122828) (lf 581655) (lf 581655)) (node (lf 1657386792662138960) (lf 11007164452) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10671562903) (lf 13086851100) (lf 10671562903) (lf 10671562903)) (node (lf 12953559213) (lf 756691603917439006) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1071979318001647654) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164312) (lf 104464611000356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191075032088930599054) (lf 17046683715) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503777927) (lf 8265006128515753967656) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 8560036922513145774088) (lf 15638241445) (lf 15638241445)) (node (lf 3252619) (lf 129754989428796) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 10134560903) (lf 10134560903)) (node (lf 1342130965958639626) (lf 139648178307096) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 6510223439) (lf 131956428636256) (lf 6510223439) (lf 6510223439)) (node (lf 68726792429645) (lf 792723703900438542) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5301854223) (lf 3473785) (lf 5301854223) (lf 5301854223)) (node (lf 16443187365) (lf 15033171996) (lf 16443187365) (lf 16443187365)) (node (lf 1777753) (lf 9372081019704308629600) (lf 1777753) (lf 1777753)) (node (lf 1085498367650955440) (lf 1441952) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 101715094462601) (lf 900827138461597726) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117023) (lf 105563719991326) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 130856045117550) (lf 778271) (lf 778271)) (node (lf 1121530463204868280) (lf 101166210285606) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 319523) (lf 109964249628744) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 9150593959243499175976) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 104462731952136) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 134154378182736) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760605869319544422404) (lf 3539285) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6936768500368374268044) (lf 1080947480969445400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123159329751240) (lf 927847081589702720) (lf 123159329751240) (lf 123159329751240)) (node (lf 1135039063399366828) (lf 8707800029585975410702) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 149538950201352) (lf 3473791) (lf 149538950201352) (lf 149538950201352)) (node (lf 66524279021593) (lf 1008916274136809500) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711950553) (lf 14161117196) (lf 16711950553) (lf 16711950553)) (node (lf 13724918087124272316500) (lf 936853186835775550) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2080612379) (lf 1409187) (lf 2080612379) (lf 2080612379)) (node (lf 869299194305118384) (lf 9371810767442782191646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1013431976714764448) (lf 1071984269629177960) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 68727732084797) (lf 855787295105073212) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15369314469) (lf 1144037463741677664) (lf 15369314469) (lf 15369314469)) (node (lf 8560262138234951729288) (lf 1008916279237279816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820872) (lf 792714907673067532) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490077)))) (node (node (node (node (lf 1335443) (lf 3359023) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 86871619387416) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939107644646129676) (lf 131954281152576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 855780695619387404) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885902347) (lf 3178857) (lf 2885902347) (lf 2885902347)) (node (lf 1360147564766478350) (lf 1008893184392282140) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 8117540287063797563540) (lf 9372081002112122585152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1080995317913796814) (lf 104463537258516) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268876933) (lf 1144021517937393688) (lf 10268876933) (lf 10268876933)) (node (lf 855787295240175770) (lf 1135023662652096540) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827019) (lf 122608164274236) (lf 1827019) (lf 1827019)) (node (lf 8523800679) (lf 792724804888477732) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777399830) (lf 16107462768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 954873085387358340) (lf 105564391079976) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315726437) (lf 846764700003172360) (lf 7315726437) (lf 7315726437)) (node (lf 14093884494345342271550) (lf 16376004724) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 1008900884732313624) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297806) (lf 17046683724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846282987) (lf 9002947933666353479692) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887797112474035109892) (lf 3506545) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12416606373) (lf 1409052) (lf 12416606373) (lf 12416606373)) (node (lf 1777863) (lf 1144052852273938508) (lf 1777863) (lf 1777863)) (node (lf 132507192107185) (lf 882796797167697958) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 711652314142883974) (lf 123156241842204) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16980091053) (lf 8855193846986918133790) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 1004407181917274154) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543862660726840) (lf 114360215797796) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191210140077751713934) (lf 107215269232704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 900812289551695912) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 855780695350951944) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 114361960628286) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3539277) (lf 11208351879) (lf 11208351879)) (node (lf 1053936882281627786) (lf 7822284261949826400280) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436448841) (lf 136355548954736) (lf 5436448841) (lf 5436448841)) (node (lf 13429788191944845590604) (lf 936845489046421518) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 927828394254614662) (lf 3219847) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443220117) (lf 17046683676) (lf 16443220117) (lf 16443220117)) (node (lf 5973385241) (lf 1004380791356112904) (lf 5973385241) (lf 5973385241)) (node (lf 16577896691) (lf 1044936279357980728) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094446217) (lf 954870333990141982) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356260921) (lf 116558836432926) (lf 35738356260921) (lf 35738356260921)) (node (lf 1826975) (lf 1826992) (lf 1826975) (lf 1826975)) (node (lf 8523833459) (lf 114360350015526) (lf 8523833459) (lf 8523833459))) (node (node (lf 1368227) (lf 1135017068199903304) (lf 1368227) (lf 1368227)) (node (lf 119311039013061) (lf 12886310976) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911015) (lf 9002947931467330224136) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 130857722298476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92919001325701) (lf 3391835) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709974640019669132) (lf 9150512885654113337368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 696403) (lf 1135012667535753280) (lf 696403) (lf 696403)) (node (lf 69826572574799) (lf 8781713106670514438158) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812127763) (lf 107212584484888) (lf 1812127763) (lf 1812127763)) (node (lf 12953526441) (lf 1144024264971190300) (lf 12953526441) (lf 12953526441)) (node (lf 16711884953) (lf 1004393985898496014) (lf 16711884953) (lf 16711884953)) (node (lf 16980549875) (lf 12751994942) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671579283) (lf 109964250415176) (lf 10671579283) (lf 10671579283)) (node (lf 869298094524989600) (lf 927828389892030494) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 106994141370981130044981282) (lf 15973638254) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347516) (lf 12617908284) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 711652306021744664) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 131952938975308) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 747685508469276684) (lf 136905372803303) (lf 136905372803303)) (lf 3440927))))) (node (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 900803493189877784) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1053955576127045770) (lf 1008922876307046484) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 128108608430249) (lf 936836692819181580) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900803497552822404) (lf 3440993) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228210703) (lf 9371954879332323426328) (lf 4228210703) (lf 4228210703)) (node (lf 1728659) (lf 9150512907644345892928) (lf 1728659) (lf 1728659)) (node (lf 8523735119) (lf 96767761874964) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 136347495530524) (lf 16711622809) (lf 16711622809)) (node (lf 680011) (lf 1044957718626762766) (lf 680011) (lf 680011)) (node (lf 136905641205973) (lf 1044949473497514064) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 33537051025429) (lf 13423370312) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663171) (lf 9371873817837565493278) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 7010393326728413020168) (lf 1876131) (lf 1876131)) (node (lf 139104664527069) (lf 1044949474571255888) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3309881) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335525) (lf 9371657641756916432920) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929465358) (lf 123158724870216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052578913616040) (lf 9002839847275296391180) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403045515) (lf 3244397) (lf 10403045515) (lf 10403045515)) (node (lf 105564995944616) (lf 11274616860) (lf 105564995944616) (lf 105564995944616)) (node (lf 729159) (lf 7822347338732888768584) (lf 729159) (lf 729159)) (node (lf 62129856946281) (lf 828752502127525924) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 1335324) (lf 1237015) (lf 1237015)) (node (lf 1126004372394033306) (lf 1144037459110920220) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1728667) (lf 116010289233956) (lf 1728667) (lf 1728667)) (node (lf 17114783987) (lf 936845490522816548) (lf 17114783987) (lf 17114783987))) (node (node (lf 88521357615247) (lf 16644595832) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302198343) (lf 123156577386536) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 1098966279136378888) (lf 7315693605) (lf 7315693605)) (node (lf 1148555360443547838) (lf 127555697705016) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 13221798021) (lf 13221798021)) (node (lf 6789194545579406164104) (lf 10201169944) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750412365) (lf 138552290541646) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 134149814779916) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11543879812) (lf 3228021) (lf 11543879812) (lf 11543879812)) (node (lf 12013838485) (lf 131952938975260) (lf 12013838485) (lf 12013838485)) (node (lf 1728663) (lf 9298167936022699835476) (lf 1728663) (lf 1728663)) (node (lf 132507057856689) (lf 101166882226232) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573011789929414664) (lf 756694358199435294) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 900814494077878302) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 122608164405308) (lf 15101305045) (lf 15101305045)) (node (lf 136905641238713) (lf 936845490657034278) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105563922088088) (lf 1008913531800387648) (lf 105563922088088) (lf 105563922088088)) (node (lf 57729796874249) (lf 1008898681950797864) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 11812274184) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 114362363281476) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3490127) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 7822320290746845429784) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223433) (lf 139654889193596) (lf 6510223433) (lf 6510223433)) (node (lf 139104396091621) (lf 103363622961166) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739465) (lf 3473789) (lf 1006739465) (lf 1006739465)) (node (lf 1098979476094877844) (lf 1008911876090232860) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 5973286937) (lf 1004417075240370184) (lf 5973286937) (lf 5973286937)) (node (lf 68727597867123) (lf 882808891795603516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6789122479188201341064) (lf 1144021518340046878) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691389105) (lf 139648580960286) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348688) (lf 14161510460) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2072827) (lf 103365502009386) (lf 2072827) (lf 2072827))) (node (node (lf 1315106069458231330) (lf 123158389325900) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 128106595131529) (lf 15033794656) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 134149546344456) (lf 66528037642343) (lf 66528037642343)) (lf 3490073)))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 1008889885857382424) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 1117024660526923888) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 10738565132) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900812294652502148) (lf 3539297) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7449600039) (lf 94568603435036) (lf 7449600039) (lf 7449600039)) (node (lf 102762974726248130400632900) (lf 9298113881832055013440) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735783) (lf 1062937482922655764) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190509573) (lf 89620398833688) (lf 46731190509573) (lf 46731190509573)) (node (lf 1116998273120665752) (lf 1008919572671741980) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1007643) (lf 122607358869524) (lf 1007643) (lf 1007643)) (node (lf 16980549861) (lf 1062977066146562152) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164980977407000588) (lf 14227767363) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412128261) (lf 9371900839435329765406) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 7231763262812585050120) (lf 1892515) (lf 1892515)) (node (lf 1139548160517701820) (lf 1062977067220303976) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 8264898033328603856920) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405666967751) (lf 139651399532616) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742763) (lf 7674701295563557027852) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281685160) (lf 927833887449874460) (lf 131954281685160) (lf 131954281685160)) (node (lf 974931) (lf 1008919572671742028) (lf 974931) (lf 974931)) (node (lf 13577312605488510992464) (lf 1044925284241702948) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080563219) (lf 109962102112284) (lf 2080563219) (lf 2080563219)) (node (lf 173731159212093) (lf 1144052852273938460) (lf 173731159212093) (lf 173731159212093)) (node (lf 9224371956932425629850) (lf 14966620196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393785) (lf 8560090981101837107236) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 105014166282383) (lf 16913031292) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490512007) (lf 139649252048936) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 90169080578056) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 107764756545596) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3490121) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 62127843434569) (lf 136353669906516) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930661) (lf 936836692953399310) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 253967) (lf 3408249) (lf 253967) (lf 253967)) (node (lf 12685090965) (lf 622620) (lf 12685090965) (lf 12685090965)) (node (lf 1630359) (lf 9372062998708729348180) (lf 1630359) (lf 1630359)) (node (lf 1085498367919587504) (lf 127555161292904) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88520954929301) (lf 10603749406) (lf 88520954929301) (lf 88520954929301)) (node (lf 8523341855) (lf 1116987276192055326) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 127557510234216) (lf 794719) (lf 794719)) (node (lf 1121531563521802424) (lf 8560090982201348735014) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1008911880453079192) (lf 1135014321366990912) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485861384) (lf 1144006672785178664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 103363220307976) (lf 7449927719) (lf 7449927719)) (node (lf 3408145) (lf 9003074071839315427408) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4899151881) (lf 3424597) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577741) (lf 9371846792941266337816) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595529) (lf 9150485886046581620800) (lf 132505178595529) (lf 132505178595529)) (node (lf 1135039063399416036) (lf 104463134605326) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 149534520999944) (lf 3383707) (lf 149534520999944) (lf 149534520999944)) (node (lf 35737953443865) (lf 1144019866924613660) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711885013) (lf 14966390792) (lf 16711885013) (lf 16711885013)) (node (lf 66528306045013) (lf 1098981673909780540) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7969822190145161576584) (lf 900827139132686376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115557105825) (lf 7822284265248361283614) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709622460577) (lf 1044957723055947856) (lf 123709622460577) (lf 123709622460577)) (node (lf 2056435) (lf 1044936280431722552) (lf 2056435) (lf 2056435))) (node (node (lf 95119098552453) (lf 139651063988300) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443769540) (lf 17047060606) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 8559928838321111941132) (lf 66528037642281) (lf 66528037642281)) (lf 3391773)))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 1143997876691763224) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344237589254090412032012) (lf 113262583201856) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 6789149493632830849036) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 3260771) (lf 2885787659) (lf 2885787659)) (node (lf 1360147564766511142) (lf 86866519113756) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 121510330671253) (lf 9150666030031676768320) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773452495) (lf 1044931880506163220) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268876947) (lf 1080971123154092056) (lf 10268876947) (lf 10268876947)) (node (lf 16845889707) (lf 1144027563506122780) (lf 16845889707) (lf 16845889707)) (node (lf 1810635) (lf 14161412256) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 15839002732) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 9372062969021915398174) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 747685508200841224) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902529118) (lf 1071986465498316908) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289445) (lf 11543969816) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405532684431) (lf 16107044940) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 107761535320076) (lf 16846266603) (lf 16846266603))) (node (node (lf 1946263557) (lf 3441009) (lf 1946263557) (lf 1946263557)) (node (lf 1466515) (lf 1116985074618007580) (lf 1466515) (lf 1466515)) (node (lf 974871) (lf 1080987063388209228) (lf 974871) (lf 974871)) (node (lf 1657386792527921232) (lf 96768164626470) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10268893319) (lf 113260637044764) (lf 10268893319) (lf 10268893319)) (node (lf 16980123837) (lf 7600815249972386922526) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 14966636582) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164280) (lf 7674728330355460833316) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8191210140627843104918) (lf 17047249022) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 9150449844055423057960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 91268592222216) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 130854501072956) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3440973) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 7379562404179991855128) (lf 11611234443) (lf 11611234443)) (node (lf 7583965263) (lf 136354475212896) (lf 7583965263) (lf 7583965263)) (node (lf 110016824881924623630630988) (lf 90169483231246) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 113810124955787) (lf 3506553) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443187349) (lf 16107044892) (lf 16443187349) (lf 16443187349)) (node (lf 6510288981) (lf 9298276037806919712880) (lf 6510288981) (lf 6510288981)) (node (lf 1085497268139327664) (lf 1062947379332612146) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88520954912905) (lf 89620801486878) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325151) (lf 109961766567966) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 130856850423918) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 103365233573926) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 927851487487967304) (lf 352291) (lf 352291)) (node (lf 128107132035271) (lf 9371954888128416448552) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 7674728314962298044424) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 129757942218856) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001325703) (lf 3359063) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709976289488486564) (lf 1116976278525280280) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131955422773448) (lf 1008911876090331200) (lf 131955422773448) (lf 131955422773448)) (node (lf 1957999) (lf 8781587005880947834894) (lf 1957999) (lf 1957999))) (node (node (lf 149538950184968) (lf 3506559) (lf 149538950184968) (lf 149538950184968)) (node (lf 1405158271937216536) (lf 1080973869248479260) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 15101272217) (lf 14966423564) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028083) (lf 1044939577892864062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946378259) (lf 1409091) (lf 1946378259) (lf 1946378259)) (node (lf 869299194305118368) (lf 7822320294045380313118) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1013431976714698912) (lf 15570985064) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 68727732019261) (lf 1044938479454978108) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11611185285) (lf 1135039060579942512) (lf 11611185285) (lf 11611185285)) (node (lf 8560262142083443769480) (lf 1080973873275338824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820840) (lf 7231790286609372577804) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522845)))) (node (node (node (node (lf 1597587) (lf 3457327) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 711652309108768792) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 136352327729216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 936845488912203788) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 106114751766697) (lf 1080950779503951900) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002018649834406036) (lf 927851479636213832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374734) (lf 107762072190996) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117108257235077) (lf 107212987154460) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004373065187498) (lf 1144030862041055260) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056415) (lf 122608298491966) (lf 2056415) (lf 2056415)) (node (lf 13798732086666477846630) (lf 7674593222366639472676) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 10551960982613777399822) (lf 16107044931) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026930679425286276) (lf 109962437656616) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 855771899257929736) (lf 7047258181) (lf 7047258181)) (node (lf 115457101795695841518534718) (lf 114361155321906) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222793) (lf 1116987275789402136) (lf 101716705222793) (lf 101716705222793)) (node (lf 8781650092566125265038) (lf 116562057658446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943819) (lf 114358605185036) (lf 16040943819) (lf 16040943819))) (node (node (lf 94567463469188) (lf 3539313) (lf 94567463469188) (lf 94567463469188)) (node (lf 12416606357) (lf 11543347228) (lf 12416606357) (lf 12416606357)) (node (lf 2023641) (lf 9298113889528636407886) (lf 2023641) (lf 2023641)) (node (lf 132507192074449) (lf 1044926383753330726) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 123158389325852) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 9150341752166807830558) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 1044957720505810986) (lf 6241820701) (lf 6241820701)) (node (lf 13872496542763149099064) (lf 127554355527716) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 106113677910169) (lf 927847087293972544) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259986953) (lf 7822320299542938452008) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 936845488643768328) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 127556100358206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292645) (lf 8265006119719660945432) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 138554572243056) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429788193594314358860) (lf 1044931880103510030) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 113259295359110) (lf 3375485) (lf 113259295359110) (lf 113259295359110)) (node (lf 16443023509) (lf 900825483422728220) (lf 16443023509) (lf 16443023509)) (node (lf 6510288969) (lf 1004396184519131144) (lf 6510288969) (lf 6510288969)) (node (lf 16443662515) (lf 1062950677867495480) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715631349897) (lf 1008895937332641822) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187619047702584) (lf 123155906297886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1004417078461595704) (lf 1843297) (lf 1843297)) (node (lf 8523833451) (lf 127554489745446) (lf 8523833451) (lf 8523833451))) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 13423181896) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 114358336749576) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 134156257230956) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187370117) (lf 3539291) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488437388) (lf 9298086838244058185752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 942163) (lf 1144019866924712000) (lf 942163) (lf 942163)) (node (lf 8523751535) (lf 129751902421006) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 734173610880778264) (lf 10134659219) (lf 10134659219)) (node (lf 12953526425) (lf 113254932774940) (lf 12953526425) (lf 12953526425)) (node (lf 9150593986187708924056) (lf 1004396184921784334) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16443662549) (lf 936856485370658884) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579275) (lf 12885426211) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 1134993975838081054) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 15973736558) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675216444) (lf 936853187909517374) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10847144904496058220550) (lf 756688302966538264) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7181279307) (lf 136350985551948) (lf 7181279307) (lf 7181279307)) (node (lf 132506789404873) (lf 765699906978791436) (lf 132506789404873) (lf 132506789404873)) (lf 3473695))))) (node (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 83567984214040) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551710789) (lf 1080980470345105492) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803301) (lf 1044923083876270092) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 900812293645844612) (lf 3473761) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449600043) (lf 9372062965723380514840) (lf 7449600043) (lf 7449600043)) (node (lf 1744981) (lf 9298086860234290741312) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567834702) (lf 828750302298963988) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 15944596496403) (lf 13087473688) (lf 15944596496403) (lf 15944596496403)) (node (lf 136902151184553) (lf 138546787221532) (lf 136902151184553) (lf 136902151184553)) (node (lf 679963) (lf 1071979316391034894) (lf 679963) (lf 679963)) (node (lf 16712114405) (lf 1062963872007028816) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025421) (lf 1597516) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 8855392005370522796062) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703836) (lf 1062963873080770640) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630585349) (lf 3178813) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222823) (lf 92369177608216) (lf 101716705222823) (lf 101716705222823)) (node (lf 100949364644900102929432590) (lf 131954818023496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 101164465455116) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 3260781) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564863656) (lf 864783491727163420) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 974937) (lf 8855365006862502707272) (lf 974937) (lf 974937)) (node (lf 62129856946257) (lf 846766900637040676) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677910035) (lf 548892) (lf 1677910035) (lf 1677910035)) (node (lf 1548349) (lf 1117024657037197340) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 122607359000612) (lf 2056395) (lf 2056395)) (node (lf 17114783975) (lf 1044931881579905060) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282395) (lf 16912449571) (lf 105014166282395) (lf 105014166282395)) (node (lf 6912860231) (lf 131952670539816) (lf 6912860231) (lf 6912860231)) (node (lf 7852564549) (lf 10738532360) (lf 7852564549) (lf 7852564549)) (node (lf 1148555359906676926) (lf 129754720993336) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560118009301034123428) (lf 113259898847256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434573) (lf 139651802185806) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 81373390077966) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 16443138213) (lf 139649520484380) (lf 16443138213) (lf 16443138213)) (node (lf 2023647) (lf 9150666041026793046100) (lf 2023647) (lf 2023647)) (node (lf 132507057660081) (lf 103365905481788) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573028832560988180) (lf 878294296917508126) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592287) (lf 94568603811870) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 116011228856382) (lf 16980386013) (lf 16980386013)) (node (lf 136904835801273) (lf 1044931881714122790) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 123156108132504) (lf 1080969474624847936) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135754527527676485877828) (lf 1080956277062467624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 8560090965708674318344) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 129755526299716) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1677795335) (lf 3539279) (lf 1677795335) (lf 1677795335)) (node (lf 130303739125901) (lf 8265042148516679974936) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965257) (lf 7822320312737077985344) (lf 7583965257) (lf 7583965257)) (node (lf 132507057823917) (lf 7674701296663068655630) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5435940877) (lf 3506557) (lf 5435940877) (lf 5435940877)) (node (lf 1098981675118133396) (lf 1080969471201902620) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8120901657) (lf 1062972116733624328) (lf 8120901657) (lf 8120901657)) (node (lf 66528306159701) (lf 936852087324147772) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7969714099905612644488) (lf 11274616867) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691389089) (lf 7379562407478526738462) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315920) (lf 12617244732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114816755) (lf 130853293113386) (lf 17114816755) (lf 17114816755))) (node (node (lf 10773348921001831055364) (lf 131954482479180) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668971721) (lf 16107536496) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642341) (lf 6051171644292049518604) (lf 66528037642341) (lf 66528037642341)) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1080947480969052184) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 1144050656337707128) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 9002749775282748817420) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 7449403407) (lf 10603446300) (lf 7449403407) (lf 7449403407)) (node (lf 102762089264516544363790356) (lf 9371900858127027437632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192058063) (lf 10738630676) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182728842672787832836) (lf 107212584878104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819341483) (lf 1080977167783411740) (lf 12819341483) (lf 12819341483)) (node (lf 104576584825608356753915930) (lf 122606553661476) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549845) (lf 15570567272) (lf 16980549845) (lf 16980549845))) (node (node (lf 10478164998020038606868) (lf 14228676692) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681079912863791333380) (lf 9371954882630858309662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 792714907404632072) (lf 1990891) (lf 1990891)) (node (lf 9335178535360133824700) (lf 1071984266475061352) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 9150341748868272947224) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858267791) (lf 13825065036) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960523) (lf 8707718963693170966540) (lf 7449960523) (lf 7449960523))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 1080969475564863656) (lf 954855485616750620) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 778263) (lf 1080977167783411788) (lf 778263) (lf 778263)) (node (lf 1657386792662171752) (lf 1062939682751217700) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2080563207) (lf 109964249595932) (lf 2080563207) (lf 2080563207)) (node (lf 173731159187484) (lf 92369580261406) (lf 173731159187484) (lf 173731159187484)) (node (lf 1810525) (lf 1004396186532397094) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 8560118002699601379364) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 105014032031887) (lf 17046683683) (lf 105014032031887) (lf 105014032031887)) (node (lf 15503843527) (lf 7379562412976084877352) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 792724803009429512) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 114361826410556) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3539273) (lf 2617368583) (lf 2617368583)) (node (lf 8560118009301034107016) (lf 136349643374616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465225) (lf 138552693194836) (lf 5436465225) (lf 5436465225)) (node (lf 62129722662989) (lf 1071944681774759950) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5301854223) (lf 3424633) (lf 5301854223) (lf 5301854223)) (node (lf 16443220153) (lf 13825064988) (lf 16443220153) (lf 16443220153)) (node (lf 2023575) (lf 9372081013107238862932) (lf 2023575) (lf 2023575)) (node (lf 8892402629997261095088) (lf 130853696176238) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88520954929289) (lf 13087522846) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575583) (lf 1135001674701570078) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 127558315540584) (lf 778319) (lf 778319)) (node (lf 9187586568371679461560) (lf 6936804525309719674918) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 123158188531864) (lf 1144021520621748288) (lf 123158188531864) (lf 123158188531864)) (node (lf 114912455614661) (lf 9298086847040151207976) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 7674701293364533772296) (lf 16040927463) (lf 16040927463)) (node (lf 3440913) (lf 129756331606096) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4899282953) (lf 3473749) (lf 4899282953) (lf 4899282953)) (node (lf 103915460010125) (lf 927825091357147160) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353743) (lf 9298059838636526469184) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080994218402152620) (lf 7674728318260832927758) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1225023080049508360) (lf 3408255) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 66524816023593) (lf 109956263641116) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564368537) (lf 1004403881369075724) (lf 14564368537) (lf 14564368537)) (node (lf 68727329300565) (lf 12617777212) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7969822190145161560200) (lf 954870334661230632) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288670369) (lf 9150449838557864919070) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714764496) (lf 14161674320) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2056427) (lf 1098979475960266808) (lf 2056427) (lf 2056427))) (node (node (lf 125905692598437) (lf 1135023667417153620) (lf 125905692598437) (lf 125905692598437)) (node (lf 7969930299079227113608) (lf 109962706124872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 8781289767206029213708) (lf 62129453998121) (lf 62129453998121)) (lf 3440925)))) (node (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 6198817661073102192664) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827885064449117683724) (lf 116561118134336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789159081) (lf 91268860657676) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5033271307) (lf 3309923) (lf 5033271307) (lf 5033271307)) (node (lf 1360147563424301070) (lf 927828389891653660) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 134704470204565) (lf 9298276011418640646208) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372026984762366017742) (lf 11812372500) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108257235091) (lf 1134996726496591896) (lf 117108257235091) (lf 117108257235091)) (node (lf 12013887643) (lf 1080980466318344220) (lf 12013887643) (lf 12013887643)) (node (lf 2056413) (lf 14966718624) (lf 2056413) (lf 2056413)) (node (lf 8523817079) (lf 15973220462) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636696870935) (lf 15033983072) (lf 34636696870935) (lf 34636696870935)) (node (lf 125908377182341) (lf 9372080983420424912926) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 96767761776648) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902398014) (lf 15839133804) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 900814493675225112) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125297862) (lf 16643981388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 8707800028486463782924) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167489029) (lf 3457393) (lf 5167489029) (lf 5167489029)) (node (lf 1990835) (lf 1134999473395925020) (lf 1990835) (lf 1990835)) (node (lf 103367511432038938879508502) (lf 1144037459110920268) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192107241) (lf 828753601639153702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546515) (lf 116559171977244) (lf 10671546515) (lf 10671546515)) (node (lf 1548461) (lf 7822176178857304195102) (lf 1548461) (lf 1548461)) (node (lf 6510321693) (lf 122607359049770) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466033208) (lf 8560226089090658467876) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8191210140627843104910) (lf 900827140743299136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 9298023796645367906344) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 93467615510536) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 134153036005436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 864774696439644184) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395977) (lf 138553498501216) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429788193594314408036) (lf 91268994875406) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 113810124955783) (lf 3539321) (lf 113810124955783) (lf 113810124955783)) (node (lf 12684927125) (lf 16643981340) (lf 12684927125) (lf 12684927125)) (node (lf 5973385289) (lf 9372081032898448162936) (lf 5973385289) (lf 5973385289)) (node (lf 7852679219) (lf 846777895753318456) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715631349909) (lf 107212987531294) (lf 101715631349909) (lf 101715631349909)) (node (lf 139650863194270) (lf 10603823134) (lf 139650863194270) (lf 139650863194270)) (node (lf 1827023) (lf 134155385307252) (lf 1827023) (lf 1827023)) (node (lf 8523849851) (lf 104464745218086) (lf 8523849851) (lf 8523849851))) (node (node (lf 417827) (lf 954873085252239432) (lf 417827) (lf 417827)) (node (lf 114912455614601) (lf 9372026945722454507560) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 107761266884616) (lf 16577847527) (lf 16577847527)) (node (lf 3178773) (lf 130857453863016) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187370119) (lf 3424599) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707655931444491223180) (lf 1134990677303197720) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131956429430990) (lf 1080969471202000960) (lf 131956429430990) (lf 131956429430990)) (node (lf 69826572574827) (lf 114358739402766) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058732695592) (lf 1117002666804314140) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 16711885001) (lf 122606285078542) (lf 16711885001) (lf 16711885001)) (node (lf 16712114419) (lf 1062953976402378814) (lf 16712114419) (lf 16712114419))) (node (node (lf 1946378251) (lf 1597612) (lf 1946378251) (lf 1946378251)) (node (lf 869299194305052832) (lf 8855337962174994251806) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1013431976446263456) (lf 15571083368) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 68727329366077) (lf 1071960077219250236) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15369347237) (lf 1144046259834699888) (lf 15369347237) (lf 15369347237)) (node (lf 8560262142083443753096) (lf 1117002670294368328) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 7674512144379207122956) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359007)))) (node (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 8855148807692109463576) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 138551351017536) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 1044931879969292300) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 132503030833321) (lf 1116979577059786780) (lf 132503030833321) (lf 132503030833321)) (node (lf 9002984002601856041108) (lf 1008916274136842312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788341966) (lf 130851816718356) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 14295441557) (lf 107213658325020) (lf 14295441557) (lf 14295441557)) (node (lf 1126004373065187482) (lf 1080987063388209180) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1826971) (lf 130856850292846) (lf 1826971) (lf 1826971)) (node (lf 16712130803) (lf 8560036937906308562980) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960982613777367054) (lf 16107724912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670170696942895236) (lf 11274911784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1044923083607834632) (lf 7047258149) (lf 7047258149)) (node (lf 140204578889919) (lf 103366441533496) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 128105521225897) (lf 1144008873553674264) (lf 128105521225897) (lf 128105521225897)) (node (lf 8781650092016033906830) (lf 123159127523406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943787) (lf 127552744914956) (lf 16040943787) (lf 16040943787))) (node (node (lf 9463480452) (lf 3391859) (lf 9463480452) (lf 9463480452)) (node (lf 16443187379) (lf 113261241024540) (lf 16443187379) (lf 16443187379)) (node (lf 1777815) (lf 9371900865823608832078) (lf 1777815) (lf 1777815)) (node (lf 132507192074417) (lf 11141382182) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759301641) (lf 131954482479132) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980123837) (lf 9297915704756752678942) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 1071979318270083114) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554793) (lf 130852890460196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 123705863954585) (lf 954868685058244672) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874309) (lf 8265042157312772997160) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 1044931879700856840) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 129755123646526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292621) (lf 9150449835259330035736) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223437) (lf 139654083887216) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091627) (lf 1071953477867782158) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113260302033034) (lf 3391869) (lf 113260302033034) (lf 113260302033034)) (node (lf 846777896962130068) (lf 105558217064476) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8120967257) (lf 116010289004552) (lf 8120967257) (lf 8120967257)) (node (lf 16577880243) (lf 1098979474886524984) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307817394313) (lf 1080971123556745246) (lf 119307817394313) (lf 119307817394313)) (node (lf 175926223028284) (lf 131951999451166) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 1062972119954849848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833147) (lf 129753513033766) (lf 17114833147) (lf 17114833147))) (node (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 1409100) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 127552476479496) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 134156391448686) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 4228210727) (lf 9371900836136794882072) (lf 4228210727) (lf 4228210727)) (node (lf 1745107) (lf 7822347334334842257472) (lf 1745107) (lf 1745107)) (node (lf 7584211023) (lf 130851414065166) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 878294296514854936) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 116553870311452) (lf 16711688377) (lf 16711688377)) (node (lf 761931) (lf 122607358820366) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 1062957274937262148) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302683) (lf 12886237248) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 1144001175227039774) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 16376389748) (lf 1925349) (lf 1925349)) (node (lf 14020088513050138345532) (lf 12752126014) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127004935774343) (lf 94568200765464) (lf 127004935774343) (lf 127004935774343)) (node (lf 5302214667) (lf 139649520484428) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 96767761809420) (lf 132506789404841) (lf 132506789404841)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p42087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f828adc7230e3e1662862d0c50335456619c878aa2af151c8aac7650f15454e417883711da222c3fb88890336140c2b150c1a18223aa462c8c7118945463488436a29f15641a981b50a561e92892d1250fed45363b487670b31447e24187670dc11ffe3ff911f06bd452e2ac876b06aa1eaa8a4c47f0939451e41b90d10339451623f8498a287222c444514188963e2a852c6330d6e429289fc7ed0fbd42ee0b981292176066a89ecfff028d44ee09c808d875a1342045c08b0006023289cc5470f15436630390d88ea7173c2d68752a26f154c066819ea26b030c05c8e2aa26712a42b15131913a17e2897c06d079144b637b87070b31437e085847b21bd44ae1948eeea2531a243468598a24f13ec0b450e78aa2439a892c8ed1101439e2b1888111da1fdc47590e6a20f154488350e98a8643a2886c555221943b626d847b21d9448e7f7835d2243222488fc88b106d447608282dea23713dc3098750a1df43bc43551199102445e47688eaa22b03940c65113865242f2888c8811fdd43a61a590e8a21f13842b1510d89da15142b9510b8f2e23ac476882f06b9442633e8798a20f14d485e90f111be129c47088830ac543862aa90e0a20b0ea41fa5103a0361df2880c8e111bd43fe4418feea1fb02e43288e08a1f70f3487cc86b21ef2384423486d91a221b287ac53d21e711ec26a8491205a3fba878c5510eae42f43cb88df21df238447750ed8922051c875c86b11c21f7a874c5510eae42f446f88e10ff223bc873c19b096a1e5a872c76b0e42438e2ac83510f49438627990cea1bf124443688d10fde063a86ec5cf0f45436e3be85632037406c46f50d98e4215642fd85990ed21a243d150d78a1a1df286ac6e30ef9434e37a86ff0b31434644587fe8fdb23843f650cf8a8e15ca866c4cf0e99432e03280f2a1931cdc863c88911162352862c35d21871fdc860c8ed105d42fe2ac87210f4942f63ab877ca177063c85cc7f711da1faa85bc1331fe519ce2aa8672a16b1c84859c70909da1d320f3c03103cd42c62019008a15f177c2ee84d0a15b18fc34c420783b6177c10350ab91aa1f9644587e4a15316b430e50a78b5e187281dc5b120761882852c5ad0cdd41ee2ea907aa0eb173c12540c58b6a1e2a061c0c3000a0312403d075100d417e2ed863f20be0822851c63304f542862ea822b1155427e06c805909a12dde25d84bd16ed20ae457882aa13b173c34c509b83be080a84cc5450939425e27b86190e9d4256053825aa127000c06c484190fe2102848c80f1005423e2e485f8a11b0d9415650858d4a4212838c6a520e1422e1d6801ea113025405d508786fa122c1c845a983a216a40f250858c4e195a841c6a30cd9420627584d0a0ff16bc30f47538d6e187a103c061040d18f6021863c8e971d2c25e8752a0fb060c0c0801ea0f7016c10450798b1e1a623d6c7ad000141de0c0831e8f5f1ebc0005075918e20a2452c8c7114941ce275849c8faf1f5c40fc8d9103d1f9e0a487bf8f7e1f9a838c6270b8a195c3c8c57b1146236444747898f12145c3c843a187020e82837c5cf0c3d41b62e7861c9157016c10247bb8f7622aa407c8d9101d414e04a841120a6094a44cc57b0f762262835c38300ba10d42ec83b4a0d319b4833c6350c6e14b2830c22303b2419c0fc857d0afe4182833c003000a08142c3825aa0cb18e412d5063870201142df839c902b236440a5061840a417e006825a8f9321fc3e4505d8f8e416e463883ea0b3076402285bf03f1415e4528893918e201a3d9c7b3112615ea82ac63f04b5414e32c881511b2228a339c54509d215c2338c6710afe19ca657c7cb194f23b43fb40e18b62186a06fc0df001a038264eccaf193a32842248ca6993b118422a8c9ca0a30bbc1788a26a09f0bcc520504d9f46412e7d7835b1f7532be233845b089e32ba7eecfd91fba1a947ef50498c3608d42d6827aa08f02ac29650458dba16bc38950438e2e1cec5bcc361119e23444194b778aaa15b43d18527086d18963128b3116f217b45bb4b919172212a312c625167a17ac59d46258bde17c45c846238c4a15f431150418aaa11fc27484d0a07f15542798572a017155c805503d8142097c05e503b87c20f4426850398c7e1a6a320c64104b540de19190358ede1db42cc50339ff606ec1fbc17d003d0fc61fb84bb07e118f61c084970b760e8231dc63d0c7614b2818c4f902d540be27c816ca05b220c815c8e110d540a60be80aca04f14f42479025831a408e436902191a21fba80fc537031a158480ec7ed20372384441501987f6105280bc403087d40560ec81db049521962ac84d10f3e14b23dec7bd10c9404e278855508d6402428a856ea02313c423583a9201240341fa84010b9e185c34c500f8602047c0b544af896a12bc3cb500d8aaa11ac805c3a9087940261d490078aaa11ac21c50058ed61e9a801c7650f1d1a7e6d78db9042a36fa34ec69f0b0e1a72800c1491fff1fdc47687dc9ffb13ec0b6431d8f2e05be3ff888b11e905960b784bf02c90c6e18e852b06353fee09b817b03753fe62d7861a9fef118405c80f09feb198c33585989fe705fc0da4ff1860205aa7f7c54d09aa14c42b14fed8a66117c20a4feb8a9a11a427085669fd314cc2a6845f1fcf13842af4fe5813e028c2964fe383a2079a7f0c03b017d) (q (ReplayFast.packedGroup 6 0x480e0378be1019e47ae90180f3109223443e751cb884645b642e87ca9c3302e470c50a58a82472a7ffc6b5119e234445a449d893a2f923fbc4ed22d9127624e91eb0fee13542708a390a92052a3fbc84f17b612743fb817323d62e64381876517da42fc1a290a509ee154c5ee8a3500e20bb40948fff029142963b287210ab21e8c3a48339214a1e223fbc34b245228d224ecbe523d61fdc26a870309f612745f147f7a3d6213c3fb8bdaa4471c0c3a651f98ea2174c26851f1906e0d8a3fbc4fb0e061d9419c8305093a2f8c3fb8bed11131c843a647f78a6e154c4b9897723e22f9c2b1888511a22124444888b1176220c4708853110223b447587f702e60d2c873819b033a142409284b3096a031c3cd86750cf62f842ab91f92446132c21f85150f1e48ae5ef8647243a1062911c97312ee47c45f3874f0bc6488a8fcc44108c647e2911c5570d6a191c3c7851309a22f7c1d48bdd07120f1a8f5d22317c947261a5871705de154c09491eb23911ede000887f0f6d488e9118be8a45314dc0b991678aa6459a913c70f093941560ee9054a44b04a40a35223909e2f6c5cc82ef068e478a910c6b70f11487e0358148a43b02e45ef51e588f60414248515187524542427d1e50a8e052c42752178fda1f328fdc54123f52d368fe88d2909f479490b8b4d0a8e15545cc921d143207142b9857500d613c4427808b055e365a438c88b10e148765a68555173213d42b7884f055e2d1c061921b81723882427c441234a11bc5a28b49168e01bc90180b9109e03d43eac83b0fa9485e2a3814b242d2176476885ca42f2f6c5cc921705de2fa290cc34917d9485e909830d054a3dc2908c5510e2e4842832c1dd20c945662a3814b8eca1c0c8ac4143829612a40a152158dc64562909c547236b15540df91b4a42319f4359879b241f445c45851e586724792906c50d0a02063a905c14724134574419516d88fe45b2903c4530a6e15341fd92050f961f4447688b910ba221c21184a50ac1481605c844901e1480e2f884e300de0e9422783caa40322348ffc83906c547f635988b7917222da8fdc0b90325433625f90cca3ef1c8c2fd8748a3df13443a48613076947968f291ef1685478e2a691e2a3df2f6c3b2835502fe0c7c19091ef0eca42fc5f451efa3de1d941aa90bf061a2e6417781cf1dc147be0ef855902fe0d5409981bb014e096c31f9004a0e711fc2a4870f20e547965f691e517b647bc5a151f586920d828f9c3050e0647c63c491f10e9945b6380916ca3df47bc15283491efd47be8f78be4a323136c8c851ef868a05fc2ad8551173247d417582ed17d225cc51a84fb02661c0c15291ef036612745f18fef110223b447591f723e60c448fd8e6105123d8a8fbc2eb0aa247dc8fdc79b0e2a1d328fbc28f1cc1127623f8549093947be09984fb05d606b40b6816923de014408d820d042a021c7518ecd0c1a07e28fac3450aa22fa48fa8a352242443a8fac537068a15448fb81ad06c220bc41b88ed111623ac44485630aca129c26e84410f3619d48fa91f9a0162f728fbc2a5060a3b128fac55117c21a141b0882f106e23b444588eb11121e6c2538562a3e70bac17182e1023605540fc857d0b66080c34fcf47043e1a7a8f8c6650cbe456a8f7c55b03663ad402d8200a3cb2fb48f28bdaa3db0bbc1b051e5869247928f5c8ed23d320bc1b051e788da402a8f2c55117320bbc1b08837111622248c58be4a3c744848c5481d917220727ffcfff03354786085818ea3bf04a41a390c58aa643128eec47f0939476e38b875723b30d2488551c78e6e237e8e388dea28f154c066914706bd0c762a8831ca04305143f0c54101721f84810818ca3af139c2a1847b02161bac24891d5a35e1cda885c5512215474e371878aa37b11ec08591bca3a3048408c801ea39f17ac1e551cd8a921e3a8e5c0b9031946262a685350eae46228e4c7f711d6066c286879690d714ec43551c791c223328e2c7f31116239a435c7570e2e11ec26c86eb10d5470e29e810b025243b28bdd17b0e650c7618e819aa33715648cd51c18a2e146418f51bf88f646f63758490a2d7137c2a6853722d6158a8ddc19b2187430c1b051b98aaa46d28dbc43101bd46d627a8572a36743041af51b1868e0d72435c49110d621c4470888b119a23bc47387330f2a1a943bc51afa056233286dc54d09be14d486d51ad88f60e2424651ab919a1cda8d4d117119521d64768875096d469e39287270b3144868908360a34b155423884f10add20e641d8838a34723cc431c8b910c5468608586eb21d9467e3719154a33b02e420c519b8ebe1e928ccc06d0291465e19f91958e1e15243c551938a8e45528c8c10b028d463e05c8e0ca31b02e4704518b89be14dc2b151898f2e44642b151878ab60d547f9449d823e12728c2c4e30bd61cea8c1c551069a44222afc4dd08c6157a8c0c4830a5945fe2ea861ea2fb3f9400f4d1f8d3a347a8bdc4b10795455619a9154a2f312cc0a2517780da05128bac4bf22df156c8b7517389ba11942b05171898e133c8b7c34f1fe545b62a4849ca2d7220447688eb0cfa1e6a887c537221d44ce417883711da222c3fb88892266066a8b4c67d0d65426623f9098a2cf443c094888d0336200641d8800a2cb14ac3c551638a6e13848879161828e457e442915d91a2) (ReplayFast.packedGroup 6 0x49e625883c6a4ef1d7c3d1527587f61082939c5e3049d49be29b926ea4b318641fa924189961d3a8b1c4ed0e9645148a4860f22c5462e8a2914902420e728b9c6190e95458e021839ca2a719f43ca51518e2a1d3a89dc709229144ce3ab9182a22716c41cc471d83e607c41d0457b8e3a15ea879c7af0f8543a61d483eca09313b482450df8a8a15ca85dc709093d42163718778a0bf00d401c849aa0a7015c268504f820a127a824c5450add40ce8248622a04f153c92c449988fe126280fc5a320a5403e27d9240946f113c51b497b8a9a458a476c54d22a523862a990ba91b714f486f48d98a9a44ca468c55b2065233e23d90269193153480f48c789ae25ea461c53121e522fe19490e8917311b48a848af8a9a45ca0f3c5ab03cd22b62a19112914315348c548978ab644ea44ac59b210922460ee905e91170bbc827456789de403a0cec55303390ace2a6856683af075c159425383aa094a1c7c37d071d0e461be839083cb07440f241e983a207a2211c54f0845124623d8490891b11ec24645658a9a15923cbc5510f2d06862a981a08333154c0cc419f8aa6067a3ccc5510f311e562a887948f3b15443ce44298a9e10a2213c54f084d10862a78420884b153c21241e383a2078a3e9c88b0fa51fce44587f2909b222c42647b1918e1ec243bc8db10ed1ebe46d87ae911f236c461480591b6201242bc8b910ad1f4645c87d0896f234425b481391a2204a43fc8d1119d1b6647086d88f7323843dc485391c2214a3f4c8ed0fd1206e476881a905b20b44504843905a210a0bcc87f02f11f1643f87c48e3b22bc38e4823915e208a3ecc8af0fb121ee46c887a8f5b23643d6487d91b222b238ec8c90e391b6645f86d88af722542bd487b911e15ea43cc8970af521de448857a8a1f21f428747e990f2143a3dcc87b0a1d12de43b84b682f31fa40bc40018f7200023dac7b500011ec63d88000a4e317240fec1d303f9157e2a6855e8337154c0cd526f89c215862a68560a4db04cc0da479b8aa21e6a86ec55921b942de2ad90b6a19f1564867507b83b641ea84ac1dd212922ae0ed88aaa4d7176c81c464183ba1902802c5592009405e2ab901687330e041cc439f87020e7a370c4830dc1040e242810283f307640fc420983b608222bac5550ae915ce2aa85728ae315542b8456f8aaa15ba102c1db0409080e0ed82028403076c10044a188fe128224dc47f0935127e23f849e880b0e14202439b87020e6a1cec381073910e62ab84388aef15542bb43b587060ed212dc1dd04b510ee2ab843a886f155c21b443d8aae10f221fc557087d1eae2ac87aa8f4715643d147a78ab21e9a0dcc55b037106ce2ad81b29fe7156c7f941b58ab606d20dbc55b036d1e962ac87a48f5315643d452698ebe42fa88fc725223d42860ed90a0a0c309748304ffb8ab63fea4bdc45b12f5499e2f1874aa4cb13dc309874ea4c71da43b3868d21b244b43a55261815e03d20ddc55b0375497e1d584d0a4bb0e241e4525b88ba19447e752598332142c2114fe789c215340a4915f1fcd1f9e2708fef0fce223292bc6130e9149568d48736a4a700cc04152518b5e1c4c927c5890c39437639390dca49b197c8d3524b8aae0ea4268524987b21342452c55509ee11c42bb483f914a20fa923c8e710b3222c42c524590e2239a87bc3a520320f2487b8852a48716cc30f52418e420c1491fc74d0ea21bdc86c523da1f20f1a887c54d221d212e45c84b110960f2a39cd1af0e7146f62738543237948ee09991868ac715342b15239869a0c7291bc14921561cea91ac1bf02d148ce2aa81bf216d48c62a98129033548be33a922d88c61aca913d0c106c148860828168a42b17c439d520b8ec61d842cc484991a221228f5d2210e9544268af81429077199488447f590761fd28e4c18901d9442632f8598a1cf151c8d24c0d859e0b6c0b448eb91da15444758796981715548674c09a18e1cea5fbc55122112fd687384a9094e0c725f8c70317df0c143a54a3d8172381251bc06f23d525ee2f8806f07120f324bcc4ef244d211642e8844891f11ec247449d81720642153c49d0a8e052c153449989320e4c337484fa4160d8a153c97917322f6c5f78a3d109e12742a38195240613c4311897b17ee30342f7830d054e3db24bdc979093a213c0ca854717b62fbc90184f1054e188c5cc8a3d17e22fd42f8830d1ed925e65cc8bdb17de28f4427849d0a8e15540ca8765234a480c25e84e9146e0ce43c5878d0dc61bec3868c0918161e8c18686b70d763db42f8897b12f244a2605ca3f2386302a51bc49d109e06542a38bef240613a426991a517322f6c51e8765146e48546044a378696410c8e485f1146d480e2aa81c50ae528f617782ed1479302651e91c31811472e29e810b21d92fbe24e854702962fba8ddc55323753dd629084d0980712d439d4c018fda20c25fdc633234d2fbe5f4849d09ea15542a385730ade2fbc1578b9917b6213c0ca8765180611ac06183390f161e34386866f0b0e18745f88bfb1802037c05c80cf1bd13a5674a8e1f03123dd2601cb9905de188c5f88bf50be201bc7b6815d1b7d2fc62f68f9297df1104427849d0a8e154c8d2846f17de2fdc6018bfd019e0e941fd91cb24092fbe061849d0a8e469442781951732480c5f88bef019e02e415280df1bd1))) (q (ReplayFast.packedGroup 6 0x394961532583822fa4421c843168530169928b469087136c085853d02e604a490e818d0fde45744368147028a1244035806d0dc62e645ee82eb1809025e04b8be28cf302e40588001871e210c00040bd807a02f204bc09714722aec33c8a34a82f178c8b45415814e007a915c079003d19e65ed8be51fde14f4085888320561244371885308d2487433c88c8a2a71c0c3a548998b5a1e2233cc50b066a48ac3c440979576025ca0a46779132019c000409797c628d451c8abb17ca2fac5ed90e50a7a042c887888320561244374848f0b4e0df43f68881222e153423d8bdb22a606340c7802b0ee61fa404b897117da0bfca0b84b5024e04ac3ca87b70cf219dc43c5153a21e220488b8bdb0a1a2fb417f9417096a454aa0bc53d0216443c441902b09221b8c442915d12f60514035806d173230145ee541597c628d4a09cbe5221e220c8158beb237a2fa2a08c34d17e9503e9918426a81b14542b7540b867e1c0c1b99405a80a1e2290fc2f3243d5026050825aa80f015492954058d8a1d2aa01c129226d500601c83a0a7ff0e1429653fd80de03ca9fdc88d0faa03ca9fcc34d226d4fde2988560a7eb329c44088aea7e7183c3a553f1819a03ca9f7c5e30d654fb62e7914ca7d7133c0dd53e9a29a1e8a110c06b04414f9e32180ab04b54f9638b8736a7c71814308859897f71e342da919b17f61e9a9f0c5b50c6616629efc06b17314f7603582f31fcd4f6e43c8841071d4f663b5831ea6c7033c9b18424a7af18643a853d58a1610629e9c75722a54f4606780eea6bb033c0cc4c0580ca05049ae92a89477194455e4a39947628e42708c049477136c26a8a3aa79f1bac5f547e780d61f9a9e6c1e92797210c40653c99f06122c74b53c78d2a1a4c2cc53c58b6e0e729e1c01f278305f406a81b2a77f05cc0cd53bd819e4b9a9ddc48d257a10729dcc53920324af424653b7891a46be8d78732a76b0c040b653b38fd6329c42e9369a6d206629d8c3890bd638d48898e3e9c670e2471953af819a06729d6c11f09354eae2dd8398a753033473053a7868a3fca9d2d01d0ac54e8e8a18562a743027405e539f80ca05b29cec5d31ff14e6e1d48436a55f1fb488092aea733142420c539790fe212493c53358ca24cd4209539582e6063a926c66524994e4e38f86e0a72300fc1cd538f899e05a29c6c4fb0c2a0c2c3a8538b8a62135422b838925714afe95f8490a713016c104538781a2108a9c2c3390f1d18ae31587e8a2f701bc2f8917aa7071c843a8523f8e4248fa9c0d1250ac11e463c8865aa6ff1d7c9bec7210f454dee05c8e32a6f312ec266816aa6ef183c2cc537589f60c2c0b5537381020c040b253718b7e0e82822c2df208a0ba29b7c4cf02d94db64318886a6d704cc0b653698966108a9b3c44524e94d969488418a6c7142c0cc5361875211da9afc6e317dd4d761c3848ea6b70d1433a87aaa6b313a486f535780aa091a9aac4f108e215da9a9c7ed03194d4605c9318a66304a40b99330a69f18543a5534d870e10529a5c5cf0d3543ee1c4853921f6123a9a4d1d509214d1e33a8794a68b00fc1ce5343a48a1de2982d30511e54d0609480cf028a4cfe8ae8860a67b40ac248533b899e06d2976c46d25d94ce630a83030e9545e61d280cf22f2218293fd27f092145e642483ca879b0f341e5848b22f14cde20c93358a121de2999c82b0f694bd627286e309420e1c1e692f507914cc60668198a65f106442b87f0a65b1864307839c8f0f1d943c353258ca24c92995c355264d4ca638483030e994c9e3b587a4a64b02e4720532390c61ff2046c05901194c863b2852ca3cb1b8c8f2531f8eae1e5298ec4b50e6d4c6e2a3856ea63315043f68853031a4c5e2858414a62b00ec05e5313a1d6050a988c85d222e1084987c5090f294c362868796a61701fc1ca83eea6131664983c4010d1610da982c86308494c0e9708fc4a6031d5c97fc7170f290c6618c852ca5fb03341a6819f02de1e5a97dc03501094be63df88f6a5ef162438950f9a1f21232813c0a720a921863fd8861204d4bd6259873102914bce25983c8a5e31c5c3cb52ef8d0a1e6a219c63b08661012976c3a908714bae20886b0a5d31c5c8c452e7874a108a972c5f525c721dc44e52e180720e6a96fc5eb22f54b762668438a5b743440cf52c3a58621a296cc4f30add4b5e25d856ea04b150c085902523794b561a69228a5a704a40b98198a5a3329c4408562a59f0d14966c17f03754b2e3ab8778a59314c43758fef205b40b424652c78a6e158c0b992c591024b0e6538198a17342e40cc52c1891e4afe81588830ac54af642b886ea577109c8d18798a573123c81588830ac148f629c8389247a123a3dec7bd11754ade09b801ea56b1c5c959c7570f2d4ac60bf81b2a55f48343be52ad8ca21ac2955c4e105654aa627b8619248349041f952a791c61df2952c7150bc61d3a951c5bb07394a861d28426a53f151c2ba51ab89b61bac29d849121da40ac25a91aaa53b13cc2bb529b8a16108a94cc59f1fc54a5e09b8102a52b176c10452938e1e4512948c6470f114a3e3af87a6a51b1edc43c528ba462434447a92898cfa1e6a943c547250b13c42b752838b620e72601d15d10fe139c6019190a503139c08591bd24ff43ac0a25279a4f21cca93ec54509d215ba93dc6510d59) (q (ReplayFast.packedGroup 6 0x2c0098083123e1ce44488f2c923f25bc4a3891f222a23faa82c2c7063552e626f94b90565540e45b8886a97352e44435501876e186aa6ec1dd066a077c18d50258b6e16ec3c44daf95ea17b45544da9956617ac55447399b5208741088dae83e70cd4a81919b0e4a1c9c0f990250e1a1e247fa87389b5353746d454ff8142424e84980bea04b0cd43af91949e9b1a4423986d483e70cd48cd87270e4a540ca8081f29b8f02e471f4db184b6529a448c891043a08446d848919e9a083c6e341f383e6540c3af833529fd07ce44895032a0a1d7c8cd8335113215fc26794b5212a0c5c154902503760bec2a383750e1a07cc0e382e92a0f055412555058ebe0cd43d386bb279d540e19a919b0ebe1e9ca8191a683cb08440f24891866a1d7c3d388912a0718cc31f94a70f19224619a919b0e4e1c948d388912a033fd49e748918ebe1e9c19a889129ff1c34a53878aa9fb001400a8122a9f7000c0078122a9f31adc85454f7834a029406c473986b20ddc1b982fd012d0ac615883350ebe1ce4a78d1c10f191ce63af87a70c660cd41588739296953960aa80828e730cd48cd87270e4a1c543af926929e21e343c586690dc61c3ca7a94e503ba09847fa837305d60bf44b5899f131e26944c389070bda14e439c810b125153d617d829d06e553ce13582d306e553c619a82b1238153be4b5899f29b62692a76c2a305f60dca90ed21d157553ae3ea888ca9d306f40da54e7817203d2a72c2b1066a0c6aa71c1c31815538644c861ca9bf01d400f54dd842e3c6aa6dc4df0bda30242b153898012002c8d341938bb64e220c5c18b0a06064aa6cc5d10e51535e3c99445149d535622f846914e5534e26f8562a9a3109427f8560a99f1e9c3d487272299533630b9430a99714cc2b054c981ae035400f54c7807e531604e80bea987028405f54c18daa10c436652e3a5c617da020c041008a126aa5fc58b0b221a6aa5ec57f0d3552ee10487270bb61eaaa5cc8b70d6152dea1a8882a96b0c6c18f818304b552ce29a8560a963077c0ee831a8a0b1ff443187fb0aa6033c1d284b70a0a108a9a9d3530ff152be2738146a95b142421054ab9fea1e32a54c17f038d529e28b8519064152963ab91a98e6e46a43ca54a388620fd2a50c003017d527e8578208a93b02e422d80ee9ff73feca4e81bb11a214a41d88438a93b133409c84392937100c00f54998a5206eaa4bc46101723872a4ace1b03123dcaa3fc03b007e126a1fbd47f037206dc09c83f6a927027406e545d88ca5172a48c7770831438e3b590e2a91f17dca46c82d1019522e30b86d2a9130d3c0bf831ea90f05fc0db5485897e13341f95483869e0ddaa40c5bb07e551fe0bd813703694afe29892bea7974f2c1c7529782f64a5aa3ec34f036d43268648562a8f704a44bd519f89aa14f422f80b90ac22324441850b10a640ac20c919f092119e605a8678a2e31dac8b887a4a8f3220c8875477886211daa3ac0a128e700cc05f5471888a51be1fd84249beb02e41c48df4a8db19a43c6546b819a03c295bc139256d51a60948a8ea6771c5c56d514fa67615cc25e84bf229d4cee28c851706a64cec1a987a4a3ab1bac8ea473989b21ce4248546782e648c2a07c3891e0547568ea848c8343034ca0781a0a77714e41c493baa6830e949a0546591261f1aa31c66904f903f607e813aa8c317ac908545f8cd209d289ec129227a48c2a2ec06d1fcd516e8d4873aa68301b49a054598a02158aa2bc79b28ab44642b054538a721242a28c3e707aa1342a27c5d30ba21342a26c4d509b6135c533543590a6106295ec53908324af424848998b5e226251cca390ac145868b08fe89aff1c5ca1a4d799af21ddc6bf544b8712123a922d2452179190614e8640a4ab1d5c92a8796a8931c5c62854478e6e431c2b054458e2e294aa21c71718b15106273887f22ba1cec25a8146a87f04a45b0543d87124ee2a1dc46f0ae941961339064a8730a7413e543784ae1662a1ac4d90dd614ec9a4543389e215ca778c3891de150c61d4846d07e950be2348564812f025c5f154138e96132c38383f527bf50041f6524d8f4a1e9c392924d22524f3e3868788812f025c51a50b981720e2471a48438be2377a04bcbdb012e070455d90b910862d0c88a93cf17d1025e04b8a34947323ac4404097a82628e455d93df012d50b6179941f80d6050a87fc7ed21fd4f7e5f28bdb283e071c9ef942d01864874713542d97d20bcc5cc8335054650ae1a78372a853117c05c88c8a7bf042c1758fef110a457417d93df0285509e085897a812f025c5f3542586e61aec3c454139576025c5ed94131469508e3758736a827504c5f3542189ee184c1f65413a82628e45f2941f821614f47f78883110a40ac424915d09221b8c17f874b0bc618543098b9917ba119403583cca4c71c843d292630f51507686c874aa83717541044097812e2f8a945c717069a4a2a812c75f066a0d445fd9154812f2f6c55d9025012d4456094817309b6042c29e927f092221a44398ca70fea44540cc5025a04a42e451a519f8dc64a4285cc1c11686136c08585470a7a04a485c919f17b942e6094817309e215bc90e846b031a42e45f0519f80da467c93f50b9819e42e2812d02514695066880877ca64b1fb40c7502583824c945a18beb025205cc81291bd2502) (ReplayFast.packedGroup 6 0xa8434e865b19b2336c6b08d29098e35cc10f8d0b19d1131e137820b0baa081400985570ab21a740ed851d0a3607dc135861d0c8a44b4263953499b7350467d826f0a3e196c2ab855905421a7466d8cfd2a82340a66dc26f0a3e33ec32d8291051234ec1b48d1299b309bc28f865b0aae1564150869d03c2336c66c8cdd19ca086c1448d3c99bb09bc2ab855905421a7466c820b0baa081402a8cdd043233961448d3899bb0a2466e4cd9841633646b0465b8aae1564150869d04160974130825f0cb635846948cd9843608646b98d1719d1196e69685570aaa33646af8cef0c4e169401481e9101a1eec32d840f08ee357266cc20b0aae155410d821919b2015410285d519e235c401486270b4a07a440687bb0cb6103c23b8d6c99b3155c2aa8cd919ce00a431385a503d220343dd865b081e11dc6724cdb8416340467c821b0432341468b8cda99f7350413785570ab233fc150869d19f5340e67b83691a0533ee6988cfb1a0e34cc1408d3e99f733ec147828319f933ee67d82891a5d34c612e8d311a6a0a3c680820d19f134c66998d61041a34a267fcd4104de33fc6a18d31042a353c14782811aaa354469b4d5785760c7a263c51d098e352615b86e09a8b17541014d1180b6080228fc51f0aae156ca94451f8a3e34446b54d198c4e1962688cd110aae15641488d19054235f268cc55b1a320d241a68b529a3315642ad8b650aae15641a380d31911344628f8d111a920a1469b4d118a3e54ac6ab8d310516352228fc5590ab6147c1ab4d0f806a021a28fd51d0a3e09bc6a283691a32343c105821b041a08646884d45841654446938d430bc6083410c8d451a6134466a28d109a170154100451f8a3e09ac6ad451f9af2147c28e95231a1535e612e8d5a9a8b33b402a82050baa35da68bc0551a1b17541024d0b9af235a2195cd271a9e0844698426f84de155c2ad95432a5109bea9d833704de02bc0f5829d05f609cca8a8d0b1a5a545c404882b1a8a0cac0728ce086570d6419581891a2e34340aa953eaa2b029ca8a5545975a0d3459755438aae156c06880cd1669550614382851a0d54761b38d22aa2b155c2ad95152a3a0912a9fc5550ab6071aa9ec35b1a3154ae6aa952b1a9154eea9b8d22aa73137463355378aaa156c0e55535840a004c2cc55338eae2fd2a98c22900aa54be2ed820484df0cdc1374d7d8d3a35f2a96c04d03f9549e38b8db29a83155c2ad80de99eb17142fb426f9ab609bc12f8cf484df356c1378d6b0aae15642ad952705420da406f8d1f1a820a2468555278ab2156c1ab426f84de147c28e8345064254b42ab85590ab6549c5978b5916ca1a141a48d5516a635446ab82fb048d549e2ab85590ab60d3462380d32a4d54b62ac826104be54b41a68347175a50e4610552d8ab2156c5978b6528720d245a9552b851a34c4a8a829119fd54a606f8d0aaa3f1a8c9e84d578aae156431f951e9aa3155c2ac863f0b9e1a82137c26f04c633d25e7c1730a6e0632137ccf504e209a46a8826f1a8a07ac2ab851d0ab61444a94952b058e1e3c6ab8777167e033c5e7552b8a3e1474191552984d2155c2ad952781be33faa92c88127ed548e1638322aa431d443a685fb22594fde26a93f6aa3f176c350551d80a2036aa8dc6a30d3954662ed88aaaa2f00a40f155158aae156c053805b01c55446a888d42aa2713ec3a855119a9e086c693550f804a3f8aa86c06100b610e2a85c63904c24252a84c5a529e653e682b8658a91f17142cf948f29e700a47f154ef87be418aa6ec6850f3152d61d2844b0845509601994c4a7a318cc33653bb89da15243809144a6231a3c1d78436a483035481451a989ee4902838c44927a1408e248902321493d4626b93ba9e5f16b42da874881ff03fc052801e9e5b1374a594f1f89ba0aca6e3c59b20e136ce26e83a508961a141599311110136c602d94ba9b57138c2f59396884323cc47a886322861084252856092df183c3a748918e9e05ac3c2c0390b620f941ce40bd84c602f2158c717235107ce3af833529ba07cc00c859105621e343c4878511220dcc1508db091230afc8e04785a33649a419a94dd03e61c9c3c294e1134a25ac00c800b017e267c4c389290bda371a3c2c335056253740f9875f0f1a164400c94f51b610ac6a6e81f30b22160c19a87850cde53d4a6e81f30702466c25e84cb24d21d7c3d3872729f21e1415885830b2219bc19a801300320e142a3896f099e1464a74869b123e0ddc1b9815d11211e164b782b10f0a0cd43af87a705fa50924b7c2b10a920d644b78097056253740f985470a5e0cd48cd871524d219a448f837305d60beca77899692df0ac4a6e81f30b22160c19a875f0f4e0ddc35d866f123f0984a5342b1a33612f415894e329ba07cc1c2875f0c8e164400c8013066a1e9c33a8727099649a417e837506e606f435d869b01b210e4220899f134a52e44cb489181b20fcc23c843885630cd43af91950ebe0cd43c5889129ba07cc158899e912353740f98591066a1d7c3d386bb0cd252d415f837285630cd4934855929ba07cc1c2919b09861d7c296817f0f161b8c00585910b06004c15887270d4619bca7994f5040a53844d288910106247c2f68947928e3cbc78f82131b55251e4a3820d043236ca4a3cdc9041e3d42448c013040a1b8c15f831b04c2)))) (q (q (ReplayFast.packedGroup 6 0x57fe3af946cabfb1e343c586f91fe957ee290843eabf308241d785db087d57de8578204ab7715f4add55f58b1616543948daeabe7091483d824e9adb162c1c18591070a35b29a4c4d9269157c604e95eaabdf142420a55ed84c219c2af5c05101b128ae0378a2aabd30bec14e837aabcf17b478755e5a22e1e6a38ec3df07ba1c729b8c04526e1578e1cd839920c600e42d8824eabc317c40378ddeabbf40941cc54e1a1ba5382263c06b098d57761f48622abb707ac17455d9a6ae01e412755d782524bf2aeac6df0e51574e100820300be42baae8c4e921324a8c68f55cf87be417c1ce55cd83b20774139441d849e4f8c7fc4417882e13fc20e55cb8bd63f2a7fcc24f048a17547fc55c994920bcc5d155c7862209d2ae2c5ed0d6950e60f59438ab8756fc2db852d0ede19b2941c3dd250546fe26c91beab8310ac29655bf8b6e18dc3364391806216ac1c8884110163f8aadec6390cd956ee2c3866cab730a841bd55b78eee3f52adac0cf08453f9e028808294ff1d5c7f34a6d94fe0e2453655b384d619c2ad8c3a9087d55de1239577049d56be2dd95ab807e0e82acfd5ab2b3d3f9e7f392b4ab5b16d42db84a0ab5716042c7866cab530fec222868508421e6aad3c68501a251baad2c445299555ce38b834d2ae5568e12a8320ab4303640289430ab3f16d4389559da2ba487aacdc75f0f1956662ab83a92101565e1a89004ab2b093c9ab80332871564e0688e76a6af4d5c127559180da30aaac7c2a106e556363308598ab1735040f59357a6ae02127a6c5b11e9a1b32ac4c21f01e5561e1a88374ab0b0d441b95583888a320aac0c71718bd55fe4cd899f003d4d861f9936107e155f6063843eaa8f0e247e24407a20240ac29f84d90dd612342039546a05b115c1c4902d0ac1432638b90c8aaf710ec21f83a908f1411e2ac876b208e0c82abcc29d06e1101e2038778aaef0154104557583b20b7a24cc4eb093155ce6818796aae314340ce52278692489c95a556f8cfe55a43de86b0aadb1c5c33e8ce9869233a2ab5c4610cfe55a43de8d2eaad319fca3755678006001406c556589e211ac88250c3819a0d1c861819eaab70d2caad84a92085558e1fd80cf03324c8c21155619ffe1ceaaafd3990efd557645888b3222e214c3cb93998a024e62aadc71706960d848dd882f0a1a23aa915d3e309e211ac1d483ed07ea00e491555598ca21dea43bd2f10a1a48c2327c64f0c9621daaabcca7222e067428692f0aaab139c178873a898f139c26348df91be1de2aa9c717184136be1c1848109a136a66d785f11b511c7638e824eaaa30ad4aa844b9897213140b355518262040a9c7c4bd271d553e09a8062aa9b0fd41f7954b8b620e82aa4c0510066021aaa3c47b0a721ee249bc9371272007aaa1c929124a007a87cd0f9078d1cd639a84a70e79550622c85eb21f554fe8d1946e9a631364698553d9296253c00f553792c2258c00f5535826a01dc0b3552b89e211ac2b855298a72512aa52c717294912762a0849ca43f139c90f44338a2a10ca87dc4d721f548f626b923ca9eb0d1c8a34d438c72350a6a0c2fb1a81539601a94e4a8170cf4a7a41e58b3e07928b8c35522e14e5617f940aa61713ac98552c989aa4b22994c4ed26511b6629b939488fb11f436c48bf82e622faa91c33f20c90e7e2dd839ea80f08a4a0354e9826653a2920c403248102f605080bc911313cc44448b98ab222e20f3c1d103cd21ae2a8886aa573135429892b8a68704cc9a14d1f89d2347aa71c4f529c5453e0e0914eaa3b151c96c55158eca544619c9194a96b0adc88f51a18a864682a56c67b295a1e62a4dc75706962fd2a10c43d08760ec4a4d53ad910e22dc35a537783864d629a1c1bd22dd4bbe3938725229a44a43d3508188fe4202956c52d086702a4219523785d20b7c36e87129aab117c20e8d5527ed44961fd94b4a1d33b241ad8ec4a0cb1c0c3c44fe791de44043bc4d7d89d215148a24d79867a0dea6b9c3811ae313bc9d64d318dd634c26b6c699087d07e611981f89ad714ac3c64d618cfe1a144fb4d5f896a066a6aec06b1fcd355e151837a86270c4c29649e18eca1e324eac9e1088a115c4ea49e193c2112c4e94d5590ae221a6a8c66906861e2239cc7391b7e3c9c1078f469a9f0e041c194209a8709843374d4183d60a741274d3f8276134269ec70309f60c144444d3b93760e244e049df93da277c1c489f09a730bc4a574d37866e34d60f582e09a674f4433686350f4534c629d9343092134be23092ac9a5311b48744d278cea178c3664d1f8a8a126a68ec0b9168d0e7e24b839e91b7180c9bb478189b6236a3bdc77b0a021e0268dc4f5219d344e0b995329a0f1594892819c9a0b200447b92ee9a071404286916699b3351466c4d01807e33fe2db83a099fb019407a4cfb858a0c7a67cc209049533966728d1a99ef077c0ee832299e302848324cef8dc21662674c36121821e6a673c8ed06c13396a9e8d1c99c3348c1ac953685970b2c6ab4cdd8b6608ec01b81f8845f08bc68b4cdb8f8a202a66ccd2719c208746a7465b96da0e245b3426f866e09ba28fc2c50645131e094923684df54ec2ab855904de131c6ad82a106de347a28ec5db0405131e1378d5b0aae156c1b2836f01be33dc1488d1c84df356c67d8d410a3e09bc10585570ab2) (q (ReplayFast.packedGroup 6 0x12842759062a5df4bbc3d2535b8e2a4d6ab61d10b2d5e0d72b60c3470ffd5afe1788a4a873f010c1cf56bd85e22802b5dcad107122b32b5cc4bb0871229e41588a6a45b17ac91656b789364a8c8a45367874a3c7c440885d26cd5ad62f88f0ea7474e8c41b56b39b4e3acc1078ebe830304540c04eeb89be20bc41b911722863baab58c30104955abe41887ed24195ab6a8186b2ad571c3c84c56a986b63b1ab53c5ed0d655a968748ee2ad4740941d051cd8e1e4732b2dc1292cb55a7e28b87a4ad2701940828164ad230624706568f866e2f6ab43c34d03395a061d28443079159de3d194b5225159ae2db85b52289586601d8122ac1b219c4008198aaa3031c21c51c5a38a1dfaa11c21d1d654d361fd934ca6f323c443f8732a3634ad487791b0a00304a48008198a2cf14d48b353738bd6309291ec45924794cd626c9422a5871bacb2c52798a7e4cd28efc35f180206428dfc12914a146ee05c8389119d2c6e58d8af907122c1a775d45925e106060c0955099cf0bbc5d541e583ca4244938402d9dd600b467382eb05de59545d58ad902e644dc1a391bb18ba03340ce87fd0fa23fdc61c51bba6aa4d6461c8c2b189e0e6ca07513780f6046c0b24ce799ce05cc1a38361105e329c9d74f13825246ea782c0350245230643d88c09dd73bac0168c569dd7339c4508ed59102329c757c1731d1b0d1c9d74d319a622942673c02d15b1328623280f28e7b58640ce42d98f260d2c16c402dace61cf40168ad28e7b1cf4b3984df2cca220c81585351942041408f91bf15a1328626f9665111a1f5465082eb05de05940328aa526e659ac5654ca19942137cb32888510fe2b44375931d2185328626f96651102329c2778ca105d605a40928347226d328626f9665111a20e41a383608e7b00b4673817306521cf48ef8a4a8e7b339c194873d09be599444688391a6232848288a35066e0a7c7634d31868e48a2673d62b14011f5e2cf81e88e7b00b439e8a0105e204a4273834719ce2b4a39ec3291dde0cdc3388f152d2e2f7a016c02d06961e4c1ac819505b30d5c77d40f988d63102016d67709ea00b40ca857708de0334b43402dad225a7c24396812cee04f424384d90dd600b4193876b09ea2b344928ad51576194416c81050e7a15c428c87d71a620204552846101f134c608a811b2a9a1334845816d04aa58323ebc4871e0a2b2a39ec53b237e21a442e86511a621424375844124f22b2c2358acf019e108c25992c285b32b5456684f52d1e1364243872b24f22b2c9bc8aa501f30bbc39e402d8e565a4c5668ad50ca23bac78982db05860b647468ed51d5e00b407c81d70fae043ab40d68116115a8619b8becad3f0ca4b4ed6952d37030c90e8e0cad330e245ce56978ca22f9ab4ac3371ddd5a4eacf8671066e3bb2b48d3592ce62b42b47c4410aed5a361808ee0ad1709541915689865253d2b43c0df1ca11ef633f87bcad0b16ac0f456838e2a58cab40c72b16522c7432886eb1e2a567c78c567f9fca1012b3bd62b2ced59f65658443159d58ae178962aacf7016c06c5679a8fe02fa020c39520be51fc0208046acef59cc50047ff8ffe066ab3acb770d2211bc28a8517086e132c3d1567386525972aafc6510a8602e423081910fe21fd442b88e92abd599e4409667063959c626f9664a36314ec8df4ca1865246c25ddcbbb194217c45e34bbb8bda17ac5dd566f85e244f2b36c8d906bd59ae23293f0acd313d42b856678a06158ab32c5350ac5511e26f94468f7b1acc3de8426a3770d1c8dd51ffa3fe235a98ec4a92639598e1a3819cacc314fc3bf965f8a12104a9d9c0cf07f64ecc0c8565d82e653d2b2dc173068e066ab2cc45924f1477e17891dea65f02e4997849cacaf194458f565585e22942b29c2ef29b5594635a87d51179593e1c48ffeac9b1f54439473d8bda1cf293cc539071217ac93c564b8602576a7ffc4d90a72123239ecfff0e79411e823852cabdf21a4437911710ae57bc3cb56499c4237140728e60aab717c4aad54cd81025332b23c4b516f1555e1778ba4a90303341a69556a6f313e4040830103d64de491b82e9208a5202abec3f92af959162db8398a4f3138c93c56438e1a1bec2cc56418dc6191c3c3563f88de49f2b10c3a908d613c49ef83ed0b7658843c753b789b24edab1ec4f12c7711ac2b7563986c220e442d5279891a21bc8158b91119a49e2b1bc5ed0e692de65bc8736a08f1dac82383210c87190c202563588924062782c4590bd60e2478256338cea1ea253fc6eb14fd58c62248422a77b116c1fd93bca13313a484c562f896249d2b16c4f1075211ac1f7562b8252430a845c383211558a622d80f4a66f214c8809336aadf1f2c079544b88c255ba91ec5390bd6512c91e902b096223348c256278f9603c2897c45b225d5896274947f2ba157f690595fcac47143497f53df88d60ea427893df2ac958862db85ad07d9587e0329564ac3b20cc1b0561b8bc6092ab0cccaf01e13c1677e91131e094b0e69891bf0a1a4b0a425c84b0fc52dde348846f28762ddc2b756158aa65852b0bc67f1cfd58561fd80cf0892558c0cc84ab0f721fe2b09c6e31af958462d6861aac1f0d2c62c560d857a0c8ab05c2e90b6a48dab04c6eb0ef9581e1ab8320ac0b1c9c3d55603869a4ad243bcca7222e21dab00c85d0851) (ReplayFast.packedGroup 6 0x1fe43fe87b910c612ac21457b58c2a1d223ffc17306521ffa5fdd7550a8e1d945fd41b9837e48ea07fc1bf09ea03fc0dc57b385e255b2bd8c06104095ebe390932aa61b1c84ba44767a1b21d9c9be40ff81fe06d2893c30b212d23b6182912691b320bc47688d9222e129c98657ad8cfa5162bd5c78b0e961d342e8920aaf531c5c178910aaf4f151cbd2c6692d531d9419d878cad4b417cb5b55d18a8a417cae855ad8e0e16b43a553db86fa4f6a874d6a521d25aa476b4bbd8e421ea2532d5ad094245242759344945728ac0358bbc945728ac53257a388160f041c757a187ba0e62bcfc4f50aed5e7604a979b8c5a094abccc207040a017c26857979d9e39241478eb4af2b003400280869d8f3a1476381891bfd5e4e0738dfeaf2300340028082af1f1a9c68c578d8db61b7c17343eb82c60fac04547478e8e0f9c311578ba98e50941f7519989ca4662bc4c35303e55e1e0289492af0b05ec0d95627819e3cdcb135783838646e2989d3132a515e0642e8ca702e63d628f4c34b2ae247a2bbfc20f1e955df66e683c31f595dee200843ea15342a413e577988225422854d5bb21512bfe29885330a6e2bfa962c173258a1592bbbcb3f167619445994cd999b2574abbac4df258d341e0b98d06ada705cc1a696d2a96f0fec2228651296e1592bb9d7512ee353ac07850d5a1aa4262bb7c35502fe4c9c80284cf204e06ea863c4df0bd6157c863873281ff05b40b48051006a03fa1e2c59b0b920f1435585f6aedb08f40ae8082aed7114cb9e5769a3a24262bb3c051010a5d9600280dca08f0d540bf876b0ab2411a9f5d2ad27d50f2e25484b3079533ee037845b1bb90b5e16b8cfa9b6352ec6d88139037504fe27284b3027e0f2a8eec4ef23b901062758040aec7070c04b57618eae0d2c0b983290ffe0d7cbafc4b511d55d7626f82b2aeb7217488b91a2aeb314ec1949732ae1b1c8c38f859921a65c32b17d11710ba1a14b178794aeaf18e431a83209d6310dc21d83b101b13aae27d874c9d073ac4741848b1d555d563af9138aea70d0c83257518a66117c2b2442587f61124068842514f345b49024a6d94da29e2ba7c34925115b5e0df8133256158360409564a61f1194b6b51a3884e1094258930e99d31a1467444ff88a63cdc440960d09fd1e760cf819d096612d4285850d0852468c3ce574d88a65cbc252888126d15d2e067817303321ff43e89204837304cc0df81b8ae931dac3d157478046166c208974587860e3a112c2250401355e1838d5698d331ac634846719215d0e2a4870122a94e36390938cae834804a17513d821644f2b9fc5370ac55cce08588e0adbf0d2cb6f572d8c1a18048a656dfa22e329cb965369833e067425493689e6f217465396de894b1ff479b8863094a109a27fc565056613fcb99573d8a6a1592b9dc45326475c2c4409322aad3111cab444338a5210cab7ac4d52de954a626b9528aa6b13e4a9a51efa3ee47ba1e6c4e50799408e29e9022a2f7138c8bd549b8a6a526a282c44f0a094e5e2719396a4ff136c93f50f7888643da80fc1d5203d5ce63008748ae6f2204ab8c34d2ae14d1e1d184b1268e10fab92c0df1ced5c861a6867d2e495496229972f2a4955c665395712e4156d61a58c50a647033c229972b0566140c27f84a5033a4c8cada5735814e59eab99c4a926c555c60669570ac1b140c2b25363819e583421247ab819e114cb958565068a22043d58ca710ba19d49b1573184560ab2b97c4532e155cb60ce819f0a1a12ba78fc4651e3d5cae22985652e162202b94c8db04955066286941910615c9e30a875091d723ac41757259102516665391170f321e6c2868d5e91db0d2c417883711da445c8a19459095d5c8e175874eae43445c653834d095e4fe2b8fc7230ea15c764408564ae37236c1274bbd80da2ef2b8cc6010ea15c5e3ab877ea9bb0d34a6e526785d6499ab8ac8c10de152b63cd84b1295953763ab94dd25b623d425491432cc94b6ea6e88f501a64b6ab89c065255145463719150ae230d34a6e570f802600641c180d908715c36303874aae17217465380cf033e0674259929aae130bfc1b95667819a0a62b17c4452c5d340e040970690ef340c09484df0e2e21dcb3356f186025bc2394c5d70e515bf630496fcae0f13e4a42816aae0b03946e95703a08a093ab80c34723d95bfe5ff81eb17995bf62fe8598a7ff12049ff563785de58dab7dc46905655be60578cfcabcb57944404c6b88ca11a4635557583be55d2b7bc0772061406e80d877eadeb14c424656f388d2114c62056f1810240c2b77c06502d55bb630b83ecadd70a8412d56e985425612b73c34d25115b9604586230e715b762658062a6c75b749b156e38e2a1e929b1c45326c55b7e06796deadc30bcca6d52df80da4b7ab6fd3632dbb12cc21356db8bda3972b6cc6eb0e655b5e03680f2a9170a8ca4556d58aae4c448c056d3833a0a6440e87fcada3114c29985611102329c42e8f58a303166481a9180a6d3140c2b04f5987f6033c9b44f378ffa329c431888129a137666ec8f37041e3d629d2c70d0f0d2f3e29b93a5179d46be8d78490a26f0c0489b517d898a04d48be56cfa89e1872ad4c5332b51560e22e9582a6df12f49b756cd826204540b356cb82161242aedc3432bb55b26082818cad8f062420b56c5a292))) (q (ReplayFast.packedGroup 6 0x538c62e854305ea317c26b838930061b8c2468f5110de5a5c5c8833d06ea57a41a28ba700de0f2425895eeb0071d2c75585e3300550f60e184f505fa047cae88164904b138c375943c8947306c41284a2b06f1c8c38f8ff4b06b01ec0b555b1819a5a1a251c4a315aa14dca08856111020bd462f93432ae22d7a968c70923b9128e9688ad50a6e60ac17a8c5f0aa212a425184a709ba137c26a8c2718b6312ca08983518ba1d5c3dc856507f222049a18ca7222e2d7c9ae8795188219d4ad8583595aa4eec3fb94e9986a52061c3810526a1504622f8c34a5a34d0c5af88830ff22b5429b82f518be158c254834d277d209660d8ad50a6e60ac17a8c5f104a31743ab934328222d7a412d2d118b62094ba18c4aa5a32b5429b82f518be137c2b192d11101209617e8824a5a35204a74482595aa60ac26a80c70a6e4b441a29343104a2d7ac15cad502e653a69a18b5ea5a32b54968817102e653a45af52d189aa2b54063853705ea317c19f8375037a4b445af54a3820a4292968c34d104b4b440ce42f585ea20949a18c1a904b0bd4099882518a605fc1aa81bb018e528c613846515aa14dc1dc9830a9472b544128c5305ea4cac3908c5b1142221443f84df0e4a1c9c38a899b133e528c5d382ef30661cdc19383290dc660ac62e54a395aa209462982f526561c8462d88a1111a20e4099835502fe06ec80287250e4e132c25e876b1336267c04094a31bb20c94193836305d60b0481854a38c7e40e49f194a2b06722841779200b0635dc42b256ef86c603cc17596eeb05f0ee456a4bfb868a0d7a412c1b905eb2d7c17a8c5309ea209462e85470ade11045fd8be6b0533a34be8ccaf28d52fee56a899b133e0cec5fd9829186a1ff405c87d128d520965af97d110494ece0b980b908924ecac16d7810fd55f4617a8c532e7f070c17e87b78662561a17ac2f521c61edaaa8c1eb2fa11ede60d8ad516be05cc3db8c5d1a7a316c450949d9102329c746482598362b54194965d15a91ede60d8ad5065259745af42f58aba2d7c56a84bd0e2a1c8462d84df05ea312c3db8c1b0396228408f938f110a0bac43f87370dc645242a4802c8f6f1c8462d84df0996133c25e8ad50aba05cc4cd899f023e25e417e8c5d02d659c4032888d0faa1edc1938be70ed60d440c095a3184e30d4b5284792da2527428a955118811edeb3888830fda2b5429b8191077302e461a42f5897a133c3908c5b09be2b545af855d2e7e317437592bf020a1c54b38888510fe4cd4175816b271e1ccc0c0876b109222046538109259200bc23d8553027a26744cc982903960d64198982d184e11948bd83b9174e0bd443a807500f62094097957f011e1edac16c4bd099e0bac0b581811336267cad18be6ae7f5cfc5af582b97ce3fd43c4573f8e42316c26f8ad52e7e22046538ad502e65f4c7468c1ab0532b540b993af868a4ebaad4c3492b51609e06380ecb04b0d249595823828a124403686e3212e309ac10c6851881607609296eeac3b4574b0e4d5d85d63574c0e581f8b621d228b0cc53186a3fa4442915d09c204148b0814505d60194036806b184e2e9c27b90970c3218f49b0581d98360c1c5d3581b89ee0fd2c0cc4310d395b4e06696d281ff04cc07f56cf8b665b3ac0bc4d107b205b2b4fc7212d3e40fac0ad4a72d515d162ce97449bb305fc3b58355064107860f08f1d042e37620f0c1e1043a376253cc3fb14f2108ac09c7170f35604626584bb060a1d42c07cf5b051e39dab02c2030a3a5812c06c5ad0cd91d9e3b386cab0173ed47b2980985063d529eac0b927aa2322c03c34d230605bc9df502f860202048175805826204544765803a71e4dbc082806521f56006176810b00e24c4a884d1090ac55ffe3719156affb0cfc38785492d5635f43c4878b024216dc3b1839d234a19babfdc0e50289455e19c9156aff30d14993485b90b6215c3fa88e521ae0642bfbc09f017d5fd60ef81dd06495fce20986a5078d5fc609981b28f7b03443de57ef8066059abf6c7770d695fae6ff80e51b2d417682e80baafd304d4829567f842a3d22ae0d67f0a5945f6098917c835f06bcae0514782e6451abf3c11b008d5f961a581730eae0ca488590c5896a4312bf1c0b91be1131e2f682f3098d5f86775835eafbf3e7c798820d1ea95f760be81b2ab6f56dc7ec57dbaba63d52becc08b2d655f5e7db87311f6153863af94e0afab542c3c457d386a207cabe8c29d1a82091c02a94baab4701dc03e93cf803e41f4ad146658cca4f3abe7c68b273506861d2844f03415f3627d87210266156c0df91b90a26145c28c84d126fa41ac0d957cb837e5e7aa96c4fb06164f5a9c9c5990c3a40d437b82b7272542460d680de82c305840a884d09f870094a9690911fc53ce62d294f29e6b3f0c79c85a31e693f0e2d585a51f8551f60e0947ca60b1a1406893050f295f2633d84550eae34bc45897c790ba445c93a84b10f29301e3288c06ae0701ec08d81f12e055f161a692e890ef0d3443b57c3874a0682be0c34525e15efe1a0958e97ef1d5c5fb51f389f647cabdec6692ea54e8e38b974ea5d3137c97448c1a7460d7a379c3490eae14d427097a90ac6462444088830e361c6488b91010f321dfc3be86810b42230437957bb8dc622b23ffc3470ffd5ee62588428af6f034c0e58e508957) (q (ReplayFast.packedGroup 6 0x14241fc852d20121dac6138c5f09ca01b49a383c8a25f03fc52683a30752309c272912e9abb1fc442b8ad5186a340e2a080b92c6914ae39686e3189614ac60d8d030a8e31743758c5b2f5e30d428a8ad501fe2934085854718ba0ca405c818b0fde21b4a948c27201231042248c5f1aba0bac1769173174d340e3968c4b0a56306c3718d0318b613cc07f8a4d15aa042c2b7844125720bac176874b174e178c30c8c2700da43ee87d8c34a5732b5407f8a4d02165ebc62f92b9184e01b49898c34a57313cc2b7844115aa03fc526810b08d630d462080b91aba062c194814b18b9357607f8a4d15aa1fac3f7885d22ba4644259868524e9340e3968c4b0dc61bac8ab8c5c8a571b8c0e08d03207e316c3758c5d18160cfc25f878b0a5606ca681c1c10dc614642a381b318ba1bac62d82ff21991cb63718ad501fe2934629854d0a6e1384a0885611102220c44291170fda45746818c4b08f6042c95c838725ea0d3c6ae92cd0a2a12fc09284cd23220514175806500da01ac6138ba707de4aa462d86eb0e5a317443a97d318be30d423b90a50a1a4d1a97acc5328222b5407f8a4d021614dc2708561110a4574441902b1836073c9588125099e464469c82eb05da316cc118ba69abb5044625817f15aa03fc526810b25720e1c29b84e10ac222148ae86e31336267c1a792cd024a46440a282eb00ca01b40358c27174e4aa4a428c5b0c0a1844375903518ba0cc43c7831f2eae0adc9f1413fa5ea04140a181450e6204fa681cd0318360d3c96684cf1aba4cac62f4d5d8dc603fc5268c5309c2504456a85370ac2220c6818c1b069e4b34a748c350a92317409c84cd097e05fc44091170ab6357462d939f18825b263ab962ea9d312fc56a914529d245229cfc99b133e4e7c28a8403293747448a4539f8f26560423f843f0cea4c043ca8c5d0eaa45862a4852c9abb314c26784cd024a12fca088ad50a6e1b8c07f8a4d1aba1d3ca4d939f087203fc526847922c20f7424f539f81fe4e7c526549b98a6504456a80ff149a14dc27085611102451c620539f8a2a45848a44d0398a6504456a80ff149a14dc2708561111a20e43718359039e05fc95881b7097e133c1a280ff149a2b541b0835f05d60bc4176832918b62e9c62e896f212e15248c548c982e6526a17acff52ea503fe46480ff05ea317c6818b5f0696033456a8173088206743fe8ecf8fa250f2681c0ff0302340c62984f5119211041ac82f518be04cc0df96d7018e60649cf8ecf18814e7e6818c53037e04cc07f8ad509ea0d644cd899f01aa035c61a801f0172046c89b8167055a50946ff4ecf8d0a5d6c76787cb055a03cc180939e9a0723242208ad50a6e159444687d51a06031ca1ec3b901e145ee27d830502d5340e56a917b16be5b246818979287a312c0828339233e30d2b64c133259d340e17a8c5f15aa03fc62e83290a6e232422085651106440485e86e31102445c68192e92566316caf7c7151d5550f68bd8b5f0266232496683451a062b5429b84410aca22343ea855d186a11e4a738065206145ee17a8c5f01fe2b5429b88c90882159444187ed1102329c2ae8359032a0d2c0b9819b03960494681917b020a05a427c8478a2f72b540b98f59a14a30d2681c0ff15aa14dc46484410aca223441c82eb06c1232607f835905ea317c56a899b133e340c629853711922d7c0e5834b02e65caca4d8c4118ba06044bc8c4b1fde220465396df28b2066c0638675305e0494a08843d2842381425d811b2fdd23266818c53282203fc17a8c5f069245ec7ac830509f604cc56a8d0318a614dc4cd899f0aca2204446911710721f541af832918ba06044bc8c4b09aa60bcc1880f5018e01940b5810502362324a10850d0cea1e628bdcad51a06314c17a8c5f0a6e3104b7985651102451e342904d81a25d6a7accad501fe340c62982f518be316c4508881222e3d641a498129eb30bd462f98210cea340c6298f59087a402c1d783b1184e0824232980e9eb32b546818c5305ea317c07f8c5b0302228444688390266266c4cf80d701aa007c1a491ed2fc2478c08d8ba7064e0bac89b96f1035a309c232904c9a0730d4bcf8ad5037e2d7c0b980ff05ea317c1a5854101723d4462e951d12f2316c6258f59064e2f9cab884d905ea560456a80b90a8203fc41788cb0fd621a48f6818d174e041418081eb05d21b8c24687332c9e0e1c2f18d03184d3d6656a82f518be03fc1a591469ea305cc1a5832903221fac6539117277e12d4959450f876e0e2422d8e0527223bf207fc0ff184e30d422d8f5901fe309c17a850f18b6560462f8c1b0946314ca718c5d0eae2b542a181c33056154405c943d18961bac20383892c9e3d4446688472bde5a5c8bd8345067a55e45d34f5985fa306a07fcc1b05fa306c2518c53038630d417a8c5f29c631742878c5b0eae13d4c1585511336267cb6485710ce6145462584070ff2217c47792f126020d1433a80ff27362d7c62084491eb15b2660d84a318a630d417a850f18b6560462f94e318ba1d5c220846b260b31041fd93048a1f0bd462f8c1b0946314ca718c5d0eae2b542a181c309ea60ac2a88309221a312c2bb847b186a02e4c018c2708d631041fd850f0fea5b24c1cc165271e0fa4a89580395aa128c6298c1b186a02e40e184f50aee11048868c4b0612) (ReplayFast.packedGroup 6 0x3fc5268ad524de220c88085370002317cac088ad25d2511c60d834505e6502c5d3499d87fe2b5400080ff149a314c29b84e124de220c81596cb189622343ea8003000a0e544ce8bfb17ce07d40238d5d80ca539a5fdc99b133e47424cec3ff000203fc5268ad518a614dc270926f110640acb658c4b072a13ac5af83b9017222343ea8839018600cca3f93610a9231744ce847707aa2fec06380f097f716bc28c85170a2a266c4cf843f0b9e2fec1a78333063e529c36e943697f72b5407f8c1b039e0ca45fd81b6933b13ac1f783a91882034478843ff95aa03fc5268c5324de22343ea8c2700da539a1dccad50172314c00080ff149a0ee45af83ff184e11e40368e3b1bb626660198085108f003405f43ff800203fc5268ad50a6e1384937888320565b2c62584eb07fe31742a49149290245121ffc00101fe293456a853709c249bc441902b2d96312c27580b910a61fb41ff850b1fda0e1c5f3849f228a04140c583270652306c090834f294e095405f8e4487ff2b5405c817f09d6266c4cf90a5093a0414193832917ce452424f8c1b0a2e0e1c1ca834f06420c7c80c8255056a310495b957f01ae4b321dccad501fe2934629926f1102329c998400195aa03fc52686e300022d7c094817307720ffc0368c27108e314c29b926f1102220c65387ed10a606640728067031a064461a8c4b020a13ac8a4849f0a920e1c62e88cf8eee105a423c0ff149a0ffc0368c2700ca0ee40008b5f0dc630d456a817301fe293405c872d1896042c26d88cf00ce0e1c3f5962d2f023102396cad5017215040b980ff149a04a46be9099070e04149a890a50ff21fc46ae819910ae3104063841507f240221ffc3b915aa00045af817301fe293409486e307fe312c61a854101721cb46be9099070e04149a890a50ff2211c3ef87f11aba06640a288571882031c2728415225e309c1fc90068e5b2b5461a83b901fe2934629926f111a1f54a7343ff95aa05cc07f8a4d0252042c26d81450fbe1fb47ac43b995aa00045af817301fe293409486e307720ffc625810b09b605143ee87df194e1fb40cc80e700cd0ffe220941124fa314a1dccad502e603fc526812901d603a40cc87f90fda019c625941118a630d4a51909880cf14f4085818c80031b8c07f8a4d0e5a312c1ff844107720194034806d00d6019c0758c27174e000462e86eb18b60c0c27b92588003309c2208001250e314a000c0ff149a136c56a810b133a266422f94790a7a1fb4815818d091e05d40bb85a700010ee61ff84410e5a312c1dc8c1b21f63174a088c530a8e07042ba50fb88821bac62d841b0f9f13cc0e08576877303fc526872d1896136c37187cf18ba1bac62d90fb18a659941dc8882a24b1c8484b50fb95aa03fc526810b21f6050c1dc87dea1f703fc52684db15aa042c175888918be0ee43ef90fb02890ee656a832901fe293408587ed077143ee25a88ef30491f3e1ff97ff0837504462943ff88361cb4625912518a60ffc3e78c1b0dc6455c62e86eb18b62f9c19b90faa327485c0c550fb95aa031c625915718ba03fc526810b21f62b5419480ff149a312c08582eb05da1d2c5d386191d3237348b9d4fb25f543ee07f8a4d02861f8c3e880f28f9f1b8c3e78c2721f6464c62e50fb95aa03fc526810b0dc61bac62d82ff0e96178c87d47cf83821b8c278852b18ba1bac62d82ff219a45ba1ffd12518a61cb462586e301fe2934036806b184e2e9c27883ff18360bec2958c5d0dd645cc62d43ff81fe29340368c2700ce01948928c530e5a312c26d8ad5021614f420d80c70dc626744cc83ff26261f2c3e687cf10ba40ac8ae848f25ea0e1c2d384b3024e58b433c8c41253606321ffc0ff149a01b4613806700d2019426d8ad5021614f4371899d13321fac3f7885d22ba21b497a848f0966049c1ff53138836031c98943ff870e169cb168c4108460fec1ff8000a62750f456a52f581fe29340358ba700da309c56a810b1a72464462d82eb22e5449661a8ad501fe29343968c4b27ee220c42987ed0216136c29e80b927aa062c1938777233e3172396c41b018e2b5407f8a4d0e5a314ca08926f111a1f54a1e4f1181fe293456a926f111a1f5444188531102217405c83fb1a0658c489280ef070e0e8c613806509d60fba396c47f0836156c371899b133e13a42a28d7d2132010c3968405183607048a7852b0ce6317c62e877702fe45bc95b981901aa310434295c31e211016193847f0ab62b544cd899f065231745f3817f20061d94331852d0152101406b91d08e5b1b8c6be9099020a0e1c20d8ad51336267cc17818b1aba310406a80d72ed114ae0e08c0a88371b8c56a80ff149a1cb42959099020a3fec62d817f28fa306c17892f50836317419483b8883705fc84c81051afa0e1c2a2847f0ab62b543b2852d07f260bc0c583272eaa400c62f8647186a15041a4963908354bd607f8a4d02fe51f460d82f1213204146be83870fde35748ae8c411a72050c092806500da01ac9668c27174e0d548084ffba132041456a817f28fa306c7fd92f507730ee40c552f595aa0ca495cd51518b93fee0bf947d183635f484c8043070e151423f855b15aa266c4cf87eb0fde1fc43f691171092215c4188d5d188230d495c84412a3a3fec62e834506520d7a95ccad50172150407f8a4d082a))))) (q (q (q (ReplayFast.packedGroup 6 0x221ca6852478a7a5cca0d0c173034148262a093b2a34707149ac518b88e249f28bfc0d122af0e9453c4b7796ee1a4489dc51726f944be0b997c2a1f71a14212508b8c661aec33750879d62037a840c5b1268941c610b8eb6a05f20b42fc5021805e421a80cc04d0b92085c0fe415380a6054c0415007845645fa7fdc48b1e0507e601b81f89e1b00e49e24eff9e1a0f0c77f4f599e323c3c3988ee09e230edc0424eeb868e59ba1e5c3cb23313b3e0999137060240bc0b6816908ea01d408a93c29c8b042c8d54e3b82e60ca429b966c9c6f416424f4e29837e4d626fbc11f2131376e1a594589a73200447b87fd10c6033c33d91a298bf56c462ec16f2305316e278846b281a4e6a629ceb51d46083c6cb467780b60372034c0690ced312e0e781cb02664b32620d2b709a1306e27d8c1a986b0e942278426984f1a1495d4c1b861605b25fdd4eb27f92f9e7758360974f004c00c80dc96bf136456ac6eb0e2e4952526c10b091d266e1a59228919b5794887485b8dd64afa295c721264d0c662a284e90e1235f4c0f918a862f04a40b9834b063906de923877e80830c5c18c4001808211040008ad501fe29340db88cd11aa44048a1910f18a6266c62e854316be316c295877d0a1a1e0442d4b5f836e233456a899b18ba03fc52688d52286443c629902b008211048de885a933703fc5268ad5036e23548a1910f18a62334815804108820004a8e8c5b09ce106c42dd27d1895106e29e96ca836f0104220800115aa03fc526885b0836316c273899b18a62fec625853d02164454b658b5f10d221cc88b87bf133a306c0e0914f18be560439b82eb05e62e9c5f38c5d0a8e06da5f3c327256a2f9c1a295788837010420d852b8082110400080ff149a2b54a8e8c5d065214ac60d485b808211040008ad501fe29344cd8c5310b6306c5fd8c4b0a7a042c26d96cb0f0221cc436850d0f7e238c4ce877d18b6547462e4bfb9336314c020844124f92676178931d1a71266ea08804090b70104220800101fe293456a885b0a56316a42dc0410882000456a80ff149a139c93e81b7189614bc2a396cb0f0231743e7c86d0a1a4a9a295c7cf24fa2d7c88a8c4a880b48240a1404190b6316c56a8c350172010460d83b9000203fc526899b080a312c26d945310e61fd40c5832922b23172202c3b910b6316c2798ad5186a02e42958041183600042a2927d0e1245248a28ffb02421014a6392831c520b343a5499b89e603fc5268ad5020a042c62585452275216e56a8c35017215040208c1b0772000407f8a4d133601b4613899d020a042c625927d20e6347c2358c5d070e3104194885b1a05267607f8a4d09ce2b5461a80b90082306c1dc8001133a0ca462e8be70a8e5454b548c4b0c8e408c28592bc933b03fc526804118360bc456a8c35017200040c587ef10fe457498e94ae9337010460d80ff149a0bc42738ad5186a02e42a083b90002266c0a187df0fda40ac0c596cb06524ae4625499b81fe29341788ad5020a042c62584e90a8a49f484c8d1f2d561c44ae78c5d0652372c1678dcc8e5b0ca41b1452b80820ee400080ff149a2b545af81c5222a4d6462541b7800203fc5268ad524fa15d462581c1222a2d7a020cad501fe29340db8b5f02e630d402080b9068a5f44918404195aa03fc5268001036e2d7c88a8c4b02e604a41dc8c350172010461384e500da40842a284e9020a5744b128d8680832b5461a80b90a8206dc5af83b900820c9c19a83332766317406186712d2e31042358e36808306dc5af8c3515aa03fc5268001222a312c1dc854509d2010424b963b1881125e05c97810f9641c207cc54509d258ea020c1b716be03e407f8a4d00d62e9c24b82fb0081125e07f8a4d00d62e9c0328c3515aa000488a8c4b07721cb405c8173214a1facbc08c4108d642c4b1683a9261602fc24b8df6808303fc526806b174e019461a81b716be2b54000911518960ee439680b90a8a266c4cf81050282347c02087090dfa2f9c0f5829d1a8210741ee876f04ae388cbfb832081f32b5461a80b90a8203fc5268001222a312c0b981290772031c0cc87f90ffa1fb442987d1214a03bc082806b0282347c5d38387298e0bec80c80f91c4506de1dc800115aa03fc52681c102fe0d3c8b781b7097e031c2958c5d0a862674625810b09b61244767886e933b0ee48a78c5f038245bc25f852b18ba1d5c09c834f02fe06dc2a2910d18b6560461a899d2a564c124cecad5186a02e4339854501fe29344cd899f184e11d403680d523a25744b128d8087730ee461a43ff839e3bba1dcc0ff149a2b54629926f1102329c998800101fe293456a8c530a6e1384937888320565b2c62583ff09d62d7c1dc80b910a61fb471d93d526a2062c1c3899d09361c3c193817f0772000407f8a4d15aa314c29b84e124de220c81596cb18963174b4b83290e120b2460d8bfb069e4f624cecad501fe293405c8c5324de220c3f68e3b03160c9c270853710a64f544ce83ff16be156c1dc800120565b2c625899b133e152462e969706521c243888c1b17f60d3c6ec8ddb238138ee5af817f133a0ffc2ad83b9000203fc5268ad518a614dc270926f110640acb658c4b1336267c08290730e121c445f3833717f60d543b58dd9063e376e12a8257256e469c84082b521152fee62e8c5318b6) (q (ReplayFast.packedGroup 6 0x19b44fa87210ed60344739925b12be279c29987aaa4b7114c92d932309fe0d14b19525b92ae19444b149f58b061644336855d08ee004c00c80db1312114cc2e89f524b639dc067895ea09b114c73b4d5d86625c224fbc9a52f5e26242ae800b0b2200642c580bf1aba11dc34b89f7130e114cc2f984c93ef002c00c80bf08a627b44fb8943017219fc71c4d5d934a52fc1c093bb2f5e5b244c4845307064134c2389ed12864fdc441888d10a61f5468189df09ee184c6ae83f2a09b2694a5f838127762bfc4c484530aca2204a9b904ca97f2694b6489ac93eb27e4a5f89f4b0c7467c05c83270315618630c8082b0bf02e43428e38b0bb279ca5f89ecad932624bd789872d9226d2c2dc4f707e55b2622985350aca5b2444049219242616619982a12e1112960698685069a12943ce58578216263a3b9c773241961560699686aa7b002c00e8019002654f28f0c8830fda509c1ad91e0ae2f0ca4b8b5853825205cc9ae530582fe51f279bc53702e6114c06784a51e6e4c12c28c8812eb9478629b91e0a9a30bcca6852938a920e0494957f3888a24caac9c4492b254d9e4f886eb13f1277637589dc9d0311449fb88851092220c429853109ba0e941fd83892fe64d9a4b6c0cf1d0123fe4b688fea70f110c1fd83a5270d391e0858e46addb0e041c184f108e25bb24b6c06d00d625b2183c4f7060e4f5ac27c0dd037540b626a902ca97f26242c8858b0d4619ec34b84771fa14dfea5f937eaa6f1a144c45381a7024efa4adc3810016007400c801312b64eeca9b525984263d2a4a0c943128226242c8858b0b061a5c3369259127d58560949614b09b002c00e80190026550ac25cb912d0161262388d4eb08f0e044f893bb13f124de1c0800b003a0064009893727762502c22c06d0845610e37182eb111161061c0983cb07f1d949ff583d8e1235f2c1dc1c9005960be995916cb05b5d3c0b78e8cb0571c24bb453ff8ab605fc9ff485b89be216ac10c5451ae550e619e9438aed313bcbb44daf8aaa13cc6d74d13869a344a288c5110a26513a82bc6270b4a195c82b950eaecb5dc42b04d6b8a3235aaa78c76529e15b6633f8c88acdf15248a25179825245e2ac6c6672b1954762798748a9a314dca6d84b512f53a767d68e9d031238d2a50c25d03f1506e1a892ee9c230cfc70853b189ae17acb6c5345805602ea8b9c2d11fc209ca8b1c09d2942524a422c0032ec9108e1d2838907f65a0442284229c7f0bfc9a24e17acca129c959438b87164a32708c2ff06f529e6122941b049d1f7e1a294868a0f03fc5f5854714f25a6c0df8abb146a0a9c7088be92a3a385c5ee87df0a0e38fa3efcbdd00da11049dd87010fee0e1c8b1810517be4d4417587df028538fe51a8bdd00da2aec5f1810b1d2e45cc6e2450780da110455d8bdf243a030ca2c8d8717c608f42834e17a1ce4874c104e1197b65a6c55d82a7041606fc51a82f1243a030c7108e270462089c11e823f1c22385c6c3966f1c7d2d3e09292cc94f303fc0ca8b4f2d3503fe5f5969b01fe538ca6840ff96865a6c5f581c509ea151c55d93b101fe439c5ee856f17be116c2378be1074a033c53c53b1957613d42a3915917d225e45f1856f088248740618bdf2d562f8423593b117b94c4e2309312b04b0624713582385e23c4ab0ed61d02912d3e5f594e3169d608606182ab1c415ff688b974e9e2705cc789518580da17ac233918511a623545c887e5079553460e297fd29a1603e0638ff6b00708347b657ff82de56c27c1c3891f0551862339460afdf106c52697158b4e5c52a30c34928c15f86c0c8f16afa3042c9a457c383824d62a02d4052ea1407605c9751203a062abb4c11f093d44466ed9110ae4f13ccb934d3988aa34e2babc1732e895d2e22d9745817260a2b99c6b10eb61d743c8572b8e124262a56d11710ba19ec22a94ac892f112424b56f38102306ab6fc32917d55aae067974b096629e269cc34b1a715a5e42884189a7319ec69c80cf0f3959be2e4859f1f8559368d98798ac770bc472256398e2e33a2b18c34b22794b8e37686e725c5579633e9300aba3042c43555818186347470652598cf619447ed5175a2ea302a5a7c1c124b22d3a283c70127761d2c1ee91628a0b141425b850726b955e60b994e9b05a4292a68c1c5295f0d6404b541389e64694238861322361514a09517789ca45daa51c3472eb14cfe1a3913c9c4702e47115199819e113c1d28129267e46628bcc4e500da45e2a40c2f1227951fe29e91e0a613132c38f9308a1f3135c1c48443074a43e2a3cc74b02424a0aa2cc10b00da54a4a29d64d29cd4c4e0b980cd262550f60b98780a82349f484c8d7d00864a0aa00c61309f6544c265874b07da0fd438086ff2801501680e849ca7db0fa423c53e18a2e19129e1cebd04363a829cfc7230bf61d429b0c7230e3e4d82792cf6b1e4a08347a253618daa4f8436953458e064d129a3c09d1fc14d16a02837aa27f44fc8c85331804e5d12989c0b90e794c2e3448644a2db004c00e813b1b5d109e03683a501a2113c079916d084d4c160cc888125eb12a42b052bd8e422ef49f687a4a577156428e95d30a464df289ec17309b644f295cc2030a3a17743d452a788da4e6a94dc5af0e264a1e2c48620a4b30d64a8a8096a4ab1384035845301a203cc3e587d110ba) (ReplayFast.packedGroup 6 0x156cafa84e909a605fc24084fd1fe60d144d6898f120e26d41788ad489fb54f42ad80ef0e5604cc27e825b09ea57d212dc25b132d13f6490953c84b754f448e934304b50db6175922084b723ec077855d0ab61cac4c4801900260d3c1b684fd01ba4b343208985099e1b8c198952704b603bcc17936684b7162c2c880190026037496684cf26561a844c4845302fe15743b2847306423f4412d8d511ac119064af836d92260d3c0bf88fb0702006400988ff06da0dbc06e92cd097e133c995890b0c82126a485c58b0b221a842ae891b1311190648988ff06de0db41a7817f11f615742ad80ef13120e042c880190b16004c06e92cd099e4cac350890b0c82451448dc517127e27542398d611fa11906371864091ff0d3c0bf88fb0ab603bc4c483810032004c06e92cd097e0cc44bb88ff27fe451424d876b0dc61904485c90b288a36cc48d48ff8016004c042855d070247044ea84731bba23fc15f82bd093d23fe009858b0412002c0428f2514f223fa4bbc9650a2e470416b82c7093d25968a282dd0935244e1a7897691f7259437180ef09be26241c0800b003a006400988fb12a613ac24f9145020a14bc22985611106214caa189ad130e0fec05c9491203923ee4c48453125223ec4b2910f1106214c29b86e301de244c4c786eb1359244e198898713120fec05c936491f7259407784df1312002c00e801908a625ec48993f71106214c48780bf024623ec68180b9091637e24bdc4530dc60e044a984eb1232127c47d890f0a6a04141fd95a5017240744418777286925964af8965120d25de5d3948692cb0cc4077895309d60d3c0bf84df0ab626241c0800b003a006400989650c82126c05f852f2382158c163888310a6550c4d6898708a60fec05c94b7083225dc0008647054209f2320c3310e56041416482d505ba0c6c18f876b2bea049449484df0032443c4bd8885136a0bcc43f915d0e2e25ac0a287330c820194939496589d6121c1db84df0702002c00e80190026127c8a280bf0a2e14bc8e082d70ac60af444188532a86261c68180b91c4a383c179839092bf03bc48384df131e24a44adc10b257d247648e953c92af073c7f949538a9260fa4a0c68506921e6a48ec983123a26d44c380ef0e2e56a44c44939939e27c44fc89432c76246a499c9dd13ad24be625948692430d540bf8019002604ccc27491d8ed64ffc297835502fe03bc26f898926561e9c26786750376031c2b1888110ba51c44c349158e2e471c45647ab8b22162c34d95968d2f02e472141a189e20e04005838300264d54b76847107de070c04140ef81de54f44d287ab1312245434b8921139e1c842959749123a36bc1a286753092049449581a1136d248634b89a521ca26d234bc7ab01de26944c485910032162c0098793124224bc49980db127215ac4a086970d0a034c73a4941934a2484497893905fe004c3d5856b003203bc06d89891266146428b8331127e0da40678e5a927f164400c83732dd60c8249cc019002603bc06d879313121a144c489390b22162c3504939819e393a499c4f30702002c1c1801308824a740e1893307da61841f749338892113c4e94921924224be4998989122a033c00980ef0032036c3d589a5070224bcc2489b71a7639c2499c9a530821eaa497c793131216442c589c90d2e19ec73f4921934a1eac07789890032004c06d98411242033c49c800b003202fcbf189e2924326943d584f30ade1104bc187931312254c47d84db019e24cc490867b127e6124c22892e924326241fd80cf02521eac4d2936328de05c44338481100225040cf83451241254e00587ab134a5e0c00e98410246004c077801901b6262406780bf2fc6033c723890e926f136c29e87f90ff640ac8ae96cb30864642240c555070a12042a39320922b26943d589890016007400c8013122a55fc48e8d39136924764d285910b161c8434d9748922b61244c38985088624544da87212ff25d246d78675024a44bc4944915930e61244c2834b019e4ef44338801125206760b9819c81df03bc4cb89a5123a24dc0df98410702002c00c895311f624544899849017e243c85c890a92a76134005801d3082048c1c080190002263cc24810b017e261c6fa8984926f269448e9841131216442c586a32f5e1a5c4da867b001606fc00e81231d3e241cc2b8928923b002c00c80bf309a463c4c347ab81de265a222d75b2e3910862228533094e12c42b0936d24e903be4d2898913ee03bc06887ab0cea262422984210e424c9c1a2974d12ae258ca37936d2ed5108633a898908a613fc4ab896312ca1d5c21047ab88a61eac4b1930d094a27e23d5c7ab261a26d23d5c453094a1d5c22989570d0a108629983fb08425f1c3ca8881094e1582077c7ab0026006406d855d13120e041c1895308e613dc30983f300ca03443b88453126e255c4ad853309aa24742b080b9111a1f54077493787024eec3b8845312be24dc24b89e292bf4fec9fb49538702114c6a78953019e39bc7268381277615740e590e5094a277a4a9c7710702002c00c895712b6254c1c480bf26f624723d5c98908a615741c0838308ee1eac3b889f5019e255c4af895b26fe3a049fb896512a6221c33d84f707da22dc9f749f58aba11dc009801901b641344c447ab8aba11dc009801901b6262422985910b06))) (q (ReplayFast.packedGroup 6 0x11bc15682ab236e01640a6879f29ee0044009805b00ea5ac413581ef0c8a469a775c1ad1c1e46dc1b4974906ad3a7e26b91ac9c1f0da40d681c5035a0da470783569d03587c0764e75ae6e3fba707c059035a42442ab83690396383cb3a84f505560ab42b785150a2e1e843d1843502c213440c9814f03d6092a719c45b1c651e8626587a1086d39ce22d95469cdf145421b4e4f9c9e38d47e2840f1f8d393e7278fcf081a3902727c40b082238f2726c0a701b1389622d8dd49bf30d84860879880b30da484881ad00b2072c6d9d67506ad35866378389191901661b482ab066e0162432c699215a428a0a6c865085615ba02cc369055a08d411f8241055642440d681c5039613d40a6816b098a0164a7b80d9013a029c054827b0b5a36cc6fc414d86d206b40e281cb09ea0ab411a82ab2122053404e80a7014a02a413d85ad1b6637e42918e0f2c0d05361b481ad038a053408f8d611c1e0d5a6b0c1ad01b201741b481c5039613d415682410556559c848855709a2513c6b08e250a2a15ac05f84372a9a1e8485690329c4b358415595671c49391e01281e319b7336c0394e258ade155c215846b062602fc8194e0f8a46130c2898369035a07140e584f50f4646dc2b74df98396155c6fa85170ad6151c21b84cb1a66581a6fac52d0eca41a26f7c5cd1f8536ce2d691b71ada15ba6d7c07308ca116c2338cb49adb151c9e84d618e420d5a189c3150625355608081229a9f0acc29a901a9a7705fc9ec4d3987324eacc0f4d07aae20334ab74c4b8a6a137ca2a930097f744649804bf78dd6593a33bc09d086219da5d3c6c128ed23661a588d886d70dacbea4ad58a6e4b124cfc53b133d246e018891a92b713544ad4a718a865c5a526c53921f127e63b4930a93ef136c52649f58b465e8a4f9c533205927be0e0917493d71c84a8e441b89b6106a1f5c4012f9d090e12183ea93cf169c810422d845a35124f1c547287526261c28988805b1dc401649df9ada002a219c5210865190e0558642883b5c6c20e49dd801647ba4ebc4e325bd27563b5967693a70a74ac549cf8a8e588233cc37d0cf1273626c91ae9393136491e49c5800657624e0c0d12ad526ee2249562936f14cc6aa499f89b247524cec0d128951c7638e95e2931f18b480f4989ae1e002a4c2c54728d925ee2a2962492ef091c0ae824892db1acca8193f692bf1c8c2ea9512928714dc9c0493f88be5dca472c54111ca142c28491c5093923962a080b908324cbc42b850d11ca1dfa49cc4612e8924ce29f87ed220212740c5850d020a4352495c7cb0fa2329c4439368915f2fec4574921906e24768a1942e923716ac9e581e6921f4f247cd469f921e1a7c7a0890f921e36e410b8f6c921f08541098dbe920f243c4838f23042a3c9a487cf1b1e82086c7a349078422600a47dd4d51502118453843f783ba001400c80a707ed229e78384111df91eae2d2950e8caf168432b88a70659165678b8f0b0d4e3c522c1c581249d13fe29b8d06894b461c267914a81df0d245fb40e388223eb206dc53d016a04340c6401d83d60c04122400b81de61344c4801d01c6002c4508881194e05cc4c180d32cc5002e077801d00166134071817301b6129427f89cd12320bc42c1933f13dd160e48c84e70702347c0828eea89ff038c4c180ef309a036c27f88fb120e39144c744ff81de0074c2683290a86002c07180db094a05cc1c08d1f1afa0414371818f0fde21fc8ae899d120d12960ca983b1389036e4cb898901de0074005984d01c6065439585950032160c00998210e26036c27f89cd094a270227fc9ad0652150c9d9898681c7038c4cb800b135a13fc4da801d29ba262227fc7ab003a2624acb867509fd1eae071899684b70d3496d40ff83d64112071c5950016160c077872b04b60e043898d1f020a60842a284e9003a61344c480e30f5615bc220984d003a05cc00580ef1312243c094935d2af220044f580ff13da23dc98040e38702347c08281a124fa110448784e72af2038a487c17329d2243a12dc00b135a2624077801d04b6004c0ca801901b61296375896c84b70e046be898e81ff279c33d89ec81c7243c4e9844f2681002e00e898901c603fc005892b127a5f4c4a197f30949002e00e817301fe038c077898904b600740b980ef13125f4c00584df0a6e114c2b088812da25cbc1a689ec8017002c00c80bf2fa6004c00e819501b603fc4c485910b1627944f980cf01721a843428dee84b727144dd84df2da103fe12d8771003a065407f40e384b61dc400e819501c603febd380fe922b151c2ba931b122713d40e24641b0aa05bc4a040e3803200740ca801301c626241ac81952f6d096e00e8989133e24a422a96ab130d007600e825a89030344732401daa7a05fc00c80130902007227ec6eb2949007600e898289030374a3e401d81de54f427e864102fe120400e490b9a3e0b546be4641aa7a190447fc4cf2655007648389ad136a0bc427383810016007400c80132a8658ec48a9613131d1906a9e8019002619041aa80dd259923ee17889068c8354f432088fb22de260a47dc1c113051906077872b2a7a156cafa84e909e219042b684fd0016004c04283592a7a05fc24080ef1272165439585830e2626241c085910b161a843428de31fbe3f447e483c112651906077872b2a7a) (q (ReplayFast.packedGroup 6 0x55fc62590e5186231248878887116e3144b878000989730c462496f70a9654dc05c845f18a231349748c4b052224fa9eecba32ade12d49ee556faade0002b87c67d1a5d5bde52496f7189255aeab58c50ae1b149c294831eadef31248878881194e313cb7b95970d222d6cc298c3cadef3124618910f110e22dc2708b5b000248a409492c708ba1944b76478b8a2a149c3c556ed85221ac2b75d169241e4c02b68cc5f19995b2e0b996c9ab6205bcb0156b1affe4a22b55cf2507e959de7bd83691f551ef62f583a50f7954f626f953ca85f14dca1756638e2e5b82110c2f30bda088219ec2a10679593e1508d78ac670a841a08376867b0cf41b94791869219f494480ef0f321acc35887190e361d742cd8790a7eb4fd4ad8562580f60912b10c3370549587e1a490acac2716cc2de874eabc731444648c4e931b0ca4627498babc631423dac1cb1ddd128e9a18b5a82230d6462696130946228444388b7111a1f54442887f11061fb4be98c4f09be262c4c68537027a033423492c701e660c425a812d025e008c05887b50f5a1f643e081110db2587c2f585ed00e5587e35a87770e65584eacb86750d223cdc61e5361a6c21d2aaf1c53702e60d345fa8757189d576690f84b52dc156963ab92b30f2a0a347a54e3b868e38ea689c5371a25562e26784bf2f690b2e12682cb049155fe6ae82a117c555beae494db17455216a4292ccaad74b545ad5563aede3762aa3c34d2f5954f689096fa91ff23fc8c355378ed649d2a93c351281554760b995b0a4eb05fc2ad8355265649d480254e98dc6178c4f54caf995e4b4aa6ec27d04e659acade54bf8d3a5e5a189c643062525968318964a96f190c296549189ea06fc0998166839b0734769547d9b9a3cc410e8fb0a8e308bc483510989c24422943c581250d51be1178b98a8db1d9419140ad8a2a146405654358a320c8a117cf2b286a08bc7b8820d1e9551565cc944b9e5650d66e282191ee10e0e1c18385086e002a83bc2b520ed454e17f9152a7ff17fc2cc53fb8a723a7a9f7c6d10b9e1b529f5c5490ec21be43c553d9866a27829e5c0090036048caba513f82e604a489f80669c27360c70982171c3d4f0e293931124154d8e2d985b92981458623f9160a1a713ec9cf90d32e1a3aaa84ec6330d6e42729aec0810c32093a97bd44f0c4145c62be92f69eb343941a8861d20da1c9c3d44ead8b6618725ebc46909fd2f4645b96a69787084c0794bc197824f0c75b4bc197823b6c1068eac9783084410a8ea4968345c419e837506a2285a598c12909c2250a50bd35d26b20a8414e8a1717ae2f4459893631682033472880df2ace606462d839b1786503c5e64b319e1611845e64a17854200048b8935d067a0dd4150829d0cfa3c5c34e842f20f24f2c5e0981908d60d3c728808b019a369c50b806d16612f069ac85750aee4a74785854709e241b438984671eb22f029e5c42f2f3e538c8dc981927a214647288f15019a5fc4bbb53c9869e0dd29aec33d22e20dd4150829d26ba3944066834f165d4ef62338f0aa76711a49fd8feaa70311a4bb88feaa6ff12d456a537b8cea52e29b6c4690d694d9e34e842f27bd2cde33f842490d72d0459d8b3f10d62cda9b1c34f26c54d9606a9016a0f3162483c4bd596720d345ea4bc788d2117c5e35363a2e20ccc1ba535d80022e945d684690cfa5f84785517186ca0a748b8935d2a8a3bea9aec36522e20a741508001175a19f478b916f290e12fcc0c935ca2e30a74150800122e22cbc0668e5101be565c8718431097a4d762bb8f0b08d22e929adc2fd05f6022a9a0c1352ded43763b590dc984f034461352ef8ed64bba0dbc4610ca206da3f0c10b0fc24642997c8a1110e22dc29b82ef2ca65a9c9ad91e2a4f7117493d462b8eb218ac3bf532386164dd40b2813303954bd6245877883331f2c3e88ca7110e4bd40cc5321a63e483c35653178ed60c9242cc0b90fe6216498b849c9c2f0d7c4178837222e450c70b530b869246cc95a52df8a86118405c8651036e127296ec5eb08ce1aca96dcc551fde3132962cd5505c14afe55282ef15ad4abe8d7905105da293a93ac4c327d549ce1809834a4af13dc3909256a4b70d3c1988374a49f150c957523d88de4a72911c1bf026623b2910c4fb060a488a69dc3551a7547be0288431238d34663528d18a3ab168c015838ea38f029c06e51c59d96365c0748e48a35f2e6c8288ba8a35b1afc36083f49fc7167c10e8fe2a31f1bd43704cef83ba0c4467751758b6608d430e48a7914e38120dbc50b0a1a06dc20c51458e224522792cf250c4544be1c1800b00261a4421f5091897e424486651198b6216bc8a250f9a5ba06ea878c469000142e60038086a15b14dc490c92106bd428e39084f3111242462d78750a09b016ca4f5033a41231126afcd5f256540b60d681ca92df0c0c4b750218b625e8280fc3df25c1406e23f93708faf224c3eb4fd9848e093c02a92948d731ae49e84fcf835a07127e3c03919fd3d1e2cf82110b9217da793c3b701153c962d883ee9e371aec783c6330d353bf62718b789dd70ca48784e0fa6262e2a62fc1730eae317a3cfc189092110be2be857f0d3105367b08fd9042e3792009c0130032036202cce0f035a0da47758357035a0da48488557085e072c2b584c3038a13d421584cf0626) (ReplayFast.packedGroup 6 0x14f42b18881194e44941948eaf16c54496234830509aa14f42b18887116e22343ea84fb0e4224841a287a90cea1acc2f1874f0dc61c1c37b88c3020a059403280f32cba253c4a593c701a22d62539c105031233f48bd4a1da78e037a39ec0fd2f5e34f4216c1cd2cba2d7214dc0d108aa0a6c07986b303f60194b0d43b58bc61c841da835f0c1a0d141a387a9129e252c33a93c70d6611445ac43b586be0d141a387a9245e2d520e6c32918ad03f61ac81cd01fa0ed4bd781c5143e4a740b980cd068e110439e80b914e50ed607e84f306b25ebc0e290cf2d3e40fc1a2851726fa19d41da832906be20bc3578ca71d5e28721daca23262629da07ec3592f5e071481f85190a2e144c94e810b090e3a3c9be84f30e421564a7d80fd2e3613442ec842d076a40e4a288323057a1d420e6c1cd2f5e14f452584d50ac622046538eaf143507360e687212e9214ac33a8345221e256c000888d110e1b8c41c88b708d20d8493386b2839b1c84ba4876b2f5e0d640e694a3055a0aac0a583390e0652d418191252ea6146467b84790e9618cc4c488daae5f0d1c92354a3a9462d72b8ed75918ad5c6e16d82cd11115c5e2c7869aa55b152c95654a3a946315a8f0c12902e648a48f0910eaab3117435954e988ba1ac2357c651106220d488088b72ab253a4357570fa78258ae06b801eab933134ae48a4893f3469c12b89f8ab93572450b962b16b55ac6333860b0da957266268a492d62512450b95c902225b460e788fead63512450b95c918a20bc41a491e318915726ae483552cea401433a8c31084a30f2ae4d3dd18a2313cabfc3490eae0ca4bd4556f80da113c079524d86724932a9fc685089254fc98054499bf60002a0dc67f01a230d26fdcc4d1bf6285ca0d94492ade2d6cb6b80c718623fdc3e5911727463142ab7ca171bf6506ca24955d83722d6aa24c347262630c2a0dca1702223124618845d1142220444691170faa4e8c62880b91fee51ac0638e0f16b54e56063892ea4eb0d34b584e0f86aa24ba703c0b928d52d362f58467169a1cd26fdc0011492313450b8dfb1c0e383c78997b318a13c4e3b2854724e9383e50b82f11c1d381e7038000947b12fc26694772f1628f2703ca49189a285c0888c310a8237ec1788c49221e22343ea80b92e8254f47fb8327068a031c4978e069c1f3c4c5ad4e07839e073470680c304da097cc0a4dfb9bf63132600c32906c6300496f4dfb949200046278a1706520bc41b188310fda4b7c6184a178222305a3ffc04d2519128e09487fe86f31004322411195a204442518378822330c450b81112fa65d44440957118a1262e2f69210822304444c58a1682230de49a18b5b142e43940888378942f285c6248c3106f2070cbcf80b92372144c27a855505fa0cc4b27837b01860a8c3648e011c0e574c5d182151bf5301e30a81eb2aed285e50b837929c6312250bcc4f06f2285c6038001186219441bc8309186202e49ca833306f6360678a826d1c19285e1bc82fd142d33260408a78998f530c13a4a179b020de46038a1718912e2609a816c942f0cc41bc934318620dd41bd979f068a110405c941b142e332466394492da22e22664ce0f19915126a2480b9198e19442f686b52aba3142a0dd39517d536061bc973f1891301e0e18c48971b450cba84a2b868256e21dcd7372ea10de65688a490772301c6188b8d02fe0d3c0e09305036a4d5425f81390aee11bc05c837929265d9c1518a2b1b012e361dc8c07171a4f763b897a70a0d2e3660383b9171a4d549ee8c2286f330c405c8c0707724d541bc957f06ed4fbe198837a971b0ee460393ef06ce0da45c6846f283613c48d28c5b0752145421c9567032655347f386171a524dc4123541b8772301c5c6846f27de0da4ab78c310172506cae45615a31a29e2ae4cddd08b6308aab7c06d18452e369f78351171a30c2a57c3ed07561a82a0dc9991c412e365c690fb18794fbea5783330772301c9f7846f283613c48d283a90a2a529c21c82552ace57acaa6541b980e0ee4a768c31017228ac045846f2cea107c618956f1ba6377422d834d16e94fbe19994b1054230c400596152e1e46942388517294e5724678825728361b449f786a0ae1f0ccca7682a11456022c6e24ca58892116c65256158542486aae4c6670c121b52abfc33305f6030c515957ea4130aec13a518d8006211a5c6c541199e2e3465f81730892585490487752d2d301e61880b92b920ee40e0834f1fe612fc4f78c07066615cc1bb94a704be3832603cc310ce2030c2838c0723195c261a69312ad2f02e42a083fb2f025a5aae4d5c914915bde2358576ab9300046188b5b195f118405c80cd195e51aa663cb8719965b2c663557f81163602ab7cc31197e32a4237845b00da38f44cc8ddcaad716342c9869aa7bb30c405c806d1c1a26646d34d338e423cbc6995395986219c40618c071c810ee656883b91491312e05c893e8773312cab583b9066a0d3c3b2817f063e4e5461880b9189a4f7415f8d5117c54f76bdf837301860a8cae48e268773312c19a956b069e1d940bf83212fa630c4624845f07724f7417f95232e1256b46a153dd986202e48878887116e22343ea854118a2117c626916927ba03d42f180651a822f8aab5cc4918965f4cab548e58ca211844724c4b9492313cb7b834f1896)))) (q (q (ReplayFast.packedGroup 6 0x22dcba7907fa2d21c542f195129243230cb8a848e8fff022415785cd18c91e7e182853d26460ba403286e30f3e03d22e6c55300020ca42e696a11ddd1736b508359039604cc182832909f614f462c84d51fde220c44688870fda40ac88088390faa22dc49084691ef60d1449780c72dde03cc0788105016a02c4927920d031e123c37186e90dde1dfc0ba837d0e9619242f190a10d663d540e985cd0ffd0abe04482af20fe29445b191e118ad41fe15783590652073c7779247066e2d0a157c359039e000415782ad1da50abe157907f064e2fac1818c6506b2073c2438a5118ae042c4ad867d03d63a3c3718f17258a1d2c2e7803b10c941fe1578359039e26ce9338eee855f0d640e783291dde000419b89b306060abc76949b38652479c1ac81cf065214f43be8c590dc6248486693a691d31d3483f87508fe3076c0ec82448c570d2c25484a7033605bcba745cb869247f4b57835e8923491424845538652154a2bdc757065247f22a9c75723fa00021ddc1730aa60ca4044853d08f6042c26d943d0252063c37186e90dde26cc4d787eb0fde1fc43fa915d10da22dc4749225028a27dc31582eb05da01941c38bad255230b41dd83c1078621d435985cb0af549ce29e8001134e26ac52883490cfa4a243cc871b0e321d74bf75247a4e60d2c9238a4b11922942939d27323c2294a939d60f248e2a12926c34916c9479e33e83490eae59323bec53d23ce4934473850d0ef9499e19b8beaa49b14f43c091e714a2294c47390bca3fb19f41a4964c8efb1df462b895b14a1479e8a188711fde106c5255193a3ce30a2851c0b923263fda68dd3711f59269634891e68113428c8fe89a509ea4c6c2208d1b037e02245b09757186d47f604491fd247f0ca4630522facea0a7c06f8e60a3fb269485180892cba47f2901c29f1ef546ee26b91baa3fb06e45b051c3837e3bba4fcc3290a0d23f68a683430ebe0e14aff86690cca145447e912913f25d22851c0892146121c96d8ed516c1447613e8275015e0c4488e818ca29b1beca5a50a3934a04cc1aa914d25992df68518b7d251d45360638089227545062be860b2aed44ee62a912f989630da892c11b24e5269604489a5149d448e19b8faa96ef19d413b49a5934a2ddc0448b61068e5cbcb2d9759064e1fe4630902b2eaa1b8c20d5103a05654a24d2cb77134a59d404489110cea310c2128c36934b2ddc789808918c22ddc1aa876b02fe5fd404483590002440c9578be9126e0cdc12b82551a760adc15a89a512e74cac4b98910934b26949158c2908ce516461b51038112042c194853d06c620c43f6902b2202493c3b9818b13ee1dfc2088c36a1d70a7cb5850d9a85230da851c76b24993bb60928c53839e461a5bbc95501122dda5c1c34716c12dde5278c5523c22d82526d0eb13ed25ce393903892bb01448e349599d123b942458eec92ab0d64b68427784ee452a4a8c5cf297a41b24a1d2770cc6469a49bc3371bb124461aa900485cb4cac13bc355099e4b3207ec35502fe0c92044c0fd011209dc172490d88925a5a484c0332f2a02fa13bcb7700164e343908305201e504ca898011002e00240ec81dd12864c3435f827691fb35ac67b42e581120b9407e473d82ba3bba172c2e5032a1c841829513271a4c3435b86bf070a403c0ec81dd0e7a0cdca37473d84ea51ba172c4fb0e420c14a89911b273e3aac38386f705c909de05f808704ee5152172c721261a4cac34886890d7e1af41c2859912ba25648a08950811303f4172808888972cbc5aa980116ad0b965bb800b09e61c841ac82e5032a480c28985170a324df43d286890d1a0d14225873d1211112e094893728cd0b961ac82e516ee002c2798721261a4cac344868d240623f48968513089524265bb800b09e6504c4449383247e1b8c2f18911121a293448449438d861adc89d92d885cb2ddc00584f30e420d64986876b26561a2434692030a261464172873d88960b3c67b912c88971c849958b77001613cc2ac89eb296a4364008801b02762772172cb77001613cc39094132e4e48fc4a8894530022552044c0fd01120b9438186e3032a1c84243930d264e1a243468385068a44b422593cb05d6470c5c18329122d112e19b897285cb495ca2681950e42121c98693270e7a52d43488385068a0b94175913d17060ca48df8a8314d629f422589429707448c52542e585ca5072044c08901f90e161c2912e96fb1a440054b7ba20659924b1c0110012021480a42e583be002400d81d902460b92044c72126561cf404486af86522d8a044c72126564c9c1a2808905d61aba39ed30d0d22002c3b5872106721c0c0a586650a3233dc4ea46afa2462d72044d30d0d22002c390835926560724346868901121d2c4a5912c81131c8488d930d0d22002c34686892656181c30a86bf0a3a022489689d48113004400481d9128a022462940fd800203f4357873c92c31624b8b46afa24a1c8427d83050ea2178c44486f7214634f4ba486af02e619d4b2e8329135a26a49e38e8d188a1ff422a91fc8d5f1c84ba486750a560d14357896112c64f1c5c1842516f91abe33a832906be20d435788b70d66110422a898912aa4f1c5bd512589f61c842ac81332f9a5f2c8da851309a25144c08473d8e7a0002757d14d26f91cf639e80fd06b25ebc0e58d3d09aa) (q (ReplayFast.packedGroup 6 0x1fbe23793088f831d24265981b07da00e47e383a11fce1b2c2bf92ed0d41106e085818d03aa022429e87c10dc6106c437887310da2e443df87f511c61fbc4568c39111e504c1758303028601ac5d5488f89b65644615927f0712116c97947ef98ca30ec19491fa8f8306340ea879f0216063499c87ef06521f04615980117551fbe08587c10172062c3f7915d10da54a45ce87c385da507a3e0cc390ffe2e7a3cfc10b09e614f4a0984710c260bac3a484cb30360fb40328387149a050a3bec2ed23e91c76032943083ab0754315c18d055f0d6438197bd26720a9a0eac18d011214f4243835903aa073c1578c5714a20d2426a8fef12b6042c441888d0dc6230481588392dbe27dc1b0838705d60bb45d590a31a6e0a7c6cb82b51e0a3a12157c35903aa073c194877d055e292c2bcc3491c2d0abe37183290a7a042c26d81fb2cca0a664468839052b0d241af41fb86520d243ff835f174a20bc41888330606562c88b915d1fe64acc4908c0083ab14f46328c5914a60ca426a96650216220c3f6902b220248340c589f70efe104461d418d831a4564157418d800207ec0c68fef110e22dc440911703aa0c14157870309f6022414a867d2e9e444438a874f0bc655645ab429586b20c140e591e085270d1c5b241fb831a3fbc44388b71102445c0ea8305055e1c0c27d81fb0cfa5d3c38a874f0bc611a435941fb83aa0abc3b2833902fe33dc099818d1fde221c45b888d0faa20e4441902b09aa0c1438180890a7a18ac460836108d229cc24781fb070e082c4da8c3b1fee539c9c580c701a2019410f8c2d188e55648d483a90cea1834300977b272507ee0c6853d01120abc0ea87650672121c1828fef111a1f5414c870308d2135431588c11a6a463c44388b7110640ac440881b027a1dc42478387052627b40fd42939186135429e8fef110640ac24785a706fa11a444687d50fda3fdca7390a527160e3406480cb02ea01cc3e087c30f5a223c2bc86f083f705fc67b862b03020c1427d83592dfe2f343cf82e103f60c4414980c7035a03cc032936a852704cc27d92b102aa4aa414a84790cea19fca108cb283f705fc67b90b7125e0c840aa80c704a2095c14988db03f6092a315c359068a24bcc078c3a85331c0c1ac82ab054e11a40618bff292e539c23c871d2e25063615781d501120a6462c83050e060d641a4835703963b2415682ab2bb6041433e853d18662d740b9862b1bb61fac43488b1031a123c20692ea85330754157808905311fce8b488b11176445c3f989058f32233628690a485333164182870309f6121c1ac833917ca30cc23087910532041417495db26e20ab448747918cfa22cc47786b3254a5d3a14cc461017219f41a487ed214a14343cc8df911e61f4440e88b701ea1acc10f902b0fda0c14381813d06b21e4414c80b908c23fdc9a89529214a03d435980c901960df41c3838d00e605d403285e323521f044ec87ac85330c143818d350eca0ce40bf8cf7231e060409984fb13ca2f14aed8ca303d60a6c6568299119a02fc00693c101aa028cafc8155052a092c2338619193d2336920827b003e198c7fa807503fe5ca214cc25106224e5414c4791a0560c1438182ab054e030c5fc80b908c24d44a948dff1be60e1c5f9815525510a5635886b30c8e178c13d874f049602fc391800d0411075615780890a7a47f40ea8a4b06922414480867d09aa3fbc2348881111a221ca2b911710721f5445b871b0e321e441b094e722d21ac410f864f10420be20eac359055e1dc4044853d02160d2433e81d50216073c2438be5186602e42309459184a0a541568e851bfe586401d8015017d0a5619c87030606328c0f595db212e0ad4391961910ca382a0eacfef119a2204441871b0e32206c88b902b0f3227dc3ae837d0b9a074c0ea8294a3fb1c0c29e8c5914a63fbc441888d20561f544fb838708d230eca73945900ca01ac5d68c2d06064aa28f0cb6518b205cc26a8fef08d2223461d87d528525a4ca73457b8af6294a69ac11b1a69463e3b2871f056e463a69ac34303ea0ba2651c3431a6915ee62c91e116c90eee0a280eb00cd0abe0008089055e0eec2bd8c6519462d8cb848c389947060418284f306b248ccb6b8133037e488c1a2936b0236019465196f3284a0ab46ff80b91871328e0638ca30f9652b462289a9135a5c3a651cff701e6119c65151e583d634dc71cd1e505bd15ee000857b1c71403626890af2f6138e604482af077638e4b398b649c730c1419484f324665b5c09981bf068a031c0b6835f00ca20d43e880f308825f2a3c0c53d0f010eee00083bb14a20eec04482af18ca136c1a491fd06c20bb45d5867d09e6121c61c80b908c243eca2c8c45185611ac30c9367220a38e4a12900ca44b456c3a751fd905e20c488b902b24e52d3e0a280c7169d428e03292a92b210eee000832923ce0eea600c715096a425c8bb8bdc87770ca404483bb06be20c43f692df187524860f5833722021fb4927920d03161b8c3bf80af1a6e191c3e7c31104f50eee1dd8329011214f41a28a53021624841758c010dc61e063c087cf0835300686692cd018e428c61d4921980230ea1ddc08914a60eec5b247ff85da01ac202872c855f0abc00045cd9fde220c81584d512410abe15783050ffe02242e68c571fde11a44408887222e) (ReplayFast.packedGroup 6 0xc9c085818d03aa0b6c2438001069219f461b90fb08c2310ca2c8c29139e178c3f9462b91ce0e2e0ea862b05b606341c58a4f21ce30a461b86e988b65162315c1d5031a14f45278c611346268408584db0f021d5c1a486ef0dd259341af86810d0620bc4188833222e1fb48ae92b3031e12d40bb817500d205121c5c18d0716293a2e6d74f0001172e1c48fac8717042c2e5800085f314648b242db85b607547f78881031a0be4ab88b6085f3075431582db12420d244738fef111a1f5441c88830fda0ca41938ce1031a022429e896305f2268c4d087f506c20bac4108ba9071619d43428c43186e44ec3e080c723250e2e7f788830fda268c4d087f501b6214c44091170a7a1e6c3cc871b0e3214243ae85cd0212062461b913b1fda0324065838a904319a409981810eca05fc67b81eb053e21c413a9463216e06ec12a95f302be00cc02895f5003d0be64b1813d03aa0b6c1a48fef110e22dc44687d51072220488b818d134626840008c370cfa4a2422e83612ab21ac438d87190c9e208417c821f29cd258e0ea862b05b60d2426a8329031a268c4d08a4f0fea042c86c4921831a2fa2473c329117f0634630487183d60a7c88e47ef83d60a7c65182df2c86046c2ff801f00ea093a3e1c15f215d197e71c82e08c570b6c0ea82991fdd0b6e0c68c5483ab06340448c62836713e4a66418d83aa0b6c0d9818d0cbe1f0c0b983052826112c315832918565d2c61c462b82e60c14a09844b0fde21c46158c390c562eaa438c30509f64e7c225885917d51fbe1a58173060a14f424388bf0dc63d443a58eab0c0e1c5490e839925660cdc7d688ef09164c923e1c7c30652112c5b147c388962d8c18294130a7a1f0c2438b5516ae2cbc1c4806f017221c49c892e11b0d1f0e1829727269e1c543cfc6e306923baa38ec11b03ea0b7a32fc2db031a06cc0ea865f0e3a39d422581cc8e3b597432fc44b0d5e0d242258b63060a2d7426a910723121b8caf742db83aa06cc0c6808905b6112e3b28703060a48845f883390296181c8f587890a32197c3618cf70706456a16dc30516ca05cc16d9413089632ecba58caa8897504c194844b02e62eb461d8c2d0c571c7424e457ba2b65482225c4fb273e21645f642db98ca2d94194835918b23fbc4408883194e1fb436c810505b6049414993be85b7072c47641ff8e461c7cac641d58c5607540d9808903fe294c50d82eb2fca29420ffc1d505d606cc04481ff2c62063416d81d5036615ec371879f0606112a2bdcb6306521e0216dc1d503662d74181857a83ff0bac99f8b6483ab0634157818d036602240ea81ff05b615ee7f7888522ba232450d8b2f02161f0a16dc089031a06cc0ea81ff05b6504c225834b0af65d84528457baeb244f41768baa8897112c50d41ff8af62d940ff941314a62eb461d980118590756044818d036607543f78fef111a20e4464891916c51fbe044818d03661fbc0eac57b06b20714243934f0dc60a4c0ea94132756319419484871e061e0453648c99192266c5284873866e47922bdc55d0af51fbe0c681b30a7a0b6c2799413269e5c9c9cf86e30e2a21644fc83491dd61fbca1e8b6285b70b6c5ae971d14950b6e1a58b5c83ff583c0eacb8f19a65d6454241b3831a07540d98bf1060a1c0c3b2817f067247ac3c48cf70d860e0c8f941b383aa06340ff8133037e46d428c81b326aa13ec1829223273e4dac0288d0f269e0b6c777885913f11fd67f78881222e14f428681850f321e5c34086830e32173238ed2170f8107fe0ea84fb031a02240c087f510e6239c7f7888d10721f5448c89ad13520d241af96df03fe2eac4908c3908be1f04a73871d185524863098c2b0f8230e20ffc305026613ec89281fe91cf239c62b41ff8c2a07ac14f8247180e177c0ff85db26ca007a473c3050d460ca43ab88e7174a26544c8834906be59344178831106a1a04341911722021f4495988ad14e21c5438c86e30dde499443d8c2511461f0432c48e786520c1427d861506920d7c4178831222e44049599151115921ce4398fef1102239c7f7888d10722466194829491cf3114229914690e721cc62b488fa3662502439c3290eae30fc1a486852c991fd643987f518b121ce0998c5910e632ec66180d1240d21ce29e832910e64b340638c3b240e311a439c4d5068a23023facc6509aa060409984fb065259943fa888d068a20e43ea92cd018e035c06a89b51362007c08d917b2dde01f42328c2c90db1c8c42cc29f180d1fd626a83292cca106e446883906bd07560ea915908351f0622d806f29cd106e20d818d03aa02243fa84f3090e2164a098471234a184c1818515148a21b43e0870727be43ec53e47c18c2647dc3e0486da8260bac309847109e60ca405c836310621fb44299101031622b45388a3509161b8c32383371a061d2436a86cb1c56291c26591ad284a404a42cc53d0fde291442c86e310da29ac518845b1d3e01bca2948598fde2914045853d10b229ac51880b909ae0e2422d806f21ee29f42378ddc90b30ca424380b910b20bac3a58607073221c41c48a4290e33eb471a833701852166194853d14860e2422d885923e11fbe279861526720c0c37187070ea24e7c4b18a4510da246453580b909ae0e2422d93b90fde29f2436c53d115a290c47388711d3d1fd620d808914a5))) (q (q (ReplayFast.packedGroup 6 0x4cb4912419ba49a2d9400087f706064eec1c3812112f213b42a485370e06286c270910f0f0e4cb45ab88830c8e1d3c22e88530e2a597c51c413b803604645ad80012b6a14dc618845d0aca22046539117277e314425a96e682331c843af81190fee42cc1669194823334f4934834500362d6c9148a488037006c6248b5d2c1e25e452581730fee041491887f90fda4294619401b8ebe31243fb9195059a42d2008c06906b2072c04481190022239c00d832902762e2a00dc5a116b50046008832900361abc0b9834b237e066c6538881039a14dc4cd856508be29da00dc01106520d640e5801b027607ec54487ff19a507ee38484ed065246fc6708721117e495c8b68705216614dc17589d5122e51744ed413b82e60ca46628c310172117cc14401b972e0e2c5c540118022006c2d088c90f260b6a00dc01116c62d6c2768b5d03f62d5a008c3b50b42239429b801102e6501461d40118e1213b423f8ce10e4245b438289d50022006c09d89dd0d224df45de8517068a452408288e11205239662c88bf8e1213b4670872122da1c144c989d48b4305cc62484a3a80a30c21dac35903962d6c5b2838b8e1213b423f8ce10e42495c8b68705265247dc0459799117e275208cc06906b2072c04483b50f260e2c473811887170e2c25183291192315a251c35903960e2c25189b2871723941c58b5c876b01a41ac81cb01120ed42d088e7860a13ec384811f305605949c789b0876b0ed447383291a62315a473c4a302e646fcb6044a39c76128a2d0cc4f0652239a1dac069011223942d0891906520ed45c98293215924661da8b9691cb313c6188b8706522392382c4ed0e0a181c3a447f388864b9a18bc3050e121fca16dc31712321c5499482da9233583c0b990c5062d0b6e16d8a4a862f315c62c8a4b0eae0c5a482c691261922fe0ec96b3128922b683e801f04aa4c5a452c3472cd91ffe4cd8c6487172d8c50d80010e1213b488788830fda440442984e107162d5a1dacb630e1252d41da82eb1436443c44688390e590ed627687210e9e286c0008329221e221c45b888d10720ed2251cc570946292a3f9d0cd13b116860348b5c8aa744b499c41199892578c5ad406980d24564044811900d10c664188294823316842a291b50b42046418c85450aa64b642378791987243ec622455394a21c246be8387213204142798c39000202e4230840526322eac18187908633168408c855306521d5c2a291a50e120c6438a94110e960bac8ec45a1823216846278757065230c427990fb187a48f4237856f0a2a0d24b26867508762f8c0d691228b43313c2a9c55302335ebc08c81bf2dae031c88681bf199e168491e88a5186232fc6529157195116862a18329117e332a08cc5a1023117363f6910121ae12722d0c5452f5e13cc38490991afa041409083870b424b648d2933908de4a0c4b2808b0e960b342e68a8914660ca4a3e45cd8b9a1ffc5d645cd997632ac6618541017201b427290f68b435ebc63280010652150c0db8c3a853313b4384949a80d31fcc0448069015616846248c3108be5d444408883111a445c3f687d50532112c0998349000219f45398904853330c414c97508b4302ac1ac81cf1892292429b8c3109c2443c05c845f111a20e43ea83492eca0d84a7380c705d60bb403692b11746308c38184cf212d01a63f98089123201a409989d883f70ca4ba889e5203a220c1c3810522025eec24f40698fe60224034891903f629448878881111a445c41c8349052a0d84b6f82ed0b9a2eaa0fdc7f3011201a41948578829301ac176814880d3246403481331122315c38a832906924acc083d0c1052901a648c8359039e315c3ab85430652292c4ca899109da1c241a489ed052a30cc0fd964d105e20c405c90fb020a041c33a86810d06445c3f69101032230fc8a48797115a29c45f281770a2a1c642d083370fea4a9c034808b1b3527b61ac8eef066e0aac7694919989230c4ba8888d1072246462749e581725d44a0288830a16214c7f649d98e12047cc15830522f61e143a549b58d224df2448c4ed0e12047cc158305112126c63c2874e8fe7022408c80ab0fe60ca4bd78c6492c7017421a91c68fe7022408c87f312c65ebc61d4963817213b4ba8901d110604143f68853093a142c7f683872175248634e80d12c2d239e0008c4f0a8622fe61881b7817206dcaaf4897865229422e6c70909da1fd499487150b9902ae4a980aa88431a1421095a890db11fcb35906882335ebc62840ab8eca05fc19c8cf70ab615240bf847f0eca14b43fb93bb00861c042768339231e1e1c08c93c520ce59ac8ad8599112e180400f874f01560af4a3647f58c2a0c0c436874e8fe75ebc62c462b85023d92211c2811ea90e2e194845d0ca2353cb30920d070e413a16dc2ed174907561c9849e835f1944a74418d86523192054c4d70886108a044c08905b607540548507069606340d797a700024c4c61b41af917e02a60ea976101130634490862b16c2063416d8337071613d42aa808906b204cc0df90b72dae05fcafa88bf0a8e1d94bd3857119ee3b3c1568d150a5a06bc05480dd00a252440b682bd0c8651b23c0c105031518ae490818d16c20ca419b82db23860e2a202c2ed00d610148fa418782e2061cc1381ba87170634527838b05b627e431597a70eca) (ReplayFast.packedGroup 6 0x1bce47f932b2a6e15ac38a835502fe1dacbfa967500164bbc17281b90a7a01a426c801106b21bcc19389f91bb243ac12a91c7061a41440019349017e6092379d65513b917364ec835f126627b419485cd000214f439645cdacea0ca403486eb0a7a2d6437980d10b9a1f3490249ed865201a437589ec926727d44998a1a93eb0ca449989f50a7a00040db8a4493eb24ccb3a89110cea29142128a4686bf06341af49dba1da12d49a4435f98ca276c1af89d893db13d409981bf1e323034777435f80d214f4375835f16c927768ff873686bf30ec05c9233068a477ca0c835e909f01a4178810b0a7a13644278363096a049c095883110664d243f6902b22ba300c376818b1232050c1e1867893b72764632893314a527664ec817300360044a2489db2cea30c405c965d065232f4224982893b727640b9801b2d12333a4ecc9d900360044aae95c893b3006c62849d789ea006c0088c312892439c909931b16ea1104237917f170107ee08281fa93ab4d3468f401baa2a006a4e9d437064122be23288ae93771124abc49b382e626ea4d8c20f1f85268e1c1942092df1c1c4b749a18b3634624cdc359255d2656c198068878b085c1e2499188925e024c6d1e300d103f63b580fc92f700947f14955882247524a2c76d1a9124e62679090926758ec03449198a7a27da48bc02713e9089602d82248a37044457143eb88da0faa219c51b0865240e450806880231cac00848e58d1a1a24348800b0b3104fe271813e859b0b348b948e185f655423f8d4b12b4510763f8841c8a1f121c28748d989f2605a466c3012e05232623389d6914b0bec4e948258e464c223b3c3830ecd1326264917c83c301940f0444388862092447c44f22f11fce00182008037006c9ac479fafd639222bcc54509d209f413a80a12cf10b6e1788a1a80371fcc452834b0af2047c3cf8069037e006c16d888f05d60bbc45fc35906ae2eacb2e80cd064e27e414f81eb1cb23a4caf995f12929223e45285790a8a4774371888e914b15e43cf81bf16c51e7e3f9857900d21c5c2a185450f3e47723f9c01b0fe63192447c069068e430c25496468fff3f94b3c47f3865215e40df801b2cba2d922bcc0690ffe1c5c3f984e705e215e41a48b7906c21b8c41788312132445c3f68c39020a23343cb47ff8af2006c63247f394a215e600d87f30af255fc034457980361fcc61d806905e20ca42bc47f394a61e0603482cf86524c2a160c3490525006e16d854509d211fcb3a918b00161fcc4b282c1037e477408f87110dfa5a94b5b897b0f0200248949675001615541899749099e1c9c0b5801b059e27e4ac6827a8037006c5b147f385b60b042a291dd0e2259d400586fd09d2462c08f96b7001244a4b528781065211fc00196750aaa0c4cba484cf0e4e05ac10482cf30150b0616d967506b20b048d14781acea002c8c584e90a8a4514b5b800925dd0b6e16d80008e5b06dc5ab42db85b606fc3968b6302e624e461c472d8652150c16d81bf036e1bceb2e8b568af302e4396893310610b6e16d80010af21bcc5284705aada01a2379c0692f6631922bcc0010652150c0db91e718750ed61789638864b4f1c8a542c182fe1dac1aa82c085b715141ac9537038901a603483b48583151423f85550a5a190c19282c1064101a6a8a8069065215e2034c01118c21bcc0348011186e318c05c875705b60a52379c6f300d20b0e2a2953685830b0416190988de700445b0967318c1168615a92968af300446304445a232186a16dc2db10610de63428349052a223cb26882f09621424b0043198ede0c6216dc54305b50c6612b864485b71fb4880878121a907ee05c818b0fda0c620e6c68b04ae0de20cdc4530d0a1112044c3fb0fe501a603482db076a25e4044801103f5022616d808900d20ed40088979247e15e4630408980d20b6c00880890b420ca40cd81cd1999066e194817f05b604cc0cd80110ed60d54bfa92cd16fa031c6258cb88b4301a400885a118c60d54891801106be20dc8a1975117f9168616d8133068a4b34063801122750ed6008808918990b6e00882db149d0e2e34297b912810b6e16d819b01120044ae485490e1e1e1c334801117d10b6e16d80690022318400880890652318c4d189a10de50b6e034801112aa2e0c0088a4f00220b2e9148b60855f5fd4165860b27fd066e0cd8000839b25e466b419b839a066c0348089002251241578979247e587a157c01118c507360cd8069039a0224008944912f207ee91f853703f605cc45241fb80222d820e6c00101120044a248979247e2444172819306aa0d640fd82ab039a3dfa0fdd32b0e4e0b944888937066e40e421884691f5d0736bb782ab1ec609fc7a5419b86b2073c0088ed305560224a249515066e48fc777413b86863fd48e640698022315200dd03318710046008801b00d204662a292d080d3004400d806906b2468a00dc01122b201a4044898d2cba2d6a008c011055e004403480890036046409d819b039a1fdc082897903f60d2c0b9853717ea1d544cd88d90fee04844bc84ed25264eec2a4870306b20a9c1a191cd278a59ac3318903231e3fd48ad86012e460d820fdcbad14a60bb4a3d41cd92f2493450d8b2f221e0bb4890419b83360d1c91483030fee04844bc84ed25264eec2a48703120628d43c386632cd6)) (q (ReplayFast.packedGroup 6 0x31c320cff718650e4e00d8393065231644c9838b18ad0e4e0bf835d003601a41ac83930c820d8c1758c5917ca265c4c9893703d606041aa876b0f4a383a320d55706c50e4e0bf835d0266006c0348641259a0e4c175955718b22f944cb8993126e07ac0c0876b0f4b36c414f82552c4a537caf9439380360e4c5f2835d053e0cdc3e7439380362f94320801b07260cec62c94b116f90e4e1ae8641106a1f44419887f0036315c62c8ba50ed624dc12b87a50036264c4cb8069097a1c548d393351892047c388849f18660e4c3e08c248f9b5bf4a18464180360d5462c435d946a01a41ae87170c821f3448197fd11011f3600d835d0c8201a4b5f956c8c83212c000806906ba0d249748a511206220488b92f10a1a14dc320832700360d640e788830fda19a438282eb20a221c414f8ec88e0b0d244c6435d86ba294c3e6884f02e61c14425484f94360cec351884b109e0cec6ec82551a760d5400d8359039e383c25291870272037421894d51de63b2c1ad825f1db2381415e81891d15213e6ec825500360d640e78e0f094a461c09c80dd086211a4773484b8036292a3e6c01b06b21f3452983372da207248958a2286bb0d744258ed51205212e1ae87cd0036065454288fd15011f36034801b06b206540e4802d02e62a0c382d49d12050d761ae8705144a23f450f470580020cec3b2817f19ee0e2c529464189be23021aec89700360d640e79694820f1dc428397a70001006e083801b00d21c5c0b9982d0c810b6ebff92f083f714f42a08c30828711bc48a401b8c821a8c008801b1bf607ec083819506b20ce40a19755122a1b8c220853d00d213640b98e8d2cba60a43fc81892679050e3208107068e4c4c61d410780d219040a1871705b627e408342db85b607ec0a1879306ba1c14175806905de1904a308b550eca0ce438b87cd010207ac1a4974f11e61f4440e88b716ae0a6c7fb8b59018e40423e6c64102860d740fd801b00d22ccc1a4846121f648443e68b348f9f0c047b442db80d2050c1ae82db0e0b190438281428f9b178c4e7435d83f6484c1ae4791820a52423c0c5f120850d7603486412f6601a43c882ef05d607ec3b286410f02006c008871706b2290c1a491af2e9e0d740f5833911e61f4440e88b70536291c52289cf08c2505a3c8c7050c83190400047818c8201a4a3080008de73f149c88e3c8c834f740fd45cda58a576a24ec53d0f9a01a2202c33b2d5252c47fa438b86aa2df21afc58329b1050e0a1835d861e07ea0a1c1fb06765e9c0a1854706ba06e48a697552d521c343238001129e252c5ab8ff51286267434a8b5886bb050c0fd921316c9050e0fd8143061f1dc4283414382860c3c29e81fb0a8e01a41c5835d0216276c371878700d207ec19d8765021614f44ed86e32eaa30ec33586472f4e0d143748001185a2d944ce817f188e0c842358d4304ce525a0a1c1fb061e1dc428381fb067214f403485472f4e0e2c1b08831106640ac8ae835f0216276c48c81430dc600041c3806500da1e1cbaa8c2d0c8e30ecb16899d188d0e2e178835c86bf07ec1aeca531e26286a187c1fb003600444eb95c883f7006c1af81fb0f2606541ac8357061e0d2cbb0817300d21c5c00889a90c8260b40c08e8d29ea55c42838c4500022004193882f08de23dc1b091ed30260bac6738675117e07ac14f88cd134657cc0aa8ec8861f0d2cbb080112b92173452841fb83f610143798b6306be00443c984f50aaa04cc0df96d72bea0d64769830f2d1a0ab20fdc4050de62d8c27a81bf06be1e4c0088555026657d4b6b81fb061f04cc03482eb19ce05a44d49125022a5c3c3c841fb83f627e4193835f0f265b5c27a87810022155409995f500d21c5c6748c4502fe06fc27a846f0ae2145c67b8515262248cc03484d902660d7c1a4871706c22de441786e3222e604c33a8437099606044a2970f2b1a046c0fa949105ce50943e741fb89ea06fc099835f061e0bac0b481fb18710c3e919806906be5b5c27a81bf0f02136406383490e2e006c1ae96c3221620bc4188833020a1434284885d222e1fb443f94910716604c39b80510cea122c24e846f0ae21454953931125c208247728ebb061e0a0c760449d893a32c23c0c01b189d1016379835f080a1e02083c1072e9d1e0603480012f662942202c6f306be0d24351806900360044ae484d9109e269c4d58a5102160bc42028361208620bc419911722ba4bc4c0981430eba1a0c03692e28de71e041af45cda90201a21afc5cd06be1bcc0b9819500d20d1c74680cd0a0e329c41791ed175648bc396c001262630e214dc67f05351bce63285cdace60d7a212c0b91c650abe3b5932b12220b941aa817f25de24dc3928689032643ac8f782ae86bf27641af85cd16c61bcc0bf876b06aa5fd40dc806909b2006c00883590e5a0c9c4fc8dd91a76095c12a800114a226b415b82b502160bc44998425188a48ac61595910bd6119c8c2884b0285109633f842518711ef622a87bc9267294418682ad17563b14748806b29f653946dc484f8a7a01a452887cd82160bc44ed472d837229444d3884e8de706e447f95370ad60d540bf876b2fea59d400592ef05ca006c00883590de61b8c396832713f2376487581f7238e0c34a7d82e88e5b01a4008872d21d62faa396c359061a41447b896211f3d) (ReplayFast.packedGroup 6 0xb644bc94490602061c4468b4310e607ac0008887116e1f54440881b00360d640e5913705362d6477d8069000206340c3846900360d640e5801106ba25e4a248903110e22dc44687d506222d5c05c8c4b29ce01940b286af020a556439888c28d5f031c33a82892af637f420180be88370634481888d1072220488b8069030e106c1a498130cfa47b459d441b830e2d94000876b031a061c0348b2f265e11745ab42a7854e061c1a4879300360d641ab81cb1df50a9e153841b030e0d7400d8b43068a0c041ac8337053e072c874441b85b2061c5b288fd16850b660c386af031a106c48142a7854e0634481888d107201a40c3834923da2cba153c18716ca0b640c3835906522d8c47e82a6885b061c00d875885b3061c0c68995165d06360c3801b06b2072c0c682d908591dee1ac87b48eb30d640e58ee08a7b0ca400d8c56885b006c0c38b5c831b061c00d818d16ba0d1c5f28c5911fa000414ad3131865063600d842d030f0d740c3818d069201a44818881222e4bc43ad875d0a121434c098675111a20e438282ef05d6221443f888310a61fb426f87170f2600444a0974f052a1a0c193853d12f200043ac87330dc61dec5f1897112ea1bb443c8bdf243a21047f694290712279a3bdc9790a6e156c41082cf17462e8428a8b9f254e02e4b4c8fec8eb301a438289031102445c29e8979111a20e414a92f10eb61424c0992e91106214c29b87310ef62f8c4b8897521ea371c0c4875917bd1dee38280690e621c5c4818881222e5d3c29e800112f2223441c8295064e4bc43ad85090a1a604c97482ef05d6220c42987ed0a6e1e4c2ad80111042259c4b48ba31b8e43d40c48b9f0eb3117c20c453d9206223441c8295064e01a438b8881222e5d3c97885090a1a4ba4175888310a61fb429b96df19ce000414f8f7f10e2191c61c845f23390b3e19d8669200506360c3835d00d21c5c099801b06921d6418082cf12f22f944cb899318920d0c26c853d031a0004944867d186623bc47888f308c240ac43f88b70d6221cc4259290831b06041a181eb060204cc2ad829f2282517c12a82570fde0adc1888599216e4b346a385ff2be61f0c0c642cf803601a41678c568eb3006c03483590eb20a9c4bc834306b201a400d8759054e0d24aab8361105e445c9788755302619d4419887f0e2e2e946248ce92ada136461f80010f024f943348c250dc64a9c28a878e8eb30d24aab8361105e445c95a8c568c83574c7a54393a78a09f20dbc85b2891061e1c9835d030e06dc1ac801b1c1e190419c8dd9014e00444bc9449018e05fc3b583552fea36c44818887116e22343ea80690a6e137c3ac800108d23fdc99780f32eca01940c4898711861b8c5ef800103022e7c18081eb1a6a092c00f85e301ae1acc33f8c2e8eb319041ac801b1c1e031c481888d0faa00047fb8995130e2f7c19c8dd9014e05fc3b583552fea095c3e78b9e8c83006c1ac932b0e2a12f448886751c1e031c0bf876b06aa5fd429b813300d2190419383292dbe376412a8257000226b4b2987cf175519064818887116e22343ea883900d20044000846906c65bbc3598105023e1cc44619448836f05fc3b583552fea2df41ac801b1c1e031c0db8329189630e200ec29f003906de1ac801b1c1e031c6258bdf00d2240c446883906c60bac4ca888322021fb40998937066e34ec61c81b70dc61bac61884ef023e5da40b582e9173e020483141b78d4614dc86d877b0a1a1d640c895091e6209741638f78831b07ac4bb418786ba0e4c0c38011031a25e4a24801b120622343ea88830fda14dc0998bed117e30ec10581eb08be02e4a7398633062012c08296f10c8211e43718f3b13e6391a0c6c18d00220d640c38903111a1f5441c80690a6e137c0998bed066e23044ca83631ef60d1415692cd18ca00040f580c7036e11a47989765209603cca8b981900ca202c7da856710820a34a248f55259241ec9988fb0830f1e944278bed0eca05fc19c8cf712f20604481888d0faa220c81587ed0a6e01a426f81330ab6004433488bf060207ac14f882104ea095412b818706221fbc32f89f0830f4b340c380652be522fe481888d107201a40998bad23da0d1496680c7112f312c61d484f831a1e964ca8bed175a0cdc90146418602576a1c9c35d0266006c034835907261e9419383290c820bac1ad955718b22f944cb89930002315c1aa8e0f1a76376412b914d014e213c0c080011326265c69a8c33017e007c23080b91c5a035c23b46418f4a0ca4193801b072605fc1ae813300d20d6462c8be5132e264c0008c5724760d543b58e0f1b6234ec6ec8181018e029c32088bf229612f438a9125112e007c46580d710ba30ccab48c3e917f0c04000801b00d219d445f8d35186651dc05f84611c4522fe37182c9169a5bc46124897860207ac4bc8c4909b21cec42585e32a0e576a320c069003625e462484d906b2383c0638dd900020ab45d2889711a61f443204897800217b491d855b0e761c548a58c3312c651dc2308d4b02c23daa3d2c39306ba006c03483590f4a555c62c8be5132e264c49b8e0f014e095c3e7484f8e1a0b248d396f1229630949e387bd187d212e37182c90e665bc49b947cf8ed60d540c081330f4e4cac25e8727224a58ac34d47a580360e4c1ac8363106a1f4462c80011c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eac40188152f36023c04c80bf1cca000c01f962d292523f6b1e84812a6e172e34e88fd1f6a2c3c3428b288227026c1db8fb30416097412f8f311c563ce4405880d108220b44aa8fad022637340728e65139e13c41db963d0ade12048e383dd2a6e016c12588fd1195044e1db824104520f7c7d88f551f5e1aac7a3409b9f661ed44c3809b0a8a044c13d88cd27222c0c57a85cb162d044e2a289871e62082c12f8e2b00523ce4405880d0f9221043dd81131b9a273e0758faf0ad63bba089c24125c23ec47d6841112aa0efc05d89a11f5e02447da91ef1cc9026e7d989871e621ed414e820b02263d944d68dcd119a1eac5738141100646d440a8a9d2f36026ca7a498784d2418c7158fad130e104457748cd935a37347b28fb3053a082c798827b0f562334401880b1f6a2054420979b011e026405f8e65007e10c44e4cfad122e3eba4d6cf65046608a413d8f55284a1f661408e6482270a74105825d04aa097c7988e2b00523ce440587c9022646d427a91b90ade1f646e680e51cca46dcb3d80591f6a3d544cac28d1f551f660aa95eb2d4a39949708091132a3eb2089c20b1e722034416880b1082200c40785a50f6a26b46e689c91f5a0394732811302832bd40368a0e8227082c79c88090fb200a40758faf022610c47d886a51f69044e11f928320423e7c02184871d32050408949c9882225540368a06935b082c11e824104523e7c7d88f550b9226b45738a0f05e217d24d6c6ab0d4a3ebc7da91ef1cca013c93849a99f5e102c7d64995882202ea4c9c09d1cc926362118e64930f08cc11a893292ef0edc23947c3a0aa4a9a118c20b047a08c411f82271b9a3cc47d88f55009a00944bd880b0f8a01cc6d783b70f8525d67d78e2b0f4b103c20687a492e3542c7324963886240e24abc4cd099640347aa49539b9a034407280e91c563ebc134846f0d9251f45564879940a01bc4fe487390e6022c6e6806b10f1252e0198fe690e7022c51688731b9925061478fb492675df47d849158a8e566a481c4f12ded23f634e8fb5104319f441048cd84da3ecc3528fb12e626022465c20b047e08f411882271f6237347988f550b3e543ca468f4688ab11dc7d78455196a1124660445588ee3ebc2308454918329540378a28917f03340688b6a909f2ad45af8ab68903213c240487980da2efa439c06f14cd21c64fe8aad23322aa2427c0df019a3992240ca9701be1202425c0591cc920c61448e6490432ca433f8b148fff2c241c48afa8fdf54c47aa47cf8d6a17b45a047c388f23eba22ac477195a11547d747818ce21e047d947b5993a11d47d747a59f6659147d6478f8cfa28523c0cac51476141a3bdcf9f1e625f7c10c95311b991d6659196571601196e00885410a8631ea272c65b16d10b6603684e51092457416c470589ea04cc91a46af802202e45b4464b80664d5a2e6c011173514f6b3b8eee893b0d346829854885b11fc3ff441b80aa2f021b1cc5f00010d76036806b175d0d0e33e868519050ce681a89d286533e7c192c36f1ddd0b669799176853711ac1d490132f1638f2149c011182d06360088c1e830f0044609413b80224ddc5ed406980223082013c1c31ddd006e5208011830e0c9400880271685004609d818d0ed605fc6708027030e01a4178813d003600441ac8293067237649f391612b923bb4a1342939206223441c8027030e01a417896df06c506360138069030e0bc490c898c8277006c0138be4824f07ac14f8248804f063414982d905360004034818705e2240c446883906c20d1419488832056221429b813d003600441ac813b2b92509c085849d0dce1bb46018919024a049c09591090bca0df40138c5312922d5c22e8069030e0bc4481888d10720d8444388b709ce50a462581772dda192c946413b868652c4000875f239a191c33586630276253c5ab91a708ba4dec3d4413b92a604ea16cc18d05260a6c0c3806905e204f400d8011132e264c000832916ba04ecae4810b18662724612801b18660d540008187027a0d640e78e0f1fe612942308a3c827745343af834308fe15248e6813b0cd61c9c16c4329830e0c96c11806885b30c94823429b8ebe0d0c0c3813d002235448ca86e3093a5722149c18d05360d0c4818881222e061c034813d00220a4c00095152746572461d810b233d0a4e3b28343030e01a4178813d003600441ac8669239a5724a13812505b20d141a4895705250b660c3806905e2263214dc18d0686061c03482f1027a006c008944318b20d24ab68765000219a48e695c90216127437182cf1866145414d8360854f07ac1a185cc853720bc418911720562504c099529187e19d49538c24836f07bc8a0418d831a061c09e801b06b206dc4818881194e0a6c194965b2da22d8a14dc1b71206223441c818700d20bc41b141b7830e04f400d8c57066e0ca41ac83fe831b061c03482f1031a0ca429e870518c906360c3806905e206349008902831b006c0c3806905e231648ed8c56830f06344818ed5054e061c1a4829a830f0a6c0c3829308360d140db82d906b60ce40c3801b0ef50b6620d835d060210b20dbc00106ba0c040c68903110e22dc034818700222d8c80293270cea133c9168b55010240c42b38105036d0a6e0c68903111a20e420d8361031a14dc4818883205601a426f801106ba) (q (ReplayFast.packedGroup 6 0x39945d38fb50d4a523a1c8c0eb1b990de62dc826b03f102464aa88411152168c013855d005626840488fb5174e3992187c25d204d0a961418f55045234420bccba72a622632015c02b20ba0e3a04cc0270aba03947328ba72a163bbc7da8f6500b20262089cf311b9a1044089891a81f7173c11d9242812718b47b240238d463734013855d01d63ebc36486c11f6a008c20f84728047189c7d885c50b3637340138d631ace008c7d690631e6251f43d5950920ae523c401880b101a14cc2048f2d09ba0ef443e882d1102221434385f5222e1c5c3ab9603096e1fa407d809302f1008e31385c50b36008c20883c32e8e274441e884127b621f4454889f0d0e19542fb85f30e2e14d410f86e5288d025604a809112e23d92129c55d08f202da118c3e12fb50506207840d1f663c347d6409b8d8a3ec2047c2891f69009e7bd8027011e2b0c0618e2b0136050411891a50a32145c28a9355054a070c0e083692f2212043e1832084630edc351820b0c2e08cc1148fb11e623d540148f47113a201494c41418136009c0478ac3028211bc3608fb50902558c55f8685158d05060618e2b24fa3ebc97087a51f5a2bbc07383bf1cca3bbc7d890a1048233740458aab02ba5f7a05bc0eb1f5d026e6e6808f018638ac561802701d63ebc23786c11f6a12040bf80e51dde399402c8fab01360a1c7b2409ba7ce35946b480e51dde39942b590950ede14b2047c027011e2c0404d80b7028238aca1280331cca02fc06880a325da2c320a0c29f01c63ecc35d82611a16602a071c40f08223ebc1ef8fac816f009c0478b0101360a7c5588d651ad22bcc439890908b638ac7d786c90d8e3ec41c885f104ba2c8479884fb04225f6a04dc29f156237340378af3016e38ac075809b1f5e1b1c7d940b79b9a09a4798947d0432083c7cf822d1ea9026e6e682a1081e03947d78eef1cca1b0404d902d1f6a3d9404cc2871f55023e013829f0d4635946b4808f01320edc27891a508e2151405b86bb0d8a09b41358fc71f6a3ec41f68e2b1e62523c1088956816f009c04c84711f5e4d5404782a1053e3ecc2e5825f1c56103c56f80e71cca014402c91c71f5659d41a48b088133023c013829f121238ac05b83910d8e09ac04c40b7811e009c14f808b04ba0264237848112ba5b5a04cc9091c56022c27a979524fa3ebcbcf97cb0ade1e940ae95eb09021454555877b0875023e0138dcd011e46949aa84711f5e0264059c0eb1c5502666e6825f294e01640748e64811f3734013829f0132023c363826d24fa25d2047c027053e373404c8fb3011e38ac13480b328fa1b2484089a881670a7c6e680991552254c22d8e651f5e531c3648932811f373401382a1053e0e44075825d1f5e11bc36086c9090251f44888aa715722ab40728378804f009c58f8b01158611847d78479011e2ac407183e91f620504130826d04d63d947158f31016602dc1088f552a623ed431882530fae205a0a0cb1f156217b45908fb320ca1d62071cab116022c7c2308faf1b9a038c136826b1c563cc4089d47d01ca083c73290a11ea9038e6e68ab116023ecc3ac87650f1235acb54854901360c8c0718e2b04d23cc410c82bf1f3d038e7d980af0822346c13d409b84ba097ca3e8e2b07ba038a047c02716022c7c2308faf08f22b0c14e808f01020ffa047c02715860a7410584551aca35a46e6808f04c209b41358f651c563cc4072809b1dde39947d681cb205a035ca538112811f009c561829d16022c7c2308faf08aa3ecc3ac8789011e38ac12f82691199023e23c84111dde3eb40e581cf07b618f4099813d046205aa013c027061e1e02013c141004e098404787b511fa0506013826b011e20642fc8dcd139e05044c349cf9b9a3cc4a3e820f0b5a401c7aa498793fa01b4554481984d6098428b85190a8e529c19195bb21361f26156908d06d25f7c5a045f981160506bc182ac804f023c01381410bf21ed6a5382ad06d20d3c48184808bf323f40a045cb876e172ca128033202602fcbc896d70901172e7b28fb31c5609ec04a979b102e416c4aa8fad26e253bc93e4141804e023c1c88e2b04d224247988dcd01323ecc1568141294e42341b48f9f04322d021c8cf651f6602bc04a827b2f36418c40c8fad0f9210449a240279f66023c12e825f055a3cc47158027072237340758faf08d612048a785ca87230e447d683df0f0a3ebc7d8840f0d562c0a1c8c3b7005216949e68954804f097c715808f055a09747d980271b9a03ac7d7809908223eb40a085450ad64084a3e8b4082835e0c9ec81410ca22adc0378af881332aac0378aee804f009c045408f8416023c130826d04d63d947158f31012a026447e85170a32151c2a283232b760e442fc8cff0b6e000c6b68fb5050608247aa45f99f5a58b40f38f1b10063ed440a863104a50e461db820b01020904114807f1f8e35547d88f551f5a3a642cf85c903ce0e44245880d1f6e20b4acf872b0bf102667b2820b1aca35a43da80991b9a026c7d693c52c8a000c9ac80e50a8a3994089c05929ee0c843b295c2813700a404a81e71006202c40a87c904a6039405d86311cca10347da84311f5d02660148f65012a082c12082291f623d542cf94f310160a043e48e650176602c218927d0f4a3eba047c09b022607ac4d68dcd1eca3ecc1058f3104f6) (ReplayFast.packedGroup 6 0x18c402585f28c63008c008829f17b5030606089408c57133cb6e45f98b9e258a2face0301ca392a2e1c1cf027a01cc1eac3b708f1026e04d8f7a85ef014c82941f9a98e5df205bc73f0e8649240e840b380de31ba04dc0b701663d541ea80b703f21cac05980230022026c7158fb31e623ce45cc880910460ab45a0836f05ee3e7a0fcc0b3016e07e47aa83d5973209747b282ad0c562d020fccf550166026c7158fb31e622e6413d8f391006203c4058841016e07e46e687c91f560a347da828b1cca47bc7d7840f178e2f120fccb991e6216947aa804d0f923eac1468fb5136249c414585c31f62399430e89630b62272205bc09b1c5602cc011801117320a8405c8bb081673d541ea80b7016617d42fc8dcd03f209747b28eef055a18ae13f967681673d5405b85f91b9a02ccbef45f984263e7c2faceef0a670dbc15643d5816e3d542fa8dcd055a14cc1ea8fb1042a0ca21eac5b307aa17e2299c533055917d66b48d65041e085c1098f311f623e7c8ba85d30ba23bbc1b78161039d02de04d8e2b0bea3d5405b8dcd0c563ec410a80b31f3d18ae35f85b30bf35284c0540b7842e3ec436480b68beb3d5479897df041e3734059ceef06de02ca0fcc1f919ba16f43a54151826606ea04dc1510136097c15445f39922004458f409b82a23d547b282a904d21f2404d415182a2172e12f80c282a30544134803d2742038c7aa4151b0161afc3608fb31eaa3d947988fb11f5e08440a882811f5a531c7324533864a5f7a240c5b320dd11ce1df909e88ab17242cf85f5291a53ca211c63f26950c1e274896480170c1c236800b22b5103650a806d15f510260af814f09a10ffe0ec915b0af644b41f3c2bb0dc10f8e4388a8a87ab16cc83643bf8ab631021ded2b703750e76348800b0d1a1a248d38cef25dd0e462e785b30c410dfe325824e854b130c29187a284634dc41ee927c844b014c04141d1810e022c27d97e882f30edc23a4151877e10220a0c5a529f21eaa089c3b7073903ee14080bb1cc9038e3158e64818b1b048db89633032175c99540c1812a3d943ec80951eca02ee7778059013709fc7d540958c7e025204cc28f1cca542cc05402980525194a7940298052422204ac25f2811024ebc78031107e0e3a015c051010d009e1f480928047008c04c8f7b06f200ac0608faf004e117c55e402b81823ebc04d83b71e62008c04c8f7b012238ac0148095004e35946b4826101763d943e3889300563eb43c2803907c63ec42cf94f30416084410d8f551f3e54c47da82891cca22ac0a990ae805716ac206802a8137008c04c8f7b012238ac0138f0d02823eb45778463077e026c58140c181820264013855d1ef6008c363847907ae11dc2208647158a2af406286750d622e3445d40c58ce23ed4071843f2ef6145429380c50cdd038ea8582a51ec9030604c80270aba3dec01182611eca05e47da82a5106102ce0ae81ce8133373404c8faf01663dec0488022813337347bd802301220264715409184da030a047d51526e1008e0478fb31c56008c7d7840f1599008e7bd808f1c563ecc013855d004611547d880c11e6208cc01b94ef1f5a104455580e3076e0242071c08b010e01547aa821508450306013855d1ef6008c22a8fb1011e38ac7d980c1076e038c1ef80911f5903062ae84551f62110423c86a30d823ed4060820b0436108c04540c18b8a189c0e8859b00ca3ce4a4795092ef2200c40684dd1f5a1eec41694cb00724a8c44a85f5110a3edc42486e507920dfc43d4023811e38ac6e6802301ca3992011c0c11b9a03ec7d88023043e085c7cf82251ea9008e01180fb1ef6009c2ae8ba71f6a03047d88fb30b360edc1de889b102a3dec0898b9904463bbc7aa80591329044e7bd808f1c563ecc12e979d1ec9008e7bd808f1c563ecc013855d004611e207dc0c11b9a3dec0478e2b1f66009c6b28d69046a1b2485082531eaa0f741ea83e71f5a1044555806b04263bbc5038f9f02c205443a096ce8183023c7158dcd1ef63ecc01380c10046094a060cf7b011e38ac7d983b70722044c7d640938d7a03ea047cf7b1f66009c2ae80c304be09a47b28f310096509401989ad017e242405180931f5e03041188fb104221fbc04742319f5e009c3c283d91f5a10e4205816388a62bf2060c45f1555024e0b180c08097030c1348f3104be3d942ae8dcd012600947d783ff0f56202c3e282311cca012c14282891f6a1b0423c83b700e604f47779677039d08c606182691e621eac406882d0b4a097c7b294c7174e3eb47da8231050611e47aa83b721420ef47d8408f811e3992211c73d1f3d079e36193ec82c7082c0198d651ad211547d8821b04223e7c7aa8153280e01540b195f6818300cc81e8f650b4a11547d880c1076e0f7c7d6817903ce3ed4406882d07790306019903d1eca11e40609549010e399402a8422818300cc81e8f6504520a7c7aa80c10502264a22ac6c927d91026205891a87ff3cc46e68d651ad2082ca3e820f04321b247aa8f9f0e8e574a1dec6a519e908c635186c90d823ec47da83c319e9024e7988dcd1aca35a41de8fad0126082ca3e820f04624202049c03f0b4a37343d5880d0f76117c234903d012619621decf310b4a373401293cd122d02ee22f80ba87233dec7988dcd076e009c2ae83911f5e0f747d8947d01ca))) (q (ReplayFast.packedGroup 6 0x1934324802f076e17bc51381eb053a5652017c90105fe290c27b874f0dc61c2408896f5118600bc9ed48239a22080440cc13925992056371870912b60442407c3c70916431a213c685084d202e60c880580222b4a401caa300222dca3f7cc112de22e6a229c45318e51f66b908fee8faf004456d47c997363084b318c1c8f8f0c0c38393f28f8b1354a9c40fd83be077407e47c38a6a2dea1e6c07108c617bc1e647498e1213b43a447bb88a219fc4b647b588f614ec3dc47a595ca00b454d46d9820a047c36c90ff0221075627581d4827f119c036887f1092457409f88c88f435ebc0e2478181be22fc6f8477b899612f4b55475980de02a23a3c2a917b51d0e220927d02211d0637288788e7f444cb2286d48e7b11bc91e84f32826184c0ae91048e63373c9708fb88e5f08446da46e5827a01ac4c346e19d1e3fec78c40cf819e5c92360c06d2c511a1eae48b188cef2cac0088c968a0b2c4c0088c86889f2dc40088aa0866f0e94227854f09ce04a40679199111e2184397850486630cc419b466f8bc61b2a19bd68f066e0aa2194c01115ad021695a8c1c80af14ec1944053810a014c02b90408cbb0044560465980222b6226dc4db0216051232ac9b9002224c2325cb6d00222a62318cb6700222a4a316c4e3239d18a609e888b183917e627a936a86870d0cb6c45f59b2e3b3410e8ea28be7004456545c980d637722e1c8532202598229ec8b50d690f2e17885eb00da119c1e544919efa386c0758dba878b004450043298a7e30c2155c4d90dd614ec24842a980222aea142c01113fd0a060758de884db222c8d741fd9b3241c476d4193ab92146a060c53b2c110266636845b18f100ce035806f14d1008e7bd802301320ab2011cf7b013237340118011018239940c980331f5e31a407583f1298e38aa019cf7b006637340608e652a163d9477780591f5651dc1438fb4832737347bd80c11cca02640118011006608fc0c98faf18d203ac7778e2b039e072c0d4826d013a4c5481841939b9a030473290a11eaa00cca858f6505063ed421882848183030401940999ef6026401982812a163d940c98fb503fa3bba140cf7b1b9a00cc73280c181ca024471540bb82521384963409980663d5405d8f7b0d76026205dcf55018202ec7bd409981323ed205dc0330502542c05d8f64850300cc73282811eca0984154428984d60aa2142c5cf1e3503061428f7b0066542c0608f64850b39947aa89411eaa3dec14e828500660a7484585b905f6092a142ce65006625042d6908a84a712ec2658f2e8283050449d422d992a0044593422381163f9c27b803907d907e602b83ec828300444e14137826e5e1207dc42b0c85038e30a8613010d025621b87a1075e4fa2025c66b128500ce019804b012a41847bd409b80222f6a04acf7b1e62026c02580e3012a38ac019822905123732071c03304563ec47d98fb50c4e1a940a0803304563ec47d98fb50d4a08a46e6820b0096008c00886311922172c715948f076e094a04dc0330a3a012c7988fb300463ed4313809b01f607e47d886a50b96038a0fccd450065026e7da803300963cc47d9809b03f23ecc7da8627004600445ed825f01c738ac05c9508813700cc79880e31f3e08b4685947c80973dec04d804b0d463d947d9803304460aac7da95312a3237346a28e651f620f141948b9916820a14b3b4329843e0ca21e2c22305590aae11181f98d4a35147d8409b9ef6012c7d98033013608ac1148fb11b9a1a947da81f9053a030c715828981ca0aaa0fccf310066026c1148dcd1f6608ac7d8897b10161f1402586a51f6a1aac7d7802504161a8c011801117b609ec33b8e650196170c77740fb9e6203ec019404b80660a240fc828900963ecc7b2862d00663cc40a08f7a8557064c73241418416008c114829d1b9a44d40a042899ef600cc28e80331eca012c7da8289064a3e7c6a28fb1043e342c6e6428997322d040fec2872ced03ee19480e38432086c071404b806603ec02581f984463dea025c0fb1f66008c008803317b609ec13a8229053e012c64840fb81363dea071cfb11a2e373204dc0330a3a3d947da8eef050e0a244258faa809f17d46cd40339ef600cc7aa8fb30136013c7d880c11eca038c35286ab1f6a3ebc0628e65051614f2071c2a3000103067aa80bb84fe14f2027c03301360a747aa8fb3041608d41208f311b9a169407d8f65018638ac0728e65204e37bc7da40339ef63ecc05d8fb11eaa172401180110136082c0198e2b018208cc11e8f311f3e3ce45ed8803053e09ec40780e30d4a1aac7da8faf23de399402781fc81c73ce440687bb0b3611542f987310172542432e862921b503067aa8dcd0182008c00880e31eca09745ed40e38502399413f864a818300cc71580bb1f62008c0088f551f66026c1058f311e722f6c406827b0f7620b407283c51cca3ebc0628fb501722682019c0bb004600447d9809b018200cc81e89ad17b503067aa80e304d200f49d080c081c73ec47aa824b03f21a943558fb51f5e02545d380e283f317e41558281119607e473245f9853e030a05dcf7b1eaa008c008809b046a09046e680bb1c562f6c14f827b01ca39940758faf0bf23ed4146864b9f5640b477740bb8c961a8c05d82ab9eca097c15540bb9eaa02ec060c0c11cc9192e04d82411f66) (q (ReplayFast.packedGroup 6 0xbc198828d0cd235441a794f1057e5efa146c28d14a22eac0358940812f24dc146833100222fac0bf834f0eca545418f8321012e0afca43836b06ed250644d8c38926f0a340088beb2a2a025c92d48fdafae3e7a1b9c35306e5226e7f494eb03e50a36198834f005e53b4017833112860a84ab18bed11fa00bc4a18941069e208c19882a1221e220488b930125d20044148828d11360bcc3248936928300bc4a182a112ae00bc4a182a10022226c017834f12860a844aa8be911fa0cc4017894305420d3ca5882ff102a1d2c85986070d921afc1c1882512822f824aacbe90662004417f809706e9250e47e802f0aba250cb388883111a40ac3ea91bd022225544ab839d12ba2eb21cec331069e52c43b58d3b1bb256148719005057e0af425e839d093e199c0ea8f4c92bb01ac0f98c3a92af0cc4ab18bec92ab250c4a9c34f104659c444091170e2e56924a1c8fd09c2599444687d5069e35745d4806b03e630da4a0c68524a924de1928f4e91fb00bc47e82a1146923f6198834f296200bc47e876b1a763764ac282e5200a0aec15f976f0d220e748e38667231a09f2499c1eb122f450441e48fd94a623f426f94450eae59c48c48881222e1e541488c4b148923f61a78d5d149d07c60f882e8906359c4442887f1106440426f85370a9a1bac42d87790e66061420389a08cf3205499c4649911a1f54442915d00d608868e4942c83e7117ca73412b910a4574441902b0fda042ca3f8919028a062c0ba812b0cf100be000802f06a607cc1988469122e23f4418893304420a740f5942f111a221c3ea88b70c9108862348537044124ce234853705f60886528926f110a45741104931a5f629e2418c91708d200bc198973d111a221c3ea88b710620a7417d81eb0c9120c6498883108d25cf444687d5110a457448b802f06a60cc4499893706de2d0249bc331005e0d4c234973d110a457444687d5106224c44998d3b057a221c45b83251282031c9c081891d2d24ce035893306490486388812105d124c641884692e7a221c45b888d0faa22148ae88fd122e00bc1a98331126e208c498825d12860b9480280c70cea031407986b10d663cec5d48f5b0c9a17944d8494380d624ccbef4931926211a4b9e8537110a4574aec8887116e25040638c4b173d250613b8675127734bc5cf4931866211a4b9e888d0faa22148ae8931126601ac5d4493389c211a407a93b303122d3a498c8231ee63da47a18ba905162f0a418c917005e24c40f582fb053a11a4b9e8887116e22343ea83310c9319244188b76864b0c947bd49319262289c234973d110e22dc2f686b50ca22912498c8fd149d245e01783312ac523f647e802e92031b8c08282e891fb0d4c295402f8aba00ba1a1c6a306851156108845491f70cc47d848cdab9e407a3b7c30b26b918a61768628860f151418342318462418a0e6c76f03991c76198871c91970cc4b2545f9837e17e2325c1110c95232619891cc8ccb0cc433248ab86625e32454c33113090b9e19882e685c70cc417142e986620ba2170c33105c10b7e19882de913f0cc4baa489d866255d244dcb9905462f6a44ac63f19dd03fe19880fe911f0cc4b03465f8662197a445c72323f121f6198960a90e30cc4822483d866248da409c3311f551d76068953e867f0cfc71f4561841e37ba244c3311ef50a9e00892be84433184aec8baa805f00040178489044215843ae9515054d1d761108bed0ac3443c440911706621c5c33e92890f2a1d741a2850d0eaa502c41e4221a21e221c45b88851026158443e8871044220fc5ec487d981e21c68878861910e22dc8a995231097178c323936c8ac3443c44388b710e219f48a995230bc6191c23486ac89131224529872b0e2e212c51a940b068a45aa244c02f09122a1c8a9952308d250bc2f186472759122629b8a4f0cfa1c0c8a995230bc642743238fdf11f63f44356847907ba22ec9dd8fc9228604442448560854f04444ad88610dc60bec15395db006a206241ed10f11061fb42ad817f06424f9c8b08111243a019a3aed10f1102445c33e92ff0eb61d743aa850d0a6e1c5cb708887116e220c81587ed066225a44b3883c90e711a4324483d88d245a491694b90bca179c323887b239a20f4088891912aa019a438d10f110e22dc44687d5110640ac198867d08d245a41a787650d62178c32391cd022224641c38c370172312c36094e7018e30a4032948490c3042ca688bac909719f4234942f110e293c5e88a26805f00bc000483f869e502a076c67901d900be0178beb14a220fc17d884b18c920fe41f8baa909711a48878887116e22343ea83310cfa20fc5d58841853a07ac324483fa21e11a444687d500d6539c61c402f805e443c4408887222e22dc41f884110960d3ca058bec9097443c44388b7110a204c5d6822188d201ac63193b32d4e0a3c11048418cfa4c040d78c36907f443c44388b7111a1f5419882ff102a1d2c86685e3069e4b34063907b08d203cc35986b500ca008c41f8777051a3f02017c02f14a619f4a6b931f11ea450ca17402f805e294a41fc74b1ec2178cbf64819869e07ac14e8a792be62062418c0c7219657ca324c6b30d62178c323824f2df209f2017ca350cfa1d5c17f833108d250bc4408883110e445c81588b70f2a45a469786b10e2a1c6438d85e30c8e) (ReplayFast.packedGroup 6 0x14dc2b188830fda256c3b986ef066244042ae81c71d12062c3bf94fb015e191ca1c82011d72074c597888522ba212426a806b079a04aa23ec01b1685114e7f78881222e580c96a8a5087fb0f1c088801b059e1bac4ad8a1a878f006c5b0438b81fe238219fc33120ed0c9e01b803505d10b3e00d8b6280e30d140384145a236184c9b0407189aa14dc2b18881194e445c03881732452294c6af8a5080e3006c5b2801b16c6135429b8563110a457417f801b143646240858679102a1c5425a8145165e49940388b548527077c0ec865e83e3355417441d78e2e440488b84d508f614dc2a686eb10b64c049648757217a1ccc08485c50b3a1fa4418862f1146207c43d81d708f9061e0e3833e82eb3ab4438409b8fb20442042c4ef0ace4494a6f406981fa0e2a00dc01b0022032c2ae8e0f018e114a011c11b03e1006e06580690f26006c09980cb0ab614dc008817f013613e404280230d5a1d942a4916107f2061cba8845f0172220444182cf0fda214c38086f9082a0e1c24d8105203a4294193850d02ea5664a6c8d2882eb445c32187492f820c82011c0850036026c27c817f0196156c00880230eca45841fc8c130a9214dcba8845f0172220c429841508320e1c323849b0f1a0414193901c8047021404d8793003604cc06580110046272c4e3942f0d022204acc91170e2a4f4a042c1750036026c04283c7030e117c1fe858b1fde22343ea876509f205fc3c981330ab60cc467b95f506620fac22f94e70526019437d87cc8b1711b427c8613280250c40ae8f0a87fb3fbc44187ed010a061c06583fd30c6041422f8887116e006c04d83b702660044000867d183a5a9c3f743fd830e117c7f78887116e22343ea8881222e0f1c04287650036026c27c817f01960044198870319ee000418281330cfa45a434185e3259a1d3c1a287150f3502163c980cb0022008c4df8fef1102220c88b902b09aa1e4c065801b0a6e004401189cb03be0764198865f29620c14042409b8136179c356409b819600443e286ad0ee2026c351858b030e305c29b85631106214c1fe41878196061a2c5c011019630421fec0b9002227cc1c48fed136e27941fe865686770c2c869409b8d5a032c008855d18d211e4608809b0676305caef8fc50712304a1c1c58b0b221a641c146ad819600443c9897f00451a0629b879301960044011819b1379179e4bc801a859f152400882cf17b50a4e23683a91896031c3c58438831b19f4a2b402381960044610802301960632011c0230526032c2ae92e9068a24bc063801108a7312c60943c78196004429b819b18290a4e0658011183905d60658292810b0d1404240238bce008c06580688047006c182833109f6032c099855b0a6e0044011847f023e2244384982b25a217940ba917b03aa5bc438a871f05d20e0482c85150a2e1464ac683df22b6209419c8257068a191433a879b11ea450cba884530ac9008e0658011183e032c0088c170a6e066c3ab86a30e56032c00d81330ab6157400884d51fde2204442888d12fa260460a911710921f54341892f068a4acc3cc871509621c6438d868100463044609846513e60e243e086ef25ca0f1a341c983030204cc06380d701aa007c08d917b00ca01f46508c10833703440cd46278ca24c822f3c01b060a032c008801b0002307c610942f08d219f44408887222e22dc83f931e8bcb047c18287093056418c174458381a203ca2afc1df03b20b82251ccc704f9063e29b818f21fe128a231c55f08c617bcb5643c19dc23afc69082151e1e188c2c194d911b10dae3528f8882ef5a4474741758e46497a065d3430035032601e80be815701ac9d94097a2d219f42f385e52e664bfa011c3a925da13dc7ba401b805e0cc42ae817f00461d9467b801b06aa2df4000818708ba073c70784a528ee3c2a00dc0970046006c01780ab2f7a5454ae4818712b6443c441902b1232169c1be810b0ee2214c44091170a6e00444be8c1d18421c5c37380c90172117c80e850b0a1a0cb420c87951052189c34187b28157008c3b8801b221e220c8158097005e0cc42ae8011039e02aca8a836b1dde572410581eb1d660cb448c8031100e078a055c7710156443c441902b0fda00444be8981182e304c0858919203a4294625838d065a05dc0ba80cb2665008e011802f0aba5b42011c02f003600440118c21221e220488b8011183a307c60992e926020a446254023805e004461080230aba00bc0e7801b012e05fc0088c1f0782305c38484ed18261fd45cd806b11350f06887888522ba220488b84e10022256c08586e3078206d41a292b30e2a12d4a13917705d6499460843c1824a562c0a2806b1735008e00d802f00221ab4017801b221e221c45b8881222e0cc400883c100451d26642962f18f11ab6610910f1102445c0088c1d183e579400043c1983e30840008c130eae19f493d87950bc61c543a440238aba443c44388b7110a4574441902b1102445c2708011183e30840008c170eae19f44ad810b12321e543718715096a509c0a282eb00ca1d343a5802309ee178c3bb8c1107821ab2064d10f11061fb408590a5030d01ce62581f30196032487980728727418c1c9475f86060ba21b5c53700221f24000401b805e006a146c75f2a21025e0088bdb005f0cc4017809705460beca154097812e)))) (q (q (ReplayFast.packedGroup 6 0xb3e17a82130432087c75082cf1d790bd66ca8215041a367c6c982cf83ee3d62162c55d0036071c198817306ea0d148b3429382ee3bba147cd9b1b4a1ddc6d04289a9624f3a12cc4eb05fe0bec1988f590afa44640ea82bd238107567ac90a703a9079e51a985317c1075e19f83312962007c83e831f06420adc12c93e2833709cc13e82570cd9063e1629063093d04366898bec821305cc8b380db9a26294a04dc2c51c6d01ce05c845f10a614dc084910110a64e648428072812f1b7c171407390a6041424f83872d8e170a033c11109aa14dc2b18881194e01cc0388097013605cc03397d314a60bf406d93af2f7d036e04b80712fa62fb204dc09700e2006cbe98b64812f044426a85370ac62204653951d00e201cc29b801b012e044426a8563110a21fc2ae809b05d60bf49f281c70dc63544ac0409b80e201cc29b80970e2e044426a8563110a21fc44091170136354433497bf05421b8c1a287331a4e1e6a04dc53703360cc403880730222006c68e80c3013638f45ab919f020a036c2368b5881b7030c5ab81112bbe3a741c48b548137117c5ab409780e2036cbe98c630222135429b85631102329ca8e80db078d01ce000807300e25f4c234811109aa14dc2b1888d0faa026c7038c3a80e70004088853709aa158c441902b00e6123c1be801b01b601c4be98771012e2d82084c53727a9025e00d8949012e2d92039c001003601c4be9811109aa14dc2b18881222e036c0858109021a221c45b888d0faa1dc45b0801b129a006c4a4807316c9061e9a08cc8812f11a429b8563110e22dc4409117012e19f4b11942880e711a404b91690bda17ac03940db80e2006c2ae80db0896061a0a5c00f217104ae75598370f11036e095807102220cd4082919f01b6063c395877109aa14dc2ae80110ac6230c5e786d9110602d4815832d091e20a42d3889320b623140f4838f0de20edc23286d708f23e741628f3a8257036c038855d0295036e038818f066a04440eb919f0aba006c0e38071066a5f4c088870322a6548c17f8e1101b61e2c17c8899213a0dd46a1834528da54940958d5514de559cabd41d780e2157400d81c7020a036a0c7c01b00e2075c19a81110aba063c0a5c30909f65f4c8c7870322a6548c0a5855f05d24334288816b19ba079c1c182f483af01c419a8111003615740e380db031f04148cf8b56825705cc26a8129246204ac59840db8e06454ca9182ff05d2384411a828881835ab42b1407180e20cc417e80c103ae036cac282a117d5036e088828f02e6135429b856311061fb406d888d0faa2214424807103ae439406082fd002226ac00089a721e23184a3580cd27e22b540588065024a12cc25a812f025a1eb4413832d0db2063c8188c2b0bd6203a147c0c1059d075e08884d50182074e00d8537035f2d8c0c5c563110203b6ab88c64818301c417e8331031603041a89585200a0a8433a869101da3cdc5f040ed854211f2060c5370222062c060817309aa158c0d7888d0faa221443f888100e20bf40c282a1019a55c496389af18c612d4097812d10b61bac9648733266a04140768933175906be26a85631102329c0c293af30b10616ab88bec8183062c0388111035e135429b8563110a21fc44191011102006c4a6894916ca2d843ab81d710b6061406041af8a6e044426a82fd0ac6220c8158293111a1f54440911709f60bf49cf801b0a6e253c5b2875703362d645a19859054221641a281d3165e080c3cc8b5500de3d2c232828f01e5062e0008111035e05cc23493f7111a1f541fe80710316439417e84d5077613e461b885b020a03349f8981d258d0eee088846927ee221c45b888d0faa43943b583510776126c42d810507161bac23493f7111a1f54442887f09aa03349638453096a4c745ce95890e65126e2348c29019a51ac9f893fd015e01945d49439109635021ddc46927ee43941a88bdd08a62fa20d7c0010222062c872807106a20bf426a85370ac6221c45b888d0faa220c429801b16c2216c9648105070e0eec5ac845316aa0ea40d78b5688a7221c45b888510fe4ec4b41922c877711a43de85830f762d5403285e32e0d062e1dd818b08a50ff623484d50a6e158c4418853017219449cc83fc88a7033444b418b8776062c08843fd89aa14dc2b18883220202e432889b725ea50a21ddc3bb00e10f365b2867d26022d821ddc5370036044426a85631106221c45b885300020eec5aa83cd07fa0ea40d78b7e87fb037c4908b848777006c08884d50a6e158c000846905fa221c45b888d0faa0eea0d7c4690a6e02e432881af1896106433a957c879b13542b18887116e19f46978b5687770cc45b2800122d219f45a185ef10822cba0e9c46d028903b62f485f1043e03b20c5c4d50a6e5cdc2b1412b82161fe43fd87ed22ba0eea038c07102223fbc26a806714a2044426a8fef110a21fc44080670256062c17581d306a21dac52796e32669074e52794452669062e08884d50aba006c0e38fef1102019c0958331149e114cac38a5282574394ab88a5280cf22148ae88830fda22046538173021604a496997fb00cd01c61fe81110aba006c0e3833121ca0bfc095807106e904ae872801b08fa2d8c00081110036135450d85370ac6256c44388b702561ddc234801b0d6219f45b2412b8222006c26a8a1b0216) (q (ReplayFast.packedGroup 6 0x21ac59e43c7945e28cc5af8a30870b09640f381c305f60a8c088836f06660e741c28d0b040234448c69648873b0b441699371121d0e167a58f2b2efe08446e28f932f2251cc85442a386de0d9c0f38555066613a42a2890b072e0a8c2bc818310d903e60f3825903860bec199836729620dbc175876b264e1e9cb028015067e1c9c392839d01f20e1497786892b1a07dc13e8579015e5864a398111078e289c89f8b2e878f1ce4b7e929b078e042c0358d8e878f294452786eb1f3503e61ce825906ce4c9c3938715097a0ccc3b580150f4e079c0e182fb06de0bac22983c7144e0f8c0888545058a03e418343e387c62cf48eb8b3e87c704a40b987e11792475c5e543c7a64e12f43b587a70e4e114c39284cb099e0cfc00a960529620f1c8db846b0116188c031873905a20aec0fa88ad017e384c05c8e95177627a21cec25906ce4c9c3928727099612f40f381c305f61dac19980152c0a1e9ca58836f05d60ff41c2967525de1a24ac681f70af209f4251811128e600fc1ce83e308e20fba1cec7392dfa1af41ce806b1bba59f456643fd85f62a94199825906ce0dbc0f381c305f61dac3d393270e4e114cb028a010e4a132c25e801515ae01ac1e3856b2c7a0ff2229d0390d360c6c319920887fb022c3118da91b7d0f1ea58856f1312145428c91c1294e0ce415d9039087257ac792873884b30bfc12c439d93f6281c5028a09019a1d6212cc25906ca3b4a1c1c0d91fc21e7a1c0c0df297d0cae4278ab884b3079c17d833305fa0e045a0838306560af412c91c128665f621c1c2bb04ba0c6a195c1e726b2044417d832b0402000c9ac820322e215f41d086e086570cac1c096b316810cae0f3935902220ccc9ad943309e247042bb82bf203e1b82192d1a7264d09661018201040e1774a7d805f208108865848b290ca22cb20a9c3830e720cac0a990530105079e17f839d18ae09641ce81e70eae0ff411082a106de45bc5a0812518aa000433e92ff25f2487a110c2fb03ce0e7412c83fd069e208c1e3833318aa1c5c5d2834f00d60c94ad28f4b1efe23c4479828b22ba1f4411043fda686292a12cc39d04b231621e3cad3073b0bfc0f3801b15b2079c00d834f26860e74150836f1682521c0638a01015600021cec1e700362b5c1ce82fb12a6079a1cec1e70036096456d437d8e2e1d5c1be438f97f622821bec6eb11be4cd20f3c25905fa079c1be82ff078d0df656981e785fe0bf417d81e7071e0bf412c839d18ca2d8c96a837c873b0e3c17e82590666026c5b28a1b073a2d821c7c2ff04b20bf41dd838e878f2d7462c837d0252315c0b9875718aa510c91c41e783ce2cba1ddca8f15b65f1456b438f96562cb41c78aa0873b1c5c4508881222e4c7c97482910739062e29b81fd03150e763248324871f21dc50943839a16336217ad67115b1096617d833306a21dac87282f5002a0e3c0bf8d3b078e0e0c6d882bf057a0aec1fe839d04b20eea1cbc2d105a60aec8e09148871f0d44199838f05420ddc17e81c6871f0bec17a82fd038e0e5c1a8833306ee43941fe838f0ed6581456b8f0f1d7e084475982d104d20a4a1fec2f521ca00621c1cbd300362ad200cc38318a9005600c800d000a00541444397a1ca2ea21c7d0e50c4613ac1c7438380ce2b5a17ac3510ed615641c182f502fe1e9c99382e509864ab217ac383022243943b5835105f60bf419f82f5038e58141fe80010bda0e5c9288f590b6616c4b598f050dc1112e2f6800087fb2e940338aa487070ccc1a883831a760afc15e82bb078e4c9c25e849f073a376412a82a2878f0dbc47f43bb86661ce49ad84eb0546127a1c1c2fd07050e5e787836f1f250e3e872835103aa3d6415e91c122310e0e17a81c705f609641c180012bce2cba1c1c1c705f60004af381e7974a2a940f38baa84b343941a882590c450e06199837686fb292c50081e714a10cd6199948286130d3c5ae42c5acf25372151c2a3072e00fc0cd42a3817e128c2db819a8027004c4ef421fafee21b20c2c25d2a09026e033833103ce0bf416281fd0612026c1519585049a59c40c28880813707f416281e705fa019c08f889d09de006c04d8711043e0d441c292ee843f019c0f382fd03fa0c2408f84ef01361b8c5f48bed2ce222343ea888510fe137c38b93e50e662e6410f81f317bd07f603381e705fa0b141508317066256140b98335068a07f219ac1e705fa0cf4162424d9a26318a0c7c181023e13bc19891dd2ed20ba41718517070207d40c793410511075e3b5811f2ed20ba4011838120c64d0404094bb03ae0932184c11f09de1c242f2809b2de2133c893409b85d2026c17142c583ce019c08f82f92ce222343ea82fd09de0b120eac6231eb215f40ea42f980ce0c5c066912e858b000423480cd27e26074bba41fd8a6e54cc63196711102329c066819c83cf07f416282f905fe0c2406d95970d22293cb388881194e079a184c2c503fa006c2ae80db05eb0a84198835105e90be616283310036157406d81c72b0d0bd60e38376859f084c7a441fd83fa0bac17d82ff058a14dc0008a27149e536c23480cd26fd07f60fe8a35058b033405d41fd8aba006c0e383310a6e0b1406d83510ed60dc414e960503fa0194a6a8565111a1f549f841fd86620d441b8829d16820b3c6cc8eb703fa083c7ac81f71d49) (ReplayFast.packedGroup 6 0x1d421e3c55509f6222c89643c18e9a1d2c26587230c3e10bc21f41d183a205921afc01906620dec81f85190a2e144c2aa84fb2ba64a74c1c835f04ba147a0e8c4fb271e60e40e8890911d21c740fa83112b7609ea1c9d80519ee13ec0b2936f02da046c7558135003e0b24b45438586660e4c1c2820118ae0064adc80cb21ca2d8c63290f1019a0e761a684fe87270ccc1c98201070a439400c95b926860e5e0008c5918be2d721c9c201070a239c0334385870a2b621c7c01906f50e161008019066656e4872934315b62a3c1c1c34d0002033489988f522864344569846926d100ae06f846b0055080600c964f04010d969748b6485eb137c0c5429395a60bd4440911715b2580c56d4201a6860a4c5b0934306de0a4c100935906c90e0633e96ea86cb2a3c0008b6316ba2d9433e838e85270064199829305fb2d041bd429384020064199837b05fa0a4c56b42fd80320ccc100837b06ca0a4e277847f1a46574c17e8269023e0a4a1b2c01904020dbc277847f26b22b4c69182f52ba622041e08ca715b604949fc4185830a063a100d34304022d84100934300320b341508b410f6e0d945b2420180320e0410087b715ae318c1b18cd52e1232e2100c3810402044400c833306f62d041b78385168200641c9834d07061cb21c9cc650dd605cc26c8c3b0002194405c90231c120414135887c870b2b6c1a68ad90707136422582c487030064b274377ad96315a1b7c0190f6d0d9638b800116c62d5c2f6867d08c2189a100c01904020b321afc01905f90cd609292fc84034634100826905fa2d02195ce631cae083472a42fd9d7e3acc1068ee085f70ccc1a8876b00290b568589472859b00646bc42c58e2e1bac9bc92b48547571c170426f8cc63fd48ad973884cf3fac1338885096a5672133c4df0bda3024b7d4259818e02aa0f4c1f5000a0cc42748545058903e607c800083cf005c00480bf2b9903e638b84c6811b457caec402f88d2030200cc0f9066600641b282a104be0afc386831b1a8653c200cc2ff05fa09bc07c876505f60bac00c854722aa544437d82d5057e0b4c04697a713de5f4c009854722aa1b8cb54876506665c3418d831f080a099c0b88525005e55141b78fab1d360624718402f86ee191c088802f0a3a344410395d3087e13c42b68c9d1f1500be2a396e5070a13c4b1e83ab26361a7422095dd0bc21c5401781e706be50fc8e541e789b21cdc46988b72b8a0002017cad71402136439b94692156487a00cc2fd01f21d94be982fb06660bac00c802f0e1e0afca44832b154900be00c82fd01f21d94be982fb05d600bc1a782a32a220caa017c0f90eca0ccc00c82fd2fa60bec0f3817f06420ccc3c48267154a00bc90d8bc483cf0bf43b882eb06b2071caa282a31df23b8c195832d0a9220a444985a91d52048e16896c48033023400c82bf01f20bf43b28333063e52a41bb4019803202361b38ed2803303e43b2919701f21d94199801902fe0c7c15d82bd05f6208c08883350f11006619980f90eca0054a5882ff05fa09bcbe982fb038e58cc00c88c90026048cb86831b04ca099c17391d1073a11fcb7284eb075a59bc0f395eb04b202320f3d6e5038e0e043cf83df0871048e2a482bd057641cc2508a652dca1fcc1c9401982220ccc17e81c701f20bfc3b8835902461e1c8e082bd057609f4251803f004225647418019065a20a444981e90dda16ac780412381f20bf40e396332fa60ccc3b2801505f6048c18d8321059a0aec2948397231a080406c81e72af60e02091c0f905fa071c3b2833f066600541338397024653ec01a8382873b342c6a285f4872f04440e382eb1d8e280456994690fcd0dbe5458ab513fa2ae49458ab286bf29d453d890d14410cd61c28fc7121d0cae0888067167228b45ea913c85472a2c5558ab907722ac212fc33322aa247c3c4425986be1ce20f3c27304ea463484e92530e7104e626c84fc81f303e40f381c106660d3c09c817796820dda09cc0f903ce07048b78139024a12fc982834f05f6208c8a7934306660bac15182a126b215cc2bb81112382529cc0c82bf04be098412e91c708d6022c17f8623057a0cac12c947d02ee2b6212cc259006700cc6d34259822209643758fdd23962ca2195c623149e51f4195817714250cae39586eb0c460532151c0f903ce070419a425989ce044437580010cfa52920d0c4f12a99054e273900081f30bfc12c836f06ce0bec07c81532a8a3dfa0a9c2a303ce09640e182fb06de0d9c2aa833302a6044423f84e90a8a49f41cb95d3234a15e404586c30e71054e15181e704b2070c17d83670666121c195815305a20b4c15d937123824694045806b1bca375c2458d9082a70cac0f3825906de03e4151848703860bec0d0806b070a080c28e8d45040217743698cdf000615b40a9432b84b20dbc1ce81e704b2070c07c8a1b090e033415182fb06de06841958d451a2239746c4821d1ca50e76243839c83430dbc0e1836705f60ccc9ad97912bd651cc23884f10342404c139827d0da6095c7e394ae8657079c12c836f05460cac1c2cdc52efe3caa0d0c333296246940d085fd0c1214648e082b706710cae24381c306de0d9c17d833326b65e44a3991a504fa47047e382bd057e243a151c0f903ce09640e182fb05d60a8c08883852a8a0cac1e3810b227a))) (q (q (ReplayFast.packedGroup 6 0x22cbc895eb20261a72090c129019a4b4c3fd87fd22ba1f4426d874327e103e627985551ee23564ae9818528e2496410a8dc51f26022cbc895eb006e0fa473080bf1f16039c71040e3805600bc0e081c30156006407182a1031e036c035800102a603e43ab812105e617b4ae88dcb1f4a0444aee927c831f00ac00c80ab005e038c1b482a10382070c17d95970cea06bc000818f18c22d8406692d306be1ff20c7c00125720bcc7d08f530bda0a2c0c741afa572438c39395971436293c00080cd0bda063c0d781d5042608647ae91751e4107566da8ddf041a45d46d641af811657ac80989511cf1063eacb90e31cc63e94af591b70c461dec7ac40e38382070cac280e300d607040e18f711b8a0bccbc895eb27522d8207ccc6101f22d8a090d43f300e2d82071ca511436293cb658a5281b7294450d836314a500be00c802b01b606f405580cb005e43941a7958f18b252a45258997000201ac33e812101c6063c0458c251bc617bc2e78dde831f1c8c27b9718824310bc6f1870712724b341938fe681c70d3ca58903506720adca4440db81b600bc01581c709f602ac87280e318ae0a84872839681c7315c00c8397273e080c0718b5c81b700ac055802f038e0c5c033402f815600bc06d80cb18a9036e055802f0196315c06d802f0156032c01581bd14960bcc15080cb037a00640358dcb2f2230cca398e1881b70484055802f019600ac0de944318b2292c17984e701b60002090c02f0156032c62b802f0156032c015818f132e0a4c1a981bd0ab60064a548dd90ed6438ca58833f12220b9412b897304ba130c8d394c902424ab20c7c0ab005e032c1498353005606f42ad80192952376469d82fb0ed652c419f8db104ae0adc4cb818f08fe06bc7ac8339234e1a7c483914b011607d42ec84eb08e60ef20d7c1f70242241c2d684a2831f006408886eb031e3d643898f6f2cfe3e420c7c1f7120e21c42d6961904f905d60668469073900be01780ab031605d4150802f0156051445084df1102445c00081d305ea0f320bac02f015605d40c5c1af18a905d6055802f02ea05120c2cd5b0c8105d601581c7114222343ea84df00ce13bc23f80191ab63dc4ae9925903e6062c5ab414596c20934630402f8056071c055802f18aa0be45b0402f80560514acb867504ce071c05580010bda00bc4cb8c5702ea03345ae41758156150c87187250e4e1c5426784bd2b2e0d443b596052962099c17d801902ea06140c78711143a0caa0bac1110dd62734082817502d657ac73c402f8a6e137c017414586a21dacb02802b038e02ac0a2811100e2315400c826706a21dacb028997030207540008c570bda1bac10081f703ea3d64144869f00a22d740668e5c8403241c438925102aa0b3c6e141d58032099c1a8876b2c0a265c0c08f41000217b47b68f590c4607dc3f88f23041e372a0a2c4ef08fe0d44a5882670ed6156400c818f023e1c440ea869f120e07d4a8282c704ae470418f8d7320fa469cbf440b78cfa551c23488b12d4d02ae05b8201005607040e1801915b624944948ad9151e28043ab812904b602ac03595d7159e0a8499d846f1b8a2b5c0a2808a840300ac05b820115a608940e38019069e563a112cad915b60004500867d1fd6221c45b8d2f1599080601581bd016e006410084fb044a0a849cf8203151e038e0668f711e96398492c82152ace37147c9805101c5089656d8a8f07062b62100c20115ad062679e8fa50432377a05bc02b0032062413381c3229e156416484f30e4222243a892bb0a560da47b88d59045e49646e28037044a02da164d0e30e2a2a3c56b8001098e2802149c01905420dca0c4c26703122b62133c0192dd106268728ad715a60004b3884690bda221c45b86b50ca22b32076c67d22d2483c98f40db8bda19f406d402b80320cc401582fc811b0d8c5d6402b81da0dbc00c808d2c9e00ac0008267066201ac1648293260a45bc25f8125059606241798c610cfa0d9426d81110ce61514c0c8da320be3f9a1b2c7e306bf22dc6978c3683133b5c6cc8fe7129600d470081891d0d0b2e035800118ca318c17985ed2342366476d81112bba19ca164c555253a13cc7708d211b4e574c0458ebf07d20854787429382a63b841798c6118be2d820a9c06b16ca318c0b980cd05e6054a133c33114a600045288c5f2792286a076c36f0032593c198802b14022b649e480aa81b7516c98040ab95b600043ab9469151e31749fc408d811a2d04166408d8032593c015808d01562b4c62b83310002316400c8c5f27922d72055c0ab01b601ac44d801b221e22045ab809b01d9036e00d8a1b01b62942055c0192c9e280456c8adb09c2599444091170eae000405580c70cfa460c3cc87df151d0236872808c82130bcc133408d80320ccc9e4836f05260064199802b011a0a841b8834502120b245274109821206be62c837716b9042629b84df035e04241b2408d80320dd477083450002023417982c985963152046ca511496150c04d942f16c2023450d429380320cccac38ad706ea0d3c100c293151d00ae199802b03a32d041c7402b84020e14872903f0a26006419883750a32145c28a929d2c9e4d0c009802b06be0cc42aa847505920742015c3312ace00ac1c942c9866233dc27d83c105920c8c12b83c7099a133c49c843f20de) (ReplayFast.packedGroup 6 0xd04019405380a6002c1a0801902ea03e40058341005e04840a2817503a21c5c2f68a4b09ce0bcc39d88d50fca45bc092921e82eb0514005834102425e240178019145631642a3943303a257a404586230bda377c0358a52828b4d0c09040338a8e50cc0e895e9011600ca090c121011a00640058a2b06821d940a2854728661e341bd81d12bd2022c311862504d606220a2c02f011a2d72090c02f011a036e00594e316b900be01780538032002c5158000805f036c0658ad70242036c0058341005e0444065834112f2014c500412181b6032c005978915b5036e00c800b1456036c00040ff8eca2322017c67d0e2e137c234853127ee00bc4438345116e5a9c0bb40db81fe02345b0871708d2002c1a0867d2eba22044439117116e4a24b5380da81ff00640058a2b0002023400580ff2fa62e5207fc08d0032002c515834116ca0dec0e8829d0bda538478740f981fe0d141ba408d801601cc0469743024203e400c834121c20dd41a28a2b00020a545694121868200641ba9743068a43845158121164a33449898cb6824304440338fef10c22ca207fc341253e11044c581d081b70d140bb408d8032002c5158341011a538c2a3943306f60744af4862301165aa41358189000217b4019408d8032002c515800100160d040468177068a036c62a812115ad036e046807301b605cc0a2800b068205dc1a2812081b72b4c56d954708d26142046c073001602346318c5502ea2b5a046c019145602340b980db01fe0516a21927518b103fe23480671142221c3b288b70f9e191c46440db8bda082c7628ecd1a8a188c75a82131b2e0fa476580b788d21184619408d95b602dc5694073afa6002a038d5d70a1a49d2029c34f290e09640bb402f88d20632015d3fb12024e2a005c00b005e00ac0f5829d0032014c27980da80a706bc005c02b053a0064039802f005605140f5829d0ede1794038800b18ad00be046802f005607ac198829d0032014cac281b701fe063c27485450316000c82f8a78811b0234017c02b053a00bc07141af80560a7407140f99cea0442071c019066603e4071414580162b62017c00b18ae002c9a1802f15b2051426f81d2831749f42a281eb06620a748d285790d862292039c1c327dd002e005802b053a006403993ef09e6070c0f580db83362164279819b2aee1864198818b01b5066e301971e81b755dc307819a80e70064005833100560a74ac2855500e607ac02980db036e03fc0c7847f0a8a49f4237818b062609ca0c7c1d5107903fe30b818e80a700ac0f5829d003206bc07f84e90a8a07a445284450ba21754029824481ff00ac0f5829d003203fc6a089c506fe4bec43e943881ff07ac07f81d5a9f624c20d7c02b03d60a7427881af03d2151419885550af2087ca6e41af805607ac198829d003206bc0f580ff0c2253f47f0819a835f350403f95770afa45c4962883c831f469427884710a8a522c36a93df1fb218cc9b894ae83172664b0a4187a06a41f400f831f05720ce2039c01900e6002a0c2c0751711023600c8073866200ac14e81c306f5002e039802b053a006419981eb001618540468d571a8255dc0e3815f273d002e015829d01f2061403990e5072e002a0c2c33300e6002c015829d0032019c00d81eb062e1c240e38d3726720ba41b88311054609cc8c695bb14f255dc30c92fa824303345eb407380560a7407c833100560a7400c807301c7071c1bd40738056002c01780e300e604820a9c3af202d04860c5800a80e70d140f58331053a0064033809b09de047c16f831104ea191c0a284df11424ba4441807316fd038ea05802a805f549c015400b80560a7400c802f01c60cc40f581210c2a4d3c3e38d41048e1c2437b805502224a546ab8019269e1b8c14e8615048e079c36686d30c8e1984220800b02a624f4ac6895f01f2071a0a9c53b27ee220c81591012dea4b2c3ff412195a60484071833100560a7400c815306e20d3c1dd41538a6a00640e3881900ca2b6c56b92e929a6220444691170faa4c0414880f308be2b32090c0e315a64d0c1dd40e381c600ba080c2e902020b82017c02f107e00aa07cc019066650aa017ca8f005e0e0c56d402fa1ca00ac14e82cd038e2b5c0178ad308fe1dac1a8855900560a7400c84df2ce2221443f88e103d6075c08f85e3030e1b8c399939d1ff21c54204402f80562b5c3b5835115a604443758019118604141c5402b805e00ac5d5408d80320d3c19e402b811a0a84017802b0032054c19881c30382036c0f38345154a150c0718a2712d62eb459785510eae05cca338129063a1fe44008715095a1c5c3dc88f717520fe43cc84f32a4219d43308318811b00bc5d5812101f200ac0a981c1005e0234597412181f200ac0a98121005e0704acb8675165e000406692d30ffa22dc49d4153805e048409e802b038e03e40658ba4824300bc01581210386289a090c02f005603e40a9802f02422cba0a9c1bd019628b2090c02f03fa2e9207cc02f1549038e1998266805f0ccc01740db8032563a055c70928221d2a017c02b005e07040e180ab0032038c27990e501f20a8406d82a1000201ac1b481c10386155400c812116ca19f40a9818519d6374c0c795d31b69063e106827f1b5a09746db418581165e44af5901328e62d5c34e869682a707040e18dcb1f52)) (q (ReplayFast.packedGroup 6 0x149c4da407189be01c2197d29d1206186a196c32f00220cb21c1ce5b01ca38721c0c6b52a060aca1bfcae915d6089457642d185ba0b1c94b406785a20aec94b40138026019a07cc0f900cd061e0c3806683cf079c033437b8946019a00ec01d00cd005600a806685130a2403341cd839a019a17fc2ff00cd049e093806686ef1c7403343759196019a1b9c57900cd0abe157806683ff07fc03343719b02019a025c04b00cd0dbe875806686d7219403342cd859a019a1b4c8a900cd0d96aff8066849b093403343638cc6019a138c27100cd09ae135806683db07b403341f583ea019a134c26900cd0996132806684bb0974033426184c2019a12bc25700cd07ae0f5806686bf1984033429f853e019a13ec27d00cd0d4e335806683df07bc03343518cce019a0fbc1f700cd09ce139806684ab0954033426f8a8a13a419887f70e024eec9f5835103d21e240218763278a09bc24c405380a6019a1a8c331204a1c2c6be434fafba007a0bbc63f048d004e0bb801280a705dc02940f982ee03e2137c17704dd061e0bb8186868305dca64432582ee0c92042c17701090a260bb8288867705dc19d409582ee025219ec17708e50ce60bb83fe866705dca67432b82ee0efa18ec1771d5d0c660bb857a861305dc2a942ff82ee1012157c177055d07fe0bb81fe853305dc14c404b82ee012a17ec1772a410bee0bb93c285f305dc8ad42f582ee2252167c17725dd0b360bb958c859705dc41d42c982ee3b3a161c17710490ac60bb92bc855305dcb2142a382ee4ada150c17709910a760bb96fc852b05dcb96429382ee4602148c1772da90a360bb841c851705dc46d428582ee41f213fc17724c509ee0bb93c684f305dc807427582ee482a133c1772259098e0bb91a684bf05dc81a425b82ee234212cc177206d09360bb8ff4848f05dc2cc401f82ee007a117caf716be2be2112c53b14fd087e10d82111c2908660008c1f0ca2304a107cb6900222a52106c3b70c3d08060bb84d1077e06a481441fd89f61d3a0f9c5db1e3507a6198913883c31b1c0a241d7817e05120eac0111249074eae6806683a309d403341c78afa52f20e1c17703ba50520e0c1770f1256b42a384f32f5506f68778bf6836f0cc47d941af8cd2019a0c7c5472c790636bde806682ef002c0bb418b866205d20bbd84d0022260a0bac27900cd05be57f85648017002c033414584f6019a086c7072c260ba2061d37105d1026e22b925c80cf030c5f28abb00362d0c55d801117b6026c033974317d64394086413f8eee39f2061c09b157600445ed80c3027e49f417f972b0e1251e209fc09b307a030e55d8011027d026e5f480c317ca2aec0a2801b1142220488b801117b6019c51a8b4301360a34ab98bec8137004404d8bda828b030c55d801117b62f9400d8067168625e404dc09b17d5030e55d8be901860044243813fad365d8c5ed413bae2205bc3ce412b86921d5c61340c38256051409f8a8d0276030a09fce2901871d1c09f969b028a15140e08b45234a2d2c54685070ee219c40618c04827f04fc0a282c3168504fe0a2813f16a25f0c0bb413f828a04fc0ba8b4b028a13a42a285070ade2d1c237875d169105d60a281750a0e5f0c5ed818985e2489a0baca19050a5f0c5ed413f8a0e17ac233813f070228fa09fc1450a0e15140ba813f11e257945a881c102ef2f6c0088ac682eb141c0ba80c30d461dc43388ac721fa2ffa0bac4670bd60e042834145828a141c55d81732d922fb20a2c2a917b6565c27480c30a8a15bc0ca91b7019a48746f8412b822219745ed412198ea0044580410980222bf207cc1dd286d038e6ef820f1eb9036e6968d77043a33b2065c0cb1f0a3e343538f8e8197032c35586a91f29032e1b58f86811b07846ee407395da0d3454840718eae1f0a019d4711a16512a017c17326a6519a00cc0cd01a22a5a009c5492bf9002e005803322b200cc00597bd00664394005802f00321c0c2af8013038e038c1a7825e8027002c019802f068200640de80130255014e90594aa806700bc029803303822d8401781c1151e002c2a397d32f4e5aa45b2800116ae191c33e80b908c21ac445888b3222e214c9cc92fe8067014c0198b6118aa032c56b4033806601c4005978900e6023406d8019069e5efc000867d01f20bcca058ba481f32b4c273800b2f1201cc38b80f90dc61c3c15881110a025f4207cc00b0eca0d3c1a0817f064200545698019186602e47138fe104c60ba206dc0cb068200641a797bf00023fac084867d111a221c55287d5116e0a740f58872811b280400d8a4a80e731640658ada80e300cc039405380a600cc00597d300e2315463197a715ae0004b848c3680e3002cbe9808d2f4e000406d80f90e2e01c207ccadb195e30ea06dca01148a5c24529408d832a01ce0e3802e80a70654019802f0aba071a019c03300a600bc0de80da80a7014c0b980330016538c0398c5518b21c5cab8834d2b62127493a8869100230fc00088f72f4a1e6c6a885150a9219d461986e3254e04449fd8c2480a700cc00594e315a500ce0058053006600bc0de8a8e8067002c019805392f2019a019c07315b60ee4566402f8032002c1a0802f21c20dd4019808d061100ce005803300320d049e44033801600bc046974300ce2a3a017c053005e31540a280530016) (ReplayFast.packedGroup 6 0x15c428a923d001600ec0de967501322a44357850f0c6202f60c0956500fa4bb402881c281331bac26c809915da01cc38b8757066a0db204cc1730172408c2878105050254d472692ec80bb11bc01784f50ae21454339923d001600ec0de8c8b18f22ba405c850f18da0954ab295eb25d900be0058143037a11bcb3a81c5247a19cc0c9805d0cee32645b78c7915d2297c02b834d0172042c017405d837a002c0e2923d08de050c01d967500ba02641df85770a2a5ae204cc1c50ce6064c05395672e6a424caf59565073602cc37580bd04c202645b48adf222a295a04cc099114d02f67658ed108a61ce4169869e80bb0a7c02e80a72e6a57ac093405da38a51d476597931c9100ee005846f00761afc22283bf014e1454843403b88de59d4198805d0076029cab3837b213a122a01dc46f007611e421c403b80ba0cc405e837b08de12ec26683a9075e15dc0e2803b0c1618540a5403b80ba0cc405e837b000a09f4a39846f075200fc1b981bd2cea04e401d8c7d18e2323c5dc80cd071201bc6c6403b88de06f402e8331017a0dcc13e837b007e0ea423986750272094401d96d30a3504e65b48b6709ca11f201dc1bd00ba0cc40a180bd06e60ea4239867508de12ec2bb81c5099a0dec002827d28e600ec0b5803f01660bac09c81bd183a181c117428195ba0a0463640998132116c56e863105035b2c63840b398de31ec6b08bb7016638920a5d1250c4102f62379675213a111202ec05d0b6611bc0ee81eb017a00dc117814b20260e420a5d00b0296268a05ec0bd08de088a117c46f03ba48f427981c5088a18fc18c422385020eec6ee405d83d611bc05380d900ba4c1cab395eb04ca16cc0ee8223045e05dc368422f8b6616243b6928709e60ce2111c4f1053a55342288672837b11bc1ac8223077e06f417e846f0446029caf5836f2cea0b041ac85151d621afc1ab8490837b0ae417e846f0446029c06c805d260e559caf5836f2cea0b042aa81dd2aca08bc28985150a8a4c441cd81bd09e6530419e825d0586099c2e041bd8a8a55941ac8143002211bcb3a8307037a2c141de8af6837b00441ac844b10062a841078a990c6206f495a444b802200b457c8b07077b116c453430788de530402c844a845f0bf405382232bd6559415c846f06b2050cab3836f2cea0cc412892d909320dec0f586cf0cea0b040088307077a115c11785f119f62c1222bc2c100222ae454584571569126623792d905fa029c11195eb2aca5cd41ac81432ace59d41608011053e097424c839b09362adc5558a8b15522abc55a845b071200b402c8fb889370d64008849b05820234117845b041e2c1417791e8845f004457b8af105de08ba24dcafb18762ae422d808c8933559c1ac84e90ce65adc08f81c485730bf4053846f04465cd41ac95eb04c2099415c848ba10e11e628a83bf8ade244c2ba42b9802211bcb3a909d2aca092439c927d0e7e2aac5548f83155d040e15c810287070bbc1768a1086df0bf411194fe85fb088c1ac846f2cea0dbc1d4838305fa200c00883be85fb59d411182c106de0ea49ee801106b211bc12882fd24fa111433a981311de23cc815881d2cce2a841078a9917ee18c217ed67504460b0417e832887770eec6c442fd88de111431f867506de0ea41c184cb09764f74111967503ba49f4008835908f21cfc00882fd160e2be458d847d88b63e0223cc803077f2c2457d80cd08b6396a1c1c36f099a12ec265855509820a7c80685cb04ba0ea49ee822306b259d435184730d7e0e0c395835705820efa1c1c67504a20a9c160835906c20e0c41788031036599a239c46f08890e0e1ac838300220d844178ca7222e4acc95a84b527f22a7a1b7c46f087214541b7856e88af604c479881d2ccd0dbe27a846f08721454111836f28751036036845b07124c0c6ee436f86b20712111d3dd2cea115c91e81bf06de06b4111840d08bb0d243eb440d8022103414f8f7e881b022c20688791ba5103604586e51ba50dbe1b7846f08ae4b6428a93110a3249f491e81bf09e659d40ee843b201210e433a863f099a132c0dd83451a72004417e8b09163a103457d87ff08b6117217ec7571bf20bac17e436f88de115c96c8515262249f491e81bf09e60044b3a81dd165a284c583834906de10ec80484390c7e2be458d84cb00da116c69c845d9baa0c24045436f960e48f40df8a1308de49f40d6822315f22c6c036845b0e61088e237927d0c260ea49ef956506de088a22bc46f2cea196422b84f5037e15c4339851924da0ca41a281bf09ea0044568801102662b6c1b6cb5f06da46c222bc3290cb259d422a92270fad115600896bc832f138c38b87570aa214fc23d8bf710d2445c3f48875032e4ad21c1c011089e19dc5968ab72ab62be2117c22f15f50a061c1828088a72ebc22d8bb086330c1418c4451838a1bf46fb444b9f76374c0758e3086ff0dfc28d4445887a10ec25d940c883b006c5534405850a0c8a1ffc6cd000105de2e7817687fb1c0c3af43e398320f3600d8ac8878f156431d937c87830c2c0fe43bf9e663ef47ab84551c610ef67c28e1f01d636fa1ddc0e71b050e0e074838285030a0472d43b99e2e3b0c1418ebe873b118400043978a9e12aa1c9c6a308ba1144084958308a231ca08bc117003d0e3e0088a148717004457b43859172))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc44f8d330662074413c82bb021e40fa13cc9eb03ae222430682b106ce0c143d041d783ce13cc19881d70e06227a0ebc1dd03b2002400b8d3303ad079ebd790e5261a0cc4346868905fa0bec35e86bf253a07140f3827885f713cc19889eb05f64e0a17ec68d06621adc35d89eb03ce1bdc16642fb85a6099c00b800903ba075a16dc075003d0b2e163833106450b0e00582ac8223044452d801114150a8e7f983f705450ae63bb8ede82871314260848502850abe25d84bf00c50aae198854713c107860f0827285031b24361827c846f0d3411b425388b61bca128c21d1a5508deab8888129a6140c28082da812b26d429386910ece10dc1298094845f11bc93e80ce844b1da41e34073858201ca0f4c53b06f900c6018968482ef07740bb41cd86be0732011c3010045065e0ef86dd048d06262c0833882c30a7c1574095812a0cca09ec821000104aeb229371272209f2067c0cf002204f40c481971416281c47c8a051412116c0b083a50256284a0d9c349184d065e0c480cf00222b2c0088427159d06260088acd0022033c56583310022033c23781bd032e04f491e835900da116c0d98ddd209626649708fcf1f16393c35d8444827b033c0088331027a11bc0de8189032f282c5038a050712116c3798fc5015e59141284189827a11bc0678011066206240cb8acd05e2139c38b81bd08de033c0088331036624b457c85470cca0d2417d91d316f106ce036845b1bba3e8c0458999047a08dc139419780220d6433b8687160a065caef8e72831304f423780cf06b206cc0c48687081a065a0d9c011044904f6067801101ee04f40d981e9044b062458241e9802207a43ae8af683d31dc43c9835900da1d74343822f015106ce5058a07140a28441c484d703d22fda09ec0f7002204f41da93dd142504f61ac93dd0ced033e067813d01ed033e1ac9355019e08940e240f780222b3a067c0cf060a504a067c0cf04da4d540df813d00221a8c0d98b0b16222a5c1a580f68367033c9aa81bf0eae469428a84710f264e6c0d982c10cea0a9c6fc4251a6e2051209ec0cf26aa11c409e81bf0eae1e4c00882c1083e006406f8e77089204ec54a413d88e20d649aa81c50692004409e81ad2b262b3210fc4491ced04f60088fbb08922b32067d35508e2439c0088b07027a2c4c22480cf043e0d247dd421f86b206b410f8e76819f00445898359019e113a09ed35521ce0d6411281c5089e06cc39e813d23d108968d28515201206f428c851726aa0cc40d6832083d321bc044984a82c3135c1c484f308b60cc42aa85472636577c87081e908de1b8c37a86ff27f6089443785870e464e7c5c882512d020f2450483a302ba338c0b0425180de0224504833b15590226437885710d221741c485392c6a0394044413b81a61a1409d41e989e60cc40f4878923ee1d841654225859609d43c6413d80220d6433b82ef156d043e28b943481ef1d5c95a88ef11e61f44478902b0e2e13d409e8551002211ec26c82510dd62d7c11282c5080e2fdc7ff810505d60bbc32980f7071a102c208810f0fb620b42fb85c7096e049467e816a84db00445664251a3620aac1ad8d7e845f0044068821f162228240c48b14843f0344282419d84da266c0ce91ae83cb030c0088740833b18a452f4197871631b20c8c00b0a09052e00581c48287018c00f413984220792061c35d118102f66e68de50eee378204ccc7d08b631c202ecc7b08b631ba01dc437087a06b4b86402f837a59d40058143013200bc05e81bd00162b240de800b16a6002c0a1865b2cea06f4017805d0076030cb3a81bd024f002c61040c3819a02e40b995712b625b241a687cb0fd6214440090a511ee04149788d1f0a120e1c20a845b1d0231ba02ecb6915be049c63d402f8132002c0de846f00ba00bc63c90491861017657490490a3500be01d800b005e017404c8139037a11bcb3a927d16da323c6338357069a033405c80c2827306f423796752aca1cf40a7815500ee322c84c8e4d2b32402c36d87288133017401784f5001600ec0de8487013204e4ab293df03661cf4694815d28ea01dc2be8bb5040a2dbc63c8ae926e2393405c80cd1bce087c6f64139801606f46098099005e002c01d81bd08de59d40ee813919324b6428a931130222fbc98382668273002c0de8b53090e026409c8057005e002c01d81bd08de59d4066834d02962b7422d838906ae399c7dc95670735052e1a680cd0eae15440de846f03ba05cc05c819d0ff21fb4429902b0f6a06441fc9311029631b412b826717dd052e22d8389119e4fea09cc02f0016050c0de846f2cea113c64b8aeb193631ec39e80b9019a0d3463783570187116c73394ff1c590266243805d005e13d40058143007606f4b3a84d90132113c5758c9b18f6196c0b995b10ff21fec3f6902b109242940828139091a1b8c0618c6f118e0dd45db40c389ea5594694815d018504e61c38d291ac1026601784f5001600ec0de967518422d4c3ab87170dd6121c02b84d92ae25b2497e88690a1605cc259848d15be065c1c38d2915b9017623786730016050c0de967500ba026405ec51b16da323cb658c8c813311bc01784f50ae214540058143007606f404c8aeb18f602e428780bd18dd026602e800b037a59d404c8b6915be049eb658c7c81330174237802f09ea) (q (ReplayFast.packedGroup 6 0xdb408842778016304a0e7c0b913220e244289634818707ac1274069801611541f1401d803a3c4c0348805018501a6034801d8186004400e8ad880d301a424580c309363c7c44388b704ee19d40e7427786aa4a3a0fec00b07c5030e00e80c3018b002c56440c38016006c23d8f1310150076488801d089e030c245849b002206e433a80c503fa4b7445d884d079628020fec00b003a113c06181b909361dac0bf83551b62001c1fb848b000259d416782e503ee0d448b1976702c209f4229830d0d7e17c44a340c58372115400887dd0fc61efc42e88b711ae4b74000967526560b94a9b8715018e151499a8c351615030e995800b000e307400584cf06aa4b3406381b9000e122c062845301860c340ce808b1b7228dc15680e1acea3052062c35507ee0c640f7836f1222130c26792cd0ab212f4826848b018a038412491ef02c205d400040e1891603141aa83f7063207bc26792cd0e4e06e4003836f06b2182cb0880e104fa35f49a3890f032503164888355099e4b3439381b9000e0dbc062829f24fa064c375800108ce05d41ac8fd282eb119cae5411d80de114a00ec00b0aba007429a848b09ba006c1aa836f082a401470786750c7e031c13b8c6b000252cc2318881111a221c0ba885d0faa22dc950930f245a1acc570811d15d2178c34a830b0e4207f4383819684ef0d5480286750916126cb388887116e073e9168000803b007400583cc803b122c24d835d00161574271872b0ed60d541fb87a9094a0cfc13b84bd099e1c54393801d2ce20d0444281cf10fe449422982a724290d76245868d0d220d541fb801d80160dbc20a82b701f207dc1aa876b02fe36c412a85350aba0b3424f80c701ba0d7400182a3039e00744578452893f002c707449baf5e0ca224cc34728051246230891a83831c0c2af81c0891b0734133448b8be6122a1b2c54706c9122e0058c1086b70d245f3407189be14d4038835b2191121e00581ce890b099c3a541cb8016072a240c00b039e3b4a23ec00b183111ee0058c1e88f307ac3af44758016315c5ae8c19005a315222bc3490cfa0d846fc88370a022472229c00b0b9a2a92228c131022a05aa227c00b1015112e1829512863324441aa831906dd0ac681c81448197032c15844298e961d443918266878306dc47d86a5075d0cc67208e7d01ca3782145c28b05f20f020f0c33103c1109e19896a285fb0cc417e428186620a0205ec331017900ee198803a82570cc4095410f8662043a202c33108090d96198836483830cc40e041d38662074a009c3310025014e1988052830f0cc40c3437b86620dea147c331051d0056198801485130cc41444423866223f2027c331009d1076198959a86d70cc41b54415866234ea206c331208d09f6198827c880f0cc487443f7866252c21e4c33119c90f1e1989024877b0cc4a534273866209ca1ddc331238109661988258876b0cc43c643b386623dda1d7c3311f6905161988144873f0cc475341d1866207421c6c3311dc50c861988320863f0cc418f438b86623ae21c1c3311dad0c6e198831a86fb0cc47324373860217e21b7c3311bb10db627a816685e70db457482f314050db6008838280bf0ecc268805f0bc108462cf8211211d085e6f08fd5042e3d7a1b3c3311b990d76198978700a2471c0a243598662095c19a8d3a85b7060416d434b86620a7c13e433da31a4a5219dd7cb01150ce61db839e866b16bc0cb432586623ba2191c3310f110c762eb95d486270c4c7c943198c7e0c92189cf970d4a3e6217dd61d2ebe0d8216ec945048d0b1e78782111d7d0ac6367800085431a8c34e8fd0823b280c00d8a5c822f047408b4295963200446454263a8922b4211cc3311c55089663c80111609079e22481e6804b009466d950e83f318cc131413b869a04ea0f3c541017226ec4c8810510a227520ebce5101ce3832041c0370116020c23884f103f1066e28a93e082eb10745d940279e7a3c8410b8dac800f439411c81d7000e1dac9be86930d2a099a003c1750e42079c00382ad09e61dac9be81c712c2009c33a83312f5e0714185952d0ea2066c11a81771e0e05140578c9d003203c43e5885d044a2a4c54e941b152d0896b138ace82eb1c840f38007055a1dac01390bf00b20044bd788bf038a54b423a8c9d1ced009e279857708ea0c0c9eb40078472075c0f384f306620a5401385130a2e146485f937d0dee1c1c13d81750e42156413e81d10142463418890392f5e02fc7f082df0bb2001c1828d3e82eb1c8416382d30ea2108c1914027852a08e40eb83311ab2009c98681d10ab21bdc383827b062614aa013c4f30e42009c17d8750804f08e43a281d70b7a1bdc19884f321ca0a5481f856f1ab20b7401390dd048d009e15885870ed2089418e81a7004e05dc0ba803d038a0a840b543078662245217dc2d304710a56279823903ce1c0c699427990c610a211cc88913d6075c198829504f208e4301860f063a0bec17ec63f0c66074217dc1d713d609e430782b1111208e414a889f03ce13cc198828b223e0c4469981d084f30a5413c89eb03ce0cc43b590bf26fa1d4c240827d03a202841888fe105cd0a5644489eb03ce08fc14a85170a6640fa14ad08d217d09e644489eb03ae079c30686190562423439081e713d6183430081d7052a0ac418e82f51112) (ReplayFast.packedGroup 6 0x14401bc0370312011c2378087047608cc36a4189807a020c2a293710a2a011c23783a909e24bb4b1692a707da014401b86bf0476062c7f38181038500f6041854526e2145401e92ed284a58b2081c1d90b66040c123403d807a02fc134809d05e5040e0c4810285e711bc04185150872133425d843b0d164c4428b851303b2011c36a85b3048e06242d98555020707ac97b40838106011c23781030d950a4e0df96688207040c18480d7020610cc347868b0aaa0a4a153c46f25b2089414f84532c7a5f2c153808b1086122a149c1d903ee07d414282928017002c17941e58016079202ec00b00b902660058098833b002c0ce40b3801602ca107c00b041d0e4e00583928433002c10c414180160502090c00b024101ce0058072885b002c401442580161e921a1c00b06851016005865487e3002c32d43e3801622fa1e6c00b2aa50f2e005953a877f002c4de41c9801607221dac00b13010e96005897c8723002c4bf437f801631f21bcc00b18e50db60058c7686cb002c570435d801631fa1acc00b19110d5e0058a58867f002c5b5433d8016305219dc00b19010cde0058c7a8653002c52b431d8016298218ac00b14810c360058a62857b002c57242b580162b7a148c00b15d509660058aec8487002c5a9423580160c32117c00b06ad040e041804708de1b54005808308de4b648d2848b053e089422985f100de0efc00596d701160c340ce8dc88193011c36a408388de4b648d280830206100c117823b046a0324111422f8b6618841c885d30879040e23792d70871020e23785750106469423792d9005e035c0d681030a4e07d419f8288820716cc98881eb0c41020e04191a50b6611bc96c8047031608d493e856f0c4213d4988808b02764a6c005848b008e59d4237845303ca33ec05e8c3b045e31ea041c03d2989011e005804708de020c35b8103088a06b46d94047810611bc35b80470a2a10dc26593110a32145c2d683210c72090c0cb83ba8487251407c404788de020c35b8c5b088a16b42b784bb09ea4c1c02380510116090c97d85ff04760ba40cb82de808f002c04186b708de15bc25d84370a52149c1fb8321063e0efc005808308de15bc13292d909ea49f415a8cf10d6e316cb2284450d8a0d0402382bd20f609140f2819d1b71020e005846f01061aec222950b020601641de856f077e12ec0d284370a4e0c82081c5770aea12ec7374083810611bc36981030a2a09640f3950d25290966081851901060ca423786d30d1e18cc2dc8265048e0adc12c410380160a44b3a8357020611bc2ba8291010606b41388222820711bc041956524fa5914369856f06520c7427a82910c66122c32381e7035e0cdc67883150206147219bc33d04e50ca60ed81d903cd0c7634782cc852311bc369868f05220fdc16642918106559423786d305220c7401783bc863b146428b848308de59d42aa832920d606a40da856909a21c7c18e831e835312fc0d485768653146428a90f8852311bc36986330aea15bc25d84bf06120a44a4c84388523165c2c0846f086606941484309801611bc1df42498016223a0f3c7390492114a056c2b70809020e041835104e20ca2041c64708de06bc1af835124fa3f1c9ef848b010602b4045829f03a61b4c34782cd04be040e0058273037a11bc369868f03a649f4b3a802f06120adc0f3817f03260c7c1a28fd906fe0bac2128336815b11bc27a979f0ade05740aa851505d20b7c988819681070d44237927d27be3f1c0ec8379006e0994369868f059a020c27a979f0ade053c0aa80ad00a207ac04340ad8a32145401b81d9015a10e41d88103003d020e0f58082866f002c63e81e918f50ca6237927d27be024436983292f3e05747ec8908865311bc93e93df13310b3e237927d0daa0b3c2e093df0652051414f8908865311bc017829f06750b3e237927d25c200e44819013284a01440a281c32eda0402156c57d0afe1a84237927d055a170401f839b075213c480994252a990ab62be857f0d421afc303860b03a202847f0947300160ba41869491005d0aa67598da72d6608746868f0e810b04d404242a780de122a14ac305044909e60058aed0036324a109c2131e8908b61f8848a8277145429383b48103020424540d38276143406942258652079a069c0d30276615424e85090ffa12c413c41fb85520c8a0f3c00b1839073e0e781fb03cd073e0e7800b15d202e4112846f0ce60a542879355091508960058ae9017208b4230822509e254ac23583a90a2a3814bc58438844b002c57480b90016122c9ac8e0d052a4e44a0741fb839e002c5748b37045a4d5407090fb1931079e0058b11002232120e7c00b044907169cd848a82231d941da40e18016031400e85592cea0444274854501c21abc3b5842d0f0103860058111018a03840f38c128223002cb3a80c5000e00742458111038a0a9c0b981cf190a31cc63f8365237614140828bf710de2e444638453060207ac14f8916839f002c0fd8c170016073c60942a7801659d400382a681c3002c0704111801659d40628007003a122c08882a796de2da43578b6b16da0d942218b708223002cb3a80c5091604446398c7f01720e2478193911c19044600580c503f6001c24581111916073c63c411189160e9406281fb066e09dc24b89b31376073c0328125020a))) (q (ReplayFast.packedGroup 6 0x2e43e986c081db00441c8826f142e1ba413b40b18162065c0088129044a04b413b8461025e122c00e85eb024e0f34076412f802207f413b80b903ed04b60cb8011016904a60088197016a00440cb80b103fa1a8c0038129062a049c33e8277043202e42308d2f116622ec42987d3082e03d4360838700ca58b424541298722488c0df96d7300a046c1a080b5867a270413b40b18162066c008931304ed02c60cb80b10022066c1a68127000e02d43518277043202e4230965128d502d611280110bc617ac2f6848b08a602d419e8b3704ed02d6112819b00225834ab2846b062a01940a58129250219ccae440b18336113c00881971a26049c1d283b50a6e05cc0668469285e60c427f819915aa220444380b1016a0d149f884a9025e04b440d88b70f5e1ec48028811102e19d406086b120325e7414b41fb802213fc1a68127068a466c393872507ee0bfc1de824d04ae07ea074ce312e0a39b2073c0e91b0a039c6c540e981d203ac6f542759cce38b40728dce84cf09d41269384827b04f400041f18ab21c9c26840ff807203fc21341a583e20b8207fc0ff2a2a3f1a0d1c1a30349069e7e583c31f8906960d281a704b509661e6801126750426084837884a70ad422f82bc808f0e740908469008d090e232845b024107e6482812683ef13c414d419795b2004423d4035826660140cb88ed006a0d020fac4611e150796235848a83234ff4229414789c20644b328881194e12641df836524520d140a382eb04fe07920a3c36509c259949148345110a45740948147232204141ae84ed0e12452428b90bf03cb4b541ac41cf83ee09f20dec4f9091506ee2d685fb036902b6123825f015906d613382f905b906a618182de8343093ca25845283372a3c0088242832f0c147fe41938bd608920c5c25f0491006e008801b08f90626c2d848a830f01ec16d41778a624b0209ec13d00220d0a09dc3f3091504de1c98121088e04ae19d80111619048e1698122821704cc085411d860a157a085c137069d040e13e95bd04e501e603c848a8193448495540b38752122a050c007044902662f185eb2c1a122a046c4f10915022e1838647113e1b8c5bc83610e2a20cc41a927710fe22dc33a87350d6217ac2208083a50a122a03fc33f00222a5a02ec3030449015e183889f0b6a466c0fc928e808f2c0c008836c807b281c0088328806f2c540088358805f015c245803d006e011c237807f028a00bcbe5805c80ff13c41d4978b05a9017602b848b007a00dc023805d2f2251cc13e807f0d7e316a03fc047006e00f4b1f8057091613c41d4846f07da4f7c2dd82ce80bb015c245803d006e011c03f805c80af0edc01e8037008e11bc02b808312120514be5802e810701ec02ec29f06f5015e1db89990696022a01ec13b091658fc01e81bd2cea017427984f527ba020c2f18193044a047402b818a810711bc05980c880af015c37587170215017609d848b01061a3c345963f007a06f40ee8037008e59d4237812b099a0ec421a80a10d7e15bc98d8519053e00bc08184532a5e5f2c0dd808d068a017404c817704ce02f20bbc22509c617c41628192814300f40418047006e09f434593dd014204ac21a84cd0276122c347963f037a0774b3a846f0daa178c0178fe129224b341a2831105ce099c112819309c60474162818a8257011c01b80b304fa00f4b3a846f01061a3c12a8fe1005e1a2c2aa856f0aee1b542898515087206a40d684d1077622ac19a82ad02ed02ce095808308de00f434793dd02761a2cb1f81bd03ba011c14f8103016602f41338186825711bc01e93dd027658fc0de804702564eac14f802f2f9607946ee80bd00b904ee041963f006e011c23783a909e258b4aa691ad007e09f2041c03d03ba11bc01780830276122c1f583a909e24414a95829d056e00ea09dc03d010604ecb1f846f25b206f40178293032608940239675023a1c5c0c580570dd619bc085413b808e0442041c03d005e58fc0de81dd008e59d423785150a32151c21b843b254e12ec26683b1014e122c041923d039e06d41a28189032604ec0c5c291066e1ba418e4189a9225b3408d801e8277138c0c9811d058a178c2f886cf053e114a08ec259061a1ba461d40838a2a4a9c245846f2622151c297803d005e58fc0de81dd008e59d40df86cb0da2178c8898083023a18540f2848d017904760c982250dd6064c11283cd02174edc4e683890652042c15a403d88de49f401b8047028a11bc01e9391007e0ea40d04103823a122a01ec037008e07442378103007a04ec2a3931b13c612ec27a843702961afc1534103820658b42458037008e07440a2846f053e4634229806f030e4b6428a9311040a062435f85af0e8a11cc0cd8197268e0b7a0c4c6cb011a1a2c22d840504cd061e22987710916089494d8842820758b42458037008e0744191803d017a0a7c08e403dac5a00dc0238145015e0744237803d01070a7c059403d891611bc0088b071636094a01bc04708de020c2a3854526e206242458037007a0a7c2298cfb00de040c05e8b07002202ca081c0830206146428b82ca8207097401ec037031200f423780830a2a4c4428b851303b2011c2aa822303161b543689363014e00bc34581f501ae06a41a0818702060b4425e82f4806f020c28a846f05e610e41d8803685e7) (q (ReplayFast.packedGroup 6 0x6c11041f580361e3a0f9c01b2a8507be00d8ad083bf006c58e41d787aa063c00e813b0c7a1d3a049c0930459070614f81ef04f9056e11e815a812b020404a415b82b63c9a0cac195043204ea090c2190669030e18080c280fb01f409041afabee081c03b82ac8187020406141a9860a07020b1c02f03ca07d40004141811a02cc14e4137805e0002095c3410871048603b801e81d7005c00480bf03a5039e35182c2818b039c13a40bb853e3c1c0f990748173077c0ec81a8812b0654156409388ce02e203fc0010276119c1ea80b8809b0c4c1ff40118022011e00d80c48023009494e8f0b0022065c0c6804680230044012804d031e4a7478580930002087c7878ed3053e114c03f80b702820484224812b012a0734592842906921d5c1758305059e283205bc45f02e5024e7858469004a4a74227404d804a4a741218f0a804b3b4c0128001009a348c6908f0b053e1b1435f84531e2a3c5c05b8eb30176024c78181f704fe574cb5940938b4a102c04940bb804a0004785829f08a601bc6d38f272f3e090a05bc0010d8a3c5414f826904ba38340eb8ec301d6263c6d38f030072014404381f680ff08740758eb304d23832026ced3004a00041128f0b053e114c0268197035e4a7c365807f0242006c0b182b50d220bbc1ad8c3a80ff06bc78a832308be1124207840b028204ac7068f030d1e0f1c00995ae809b0094000829f08a63c2c026845f0892006c012800100fe0af4017836480ff114c0128001044a0bbc0168ee1016e1094017807e816f114c11282ef11fe08d4be5922716490136112801b056a0bbc913802d187623fc1074025804a3c2c94f80b6804b1a8c1128f0b032e02ec17382e1026e165478a8ed30b9e41b432693bd22ea082c120823f045611a47598da71dc23afc026801b004a0bc415e4137832e089417382e10d464f44c068637026d0b9e7858ed31e1e1aac2f686a90bd63c5478b86a327a256cc2db8eb309223c0a09bc225032e02ec7858137086e4ef405942e1ad3a16b42d782e081773c2c33985750aee145425d808d0bd6113422c8f0f021230c421b86eb0b9e3c642d780ba8053006c0144237846e0002005c01b001504c608a813102d10b8678a82dd8eee3c6216dc6d12d9d0ae615c8edc80e7006c03940838162020a07fc2a701fe0ab216ac67d06921e643be875b2f665d3c35986b10e36166c327913084df0bdc268808704dd0b2e000821f05950b3e17d8361094e23aa165c29701660a9a162c29f00010a76156954b05390a2e29f9336823b0474145417789aa05da151c1dd0545021e1db8086856f0edc1cc42b1876e0e6a156c3f509150a9e1f6848a853b0fbc245429b872a122a14bc46d09150a4e1ee848a85230f7c245427f87c2122a13cc3d7091509be1e9848a84db0f44245424d879e122a11bc6170915087e309848a8433181424541fb87b2122a0fcc60d091507de1f2848a83ab0fa424541a787b6122a03bc077091501f603e848a833b13ac2454199875a122a0cac3ab0915063e27b848a82e709b413b4161878a0c5207bc0f70679051e1bf8011161104b61c7830c824f1f5c0934129874a004449140e383aa0e42070c3bf002224d2069c3b50022249a05dc02f065d00ce10580328097012c20e40b9834e3772013c02701c6087439740998bda0262042c4c12bf5007630c848a8037004405d801b083e007409480d1010a038423897cb01be087c13b40858176006c20f801d025213d40088085037e5b5c6059163032e0fc413b81270eba034c112885f221a285c22480b907f6214cb1a8419070e191c1c4848b08e2229a042c085033502c6238848a810b006c00e812902e603440088277024e15041fd8685025a0e5cb43400f801e021200ec0b10001006e0588001003a006c0088161089e049c6898197031a08dc112401b803a006c245818f028e058600881fd0335051e05d88b9080614844d280c7070a08941f584f9002206541c8844f2eea04949258725053a568200ec011028d006e058801b003a0584000802f006d058600e83b7016200440708000803b113c00d8199076e0074058801100020cf40cd869108ca033427f834520090076008801d04f1006e0b0801b0336113c0b9853727e9063e008833c82c300440c7412d8eaa1d5c1b4819681a71124ad340bb8162000405d812d002200bc069801d000e439c238918b032e57240b08357007a034422480b91c7a458c73b4161844a0044722839102c20672069c0d303330044093412d81a602ec008812d04f1034e05d801103fa0044069818f816200040a3c02f0679034e00890fb04ed02ee05880bb028e001c000802f03360044093833d0d0a034a0a3c0bb016200440978315089e065c0588011221e220465380010336344cc2981f9028d04be0c6800081770044097819b019a0c5405d844e825f04bc0588106825f02c4000814b002204bc01780df07c63942097c14b0022066c0668315017611d204cc09908a504b624388fe81db3c1c15840b181da02c4008812904ee063c59b833c8253004422781fd033609dc0668c4a81db02c424580ed03360334233812903f6113a094c12901da066c05880110722015c13b8345262504a6076819b0022049cb84827681db02c4008801d03fa049c33e921309161a8c008831501da089496e82771176) (ReplayFast.packedGroup 6 0x2c13981d32c92040c07d84310eca458400981e7050a177402f405580c60a4423b86c700aa33fc23f8063052211dc36380550526069c00580cb01ae078405380dd00b6079a06bc00b00c6069c148829308ee1b1c02a94c7019759244238ed303ce072c243855b0266527a02ac003000a00fc02a40bd83a2340413940ab8b6e1ae2047c06305260a4400580270016018c0d382910526023a050d5d31a9a349410e8cde812f3c3ca118da6811f082c06d95d31aea09446754087827a354a031c063056200fc00180630142011400583d520420adc2be8351038202aa031c0a1008a025c24381cb0266156c005847f09de018c001803f07aa0a04043949f03cd021e14f8453015642bc01340638142011404b8487039604cc047804f07aa25dc0898087053e0ec42be80d70406018a050c0390016011404b848702aa057417485bb0225025e005810f007e02f414080390006032c11280a1012e01144bb8557024604ac13e879f0902079c2db84b902660adc277904c82570a7caf08452824703643cf829f0552114a087c0bd019608940479283009e0a7cb5a84528197028400580cb021e00fc0f080bc821f023c05f81448197032c2dd8709056d032e04b8479017a114c0c6819700de3b4c13086c9051e2fbc79340ab8156114a050c0a1017b01141ea40a1800a02f204bc0a1012d02f60068087822615f4941808f0016013c14f8453010e02ae10280268143010c24a82b0812f010c0478339008a002c3c381972506013c1ea829f08a601bc05e815b0836021a027c00b009d023e2db811280fb33cc67580e51a1101767178e6901ca3742022c045000200bc220838700ba191c2db8113056e010c3fb9099044a1b8c03b405d855600ba022d3dd005f01140008197001600bc14f86c70d92114c037807d007e01740f0407d82260ac42dd854509d24d6405e914902aa3c9a02ec1dd032e000c0028039017a16ec15b85450532210c112402f808a0004017800b009e0d440898003000a00fc01c805581ba5922028c455008d013602880dc808b013435182c3008a110402e805480ef17ac6d5853c80bb16ec15b86e30086065c1c3972b044a36ac42a88e324f205ca02ac04500864264021819708f208940b992c303dd011608985bb0b6e4a0c02680450b0a15fc2be819700aa56dc242819280ab065c35195b70bd60174161404d8d46002c02685b7009f09f40e8803f29850136089803f020501263518178808b1a8c0bc804d00921224022836700da013c0898003000a002401f8043047203941be843100b203641d78333292207d2027c6a30afa15fc2db85b1078223ec34c85eb014101162b6856b0f0a233411e85bb08460112024c00b009e1e1401c901f022615142dd91dd1e22012402a839f064a04e41c5404f832e1a8c02781b700cf19440b9404f8aaa16dcadf866d02260adc31a8003000a00fc23f85450a5a013c0bf80d8809b114c2f7806f06ce1e1447d40458e960892012c63d0e95006e14b800080174dc4005801b04ba0c5c022804d29de0092026c11f021e0592022d37100160c5c112808f032e07ac229804d003609742df80450226067403b8067023e04cc087816a80ef4dc400581eb003609ac2df8045022606741e5901b03b21e14a77815d029e09bc03b82c3023e01f418b826b0e521b2a03ec6fd012d01de39282c311ca1b2a026c00b03d6114c9b8811f2e5608942a2812304420b3200dd3710016047c2df8045022607ac00d804d0a8a048c22982250e0a08c493e808303ca000406f80192db5013600d808f03d601342298225032e019e023844f2ce2223441c9701033501369b8800b023e16fc0228113033a023c0f583cb20360764099804d05a61bf424982d102d601f43c294ef04de05f413f80cb0da641a2026c01b26e2002c0f58133023e16fc0228113033a023c1e5901b03b2477428a85170a3202ac03b814d03ee0a4c1368511207605ac15d806702ce05a4a6c804d0b1e04ac3504169a23e239436841678b7e0114089829303ee002c9b8819d04e2088a03bc00b02664dc408f85bf008a044c0ce816702d25fc403b80670386043a0a6d01b079607ac04793710b7e0114089819d0036002c09980ab032e114c08f81fd29de05acae982bb091205343bb821704e20994b2481ad063507f6005937123ba145c28a8133023e16fc0228113033a07ac1e5901b040207f426586df055a057417141fd8796011480d824304de05aa055c269032d006e9b8831700174dc40f5800b0e12114c05582b9003607f413a401b84d60c540478197090e006c0358f0b29de0a3a15cc0ab011e07ac005819708a64dc438482bd090e1204135825d021e0ae41c142bd85da0582087c2bb021e048a055c00b26e2151409180aa80174dc40f58453044a002c15e84870a8a048c166d3710a8a16fc02281130462020c00085ed1f490af60f584530016023c0cb82bd090209ac7708f152d3a0b4c16e42bda6e216fc0228113033a437a15ac0df2c91013616d804c84ff18ec2eb824684eb07247694269844a114c00096cf0bda23ec7c9826b2b6d08060ec86d50da609c413282cd0bb2175c10042538e9e09b4268424385a60f9a111c243035a088a121c13302fe0b5c18f82bb02d508861778046843f02c4000401b8036094a10cc01b2d75006600d8018840f)))) (q (q (ReplayFast.packedGroup 6 0x5cc093842101ed006e2ae8015044a006c16280430066009c243403388a600cc68582c71d6500ce04b8452804f0c1427d84288037005411280eb0036095412b8027060a00cc0d080438086018a019c0eb030e00ca013c55d0901006e075855d002a08940e8809f0212120400a822501d60744072844a802b0054177845305d600440288173024e5d44441902b03d6006c01581ef12f2047c0cb82e925d21b8c038401586b6049c008c015008a0044172836f12220c6412a8067108a02fc027401580220b1422982e506de0d543b58911002a0c3c033807d009a009a022c0fd0021006e1628237018500460cd8045008e017c0e5801100263c0c220844f02e65cec06680f712563b4c49f80f30036023c04384111dfd011609b801901be394409b80f7029604dc06f8019008a39dc2248172808b087c2b580451ce235c410c404f809e073a09cc18f059504ae3158143055e553c19581c8804f14740134129a01a084a031c063036900ce019845282470234153411781be0064039822f021e546c735402d805a066a014c6a3005103b635180ec804b1a8c01241138d460f52088c6a308ed043e351813c81071a8ca8040018106000203fc6a300fd04260dd800082071a8c13140fb8d4655aa067c0cf000103960ff800081bb073400040db8d46081a06bc6a310d9034e351842e81971a8c83c40c98d460daa05ec6a3059102d6351980c81631a8caf640ab8d46570a053c6a3051902863518d42813f0d7c000408f8d920002043c6c7000101f635f800080cf1a4400040638bf6000202ac6a30d31013e1a880008087181c000404181024ed201ec23b048209f2014d44f0419009617c85d10c39004e0128063002602c400081e505260a440d3800b0082010c014804f007a55ac34e81c7000e433c1128197016a00b478a86510632083a01ec063034e004c058800100160a4414980250082010c014804f03ca0e1c605857326b2065c28b803d000e1e8c1128715016a00b422a899f094a192a01ec063034e002c14882930026009402080430052013c60580b10586082c0f284410079013e05882c304160794220856b0296013c2068111007b04f400083c1032e3f6c6f18f3f1fae194432682070f561dd401e8277021206ccbd9880d074e40ba027c40d0d3900a6021802500c6004c0f280b1049a069c0148f0701561a740f885d7219e466c0d5814a80530104130809100c6004c05882c304160794149800b0c8e000407b899d0cfe3cfc7218f671fae167c01440438026018c058847f03ca0a4402782a5038e0e84ad58042809f04f434e8d7a8087000c00280dd00f901060318013016207941498291034e002c0f3804f00860104261847f017a49ac93b8086808716dc2aa8103007e340405f809f0a8a21b2020c0130016018c1488293016207943b88041113e04f434e8dc11f1e0ecc794897b101220ac196404180c6004c02783630a8e00940f28555034e002c3c18c0b0082052c139817f296d00960318013016215541498291034e002c01284530586028439c4041807e02fc04f95c0804b004c03181e501620a4c14881a70016009418082250bf2092c06f80190082133c09a92952e9204f473f4041800205ac021863d084637dc67f83a1084e071c0cb813f1fb90096003830b027a1a742fc80df003201cc1178e6a8027018c14982910016023c0098453009e0a7c020804700aa072c0998067044a0c2c012937480cf113c023805505260a440d384412eba223441c81cb070e019ca63814503ba029c064810502ae05dc125805b022e07ba064c1331fe1019e0e5813300ce05ac17592cf06c1019e3958387020a05dc08f826280ab113c14881a700aa0004126844100ce0294112830b02ca4dbc0eb40a5aa7a5d740cd82eb110203340b68ca7024a067a033c13326d6306c175953d044901561a290b700bd0106023804100c60a44149808f08a6002c2438013009e0a7c0008055071a367477b8ef51d5225ec404882b00ce0cb202ac063011e114c009804f053e0004402816108824aac0698129110222344438ca7222e20e445b849903360d5409382d502e50106031800b00aa004c0238487068a0f24020805f868e066a020c3451fe6521c26294c7028a0a8c021829b05d203ec16f80410a961c0c770806904490156023805500be121c1a4834703363fcc2679327024d017e2438efa80ab113c1a282eb011e114c009804f053e0004220804706c2032441b914308ae5cf42b2812d032e14bc20e401380c6191c14880131a0233fc001800500aa0364065964880ab004c67f8d0100c6015414b82910aae16dc323808f049a069c005845300be04cc2438481014a098421881b11d863c5c1438efa80bf035c268805f0c66175c9c4836a81af3484892848680bf000c89284c3090e120478b82611d860a0ca4f8ebe802716dc0318055052e093402f80d70cda004c4bc848681af18ccbbd401380be018c00982910c8e0292065c1cb014b0dc46d380e51ca1017e03182910526015414b80130586002c14d842b00be092c5d382610602121c1dc405f8586155c2db800b03b6089c02d80cb00be029400f817b01b1032e249849505d1017e23f8df48027018c14d805505260a44005801303ce531c05f800d080657e2009c063053611fc02a82970aae16dc1498291034e) (q (ReplayFast.packedGroup 6 0x1b8c37581ef0a8a35f4009856e8053005400581610052065c019822505e200ac01788b510fe510439a81050dc61bac84c81ee8067002c0148015000e00c401788b1222e065c07781268063065c015c06302e500a60059159001600540b08029044a096411284e705e205cc005854701fa555404d88d311ae191c45b88390f0e00cc1b0801d0cea0234087807303ca058c05981c5007603fc20081208053151c00382252a6e0144273805f011500962a3808b068a0fdc02b401d804a08d40058117037e017a005c44f016e00ac229800b003a0894038803c803b1cac00e8487052a00ac005802581ce3dc2005c02b08a6009410d8215008a178c00e848705de08940e5844f016e002c009982b02de220488b844b0e2a1c840688126801713ec099855b0896130c26581af054e002c78e4025803a121c015845305de089427d80e305d6072c099855b089e02dc012806502aa00c401f810d1ade102401480e71f0900a601481fa807f02dc2658721024e05ccba8888d110e1f5445b80f30066031c33a8067087a03da018c06509f602dc0888113002609e40ea982b02de223444387d5116e03cc01980c70cea5dec2144025803a121c015845305de089427d80e305d6072c099855b089e02dc0b584510236047c0b78887116e00cc33a80310222044c09c80b3068202140fc977b004a1342018c4530ab600c4037829d0996130407381288063039c6de402b803a121c22780b7006200ac26984fb037a13bc0af8159056608940218aff110a04b406081eb06ea1b8c9cb83870b460184049403d820e0d14020402b807e007424381cb0266159c01e82250616156c09e844f1e3e220c81581eb005500fe227801d090e072c099855b007a089409e8f1f111a1f541858031016e019403a815500f603cc07a80b9027e031c05781a302a202e42ad81eb07fa11e416f87090a960c440a28d6f20ce10a201ec031003a121c0e5844f016e137cbae888d110e1f5445b803f0bc604b4019864700d20194930803c80d304cc89281eb0ace552c79a80619f163cec6ee822b0ac23d6a015c173005607ba01fc01d090e00fc0f582eb089e02dcbae8885109200c40308069026e0ab2034c137010101861d1806100ca04240404061849601842ef8208807f113c05b8031003a121c0e58133020e0d1402085e30086025404082ad045a132c0598199001601a407680fb292600fc12d40698f52043c0974041aeba221c45b888510fe137c09680330e761cd432386750e2a1c5c37187a90646036a018c01d090e072c099855b089e02dc0888113002602cc0de8081027a04ec11285e32eba221c45b80330cea4d94018823f045605ac0718133022a44941a0812b03e500c60898111016600740e58013090e06f4040813b0bc6113c05b81330ab604f4112975d110e22dc019867526ca137c096864703d6449405f827c803b113c05b8f0b022600c40de801d0266010408b401d889e02dc7858113006206f408880b30026045c040813b00be00740528224806301a408b844f016e3c2c08981110166004c7698031044a113c02f814280d3113c05b8f0b0226004c08880b3022e3b4c01882252eba223441c806906c23b841a2823f047a3fcc25f813a80633c0c395818f003a01fc787822904663afc7598211291a00c20a1c051020d04e60898138827f09047c5413d861613ec00e808126ea04e4156822d0996130431e82528273044400980b30311045e0738ed28003045c000402980520002076c0ed000100960128000814b0294000407780ee0002089c11300010126024800081330264000411182220002087c10f0001024e04980008107020c00040e781ce000203fc07f0001022e0458000826f05d4000412f85420002081c103000103ee07d8000825b0e0400041098c5a000206dc0db00010306060800081af035c0004107aa7a0002069c0d30001032e06580008193032400040ef81de000207ed185000103c69618000817b02f400040e5a8c2000205ac0b500010376be4800081a35d3c00040cfac6e0002058c0b10001030eb2c80008157267400040a981560002053c0a7000102864e08000813f5504000409baac2000204bc0a10001023e69780008113547c0004087a4f2000203ed51b000101c62f6800080db19f400040678cf60002031c651000101568418000809f1184000404d8d620002022c5ef0001010e2f5800080671acc000402f8d6a0002013d7b300010056000846102e5004602a8001808e005422781370022009c0a380370892034400081df005e00cc10f97cb1f1639dc09682c5108a3f9c2e484528067051c29c80a909ae0e24032806d0112123c3c8812c805f04dc0088027006e03440a38449058210b406f970b1cc239dc3e582c50322087a000c1370022009c01b80d1028e11249ac854500024e1c43387d52ade4ff407980f1025a114c03280af037e0b1415a4027820e009c2a2927d000200cc01783491afa1b8c384822500a21c5c77e40338a8a004c6b84027869204dc00880cf004e006406f822f1cd9009e0df97cb043e004c10c8f028037148c2928320802b006c0088015044a04bc0cb800b02e6049cba887571102221488b884922ba07ac22980330f2e12bc25384b102920584c1581ef004e04e4037809a8067004422e401b81c6006c06e80278022) (ReplayFast.packedGroup 5 0x17e412582c1045e016c07440058ee200540f5801700560094180800702e6018c00584f5000a051412a81870bf20b04198802f01b10016012817303021dc400a81eb002e0044015800700c6002c27a85cb006600140c180a3013a5b5c12485170032268c21f801303ca132c6b8896f044a03c40168fda801b1dc400a81eb002e0044015800702e6018c012800b00aa00c42e58033001a001404e80ad02a65b5c00cc10f003239ea019c1730ee200540f58017004a0c0400380630016061c2fc82c1045e3efa018c02502e61dc402a8181002a07ac00b802b0602001c031800b09ea051412a81870bf20b04018801f01b20ddc188805c80630154180802f830a3efc02c8330802f161400b800903ba164c05f805502890046003802f0b1a164c008402f82e6018c3b88007002a034c0448675011e22cc0658025001600bc01882470b9e3f52018c0d303d6018c027858704ae0324057828b0dc6008c05f8183013a5b5c0c5402fa202214c06580d300fa07ac1808063009e178c04c8225023200bc2c380c9015e4d7c145402f8a7e018c123811d0bb61b8c12580870ef202041c4875703bd00ae00a81eb000e05cc031877100563e6417e8f9701a60152016c06d03bd00ae0368126803b07940a04007804a002c0dc805f000e08940b9853f00c6013c00a819b019a028407b8099005e22c445988bb194e44043e98e8d033e4fc4286812500ca1de42b386eb020500560b980e7001600740038015045e0b047bf4027821e01f400c80df1cbd005600a8197004e037407b800b004a5b5c0df801d01ce03ac01a4027801600ac00ec015005a065a00ac02708a60894177801d0016151c00a822500e247b4419883510fe22dc0679641005d00b6229822505de01c4012800b002a00748f68833106a21fc45b80cf005e1b8c37580631bee30c2014c08f241e03ba012c1610052002c012802b800e049a014c3490056065c01485e3004a05cc06e853f00c61d5c00584f3002a00b43bc86e301ee00c4229830308f21d3c08287150e464acc01988ef11e223cc6be8853116e0e1c009808f05b2104c33a83f9038900ce0f581a529f60c9c67c403185da01ac167402d91ba445c077402b804a009e8ac800a804b00ac005822505e2139c0128026805700c40cb8029044a01c4229800b0086023417885e302e600ac016803303de07a48d58127020a1dac1aa85a1014203dc0f280b302460ab401c8079051100ce0cb802d0052002c021808d002a00ec019402d829600b201dc54505e215540bf80d71f4e0afc20a8027804e049a019c54508fe15546be80131e163f340a5817f015100ae0cb808d044a))) (q (q (ReplayFast.packedGroup 4 0xdcc000400d804a002c0018197035208944bc81730186002607281de800f089402783070c8e001c040821900ed001e18386470a8e001c2c69015010602ac00e80e0800f014c0258695017500160058003032e151c0b9804f002a009427a800900f607b4002889f060e015c025931b0c8e0d8c1a286750026013445e883906c20bac37d97e70122029a002c015004a01ec0058373002a000c16081ed0042082c1178813065a20a444981e31e65000e0b9804f002a00940058771000e07ac0158011002e00142bf85870b1e0034160825f01f2062c29481830c8a061c048800f00065f9c06c822f00260312007c173001e01b4014400f804a0054180877103d6005c0058173009e001c008800d000a161c2bf858f01f2062c0c1818709ea006409a816b020a003c0b881df085a028474680370ff2440c00e4019850a062a006c30109ea04cc0df9125030a04c408580bd003e035401740058ee200540f58017002200ac0128301000e05cc027800b09ea00340028091016216d401181010032007c01681bf248202f4017c10f1e1100b600c8015004a003400285b506ea002c6fb81eb060216dc3b880b50afa001c0b9804f058208bc104824b00ca02040aa8ef103be341c3254019802a07ac0128301001a00143b880b500560244003800b00ea) (ReplayFast.packedGroup 3 0x9142ea8027003a020c1a993a4800f009400a8081000203ac180800b0006065c2a384f5001a1b8c1ba81552cd2101c05e822e800300940058003032e06a4112897902e600540038375113e041400080650102027c00440018006065c0128015000e002c44f81a9044a25e40028373058208bc00785810b12000400e809901063ef2007c003032e002c003889f004a00541b982c103520894002800f06a60c8a007c89f06020dcc11781eb0202157c4bc854709ea15541d08267032a010c7de87650f0e0a2404b81350036513a003c015004a002c0018197035207ac4bc8301000a05cc37186fb0e1a001c0068081003a)) (q (ReplayFast.packedGroup 1 0xc040f5800101d6001444f83072636012c37d870d06c609ec053804901010016000801503d60094001819712f20c0400581a9000a151c0038373049e) (ReplayFast.packedGroup 0 0x11c0058003032e151c00a802509ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42087 : (runProg 6 (evenMask 217) (s42087,get4 s42087 0) p42087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h24 h27 h64 h78 h87 h90 h91 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42087 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z983 u87 87) u91 91),(R (R (R Z4909 u27 27) u78 78) u91 91),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u109 Z1930 109),(R Z5490 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2662,(R Z6922 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z187,Z3758,Z187,Z187⟩,⟨(R u23 Z1160 23),Z5047,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5769,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u23 Z2802 23),(R (R Z7172 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4073 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1453 90),(R (R Z5167 u78 78) u102 102),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2300 45),Z6132,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2984,(R Z7381 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4475 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5292,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6715 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3184 u64 64),(R Z7667 u24 24),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3582,Z35,Z35⟩,⟨(R Z1014 u24 24),Z4934,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2017,(R (R Z5671 u27 27) u91 91),Z2017,Z2017⟩,⟨Z2678,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1242,(R Z5071 u78 78),Z1242,Z1242⟩,⟨Z2206,(R Z5792 u102 102),Z2206,Z2206⟩,⟨(R Z2839 u87 87),(R Z7293 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4132 u22 22) u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 Z1516 93),(R Z5184 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3031 107),(R (R Z7410 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z750,(R (R Z4501 u27 27) u91 91),Z750,Z750⟩,⟨(R Z1782 u102 102),(R (R Z5356 u27 27) u91 91),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2527 49),(R Z6775 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3255,(R (R Z7747 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1034,(R (R Z4992 u27 27) u91 91),Z1034,Z1034⟩,⟨Z2049,(R (R Z5689 u27 27) u91 91),Z2049,Z2049⟩,⟨(R u113 Z2725 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3842,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u90 Z1339 90),(R (R Z5096 u22 22) u78 78),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u107 Z2232 107),Z5843,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2876,(R Z7325 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z579,(R Z4184 u78 78),Z579,Z579⟩,⟨Z1560,Z5207,Z1560,Z1560⟩,⟨(R u45 Z2338 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3087,(R Z7502 u24 24),Z3087,Z3087⟩⟩,⟨⟨Z813,Z4568,Z813,Z813⟩,⟨Z1850,Z5387,Z1850,Z1850⟩,⟨Z2574,(R Z6826 u24 24),Z2574,Z2574⟩,⟨Z3351,(R (R Z7817 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1125,Z5019,Z1125,Z1125⟩,⟨(R u8 Z2065 8),(R (R Z5705 u27 27) u91 91),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2764,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3875,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1355 90),(R Z5150 u78 78),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2249 43),(R Z5984 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2942,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z610,Z4246,Z610,Z610⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5255 u27 27) u91 91),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z6560,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3137 109),(R (R Z7566 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z883,(R Z4624 u102 102),Z883,Z883⟩,⟨Z1877,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1877,Z1877⟩,⟨Z2626,(R (R Z6880 u64 64) u128 128),Z2626,Z2626⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z4914 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1953,(R Z5496 u22 22),Z1953,Z1953⟩,⟨Z2666,(R Z6928 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z191,Z3762,Z191,Z191⟩,⟨(R u23 Z1164 23),Z5056,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2169,Z5773,Z2169,Z2169⟩,⟨Z2815,(R Z7179 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z466,Z4086,Z466,Z466⟩,⟨Z1458,(R (R Z5171 u78 78) u102 102),Z1458,Z1458⟩,⟨(R u45 Z2309 45),(R (R Z6166 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2988 90),(R Z7385 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z688,(R (R Z4488 u27 27) u91 91),Z688,Z688⟩,⟨Z1742,Z5300,Z1742,Z1742⟩,⟨(R u113 Z2512 113),(R Z6736 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3206 u128 128),(R Z7675 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3601,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,Z4942,Z1021,Z1021⟩,⟨Z2022,(R (R Z5677 u27 27) u91 91),Z2022,Z2022⟩,⟨(R u49 Z2686 49),Z7007,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3816,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5079 u78 78),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u43 Z2214 43),Z5806,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2846,(R Z7299 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1535,(R Z5189 u78 78),Z1535,Z1535⟩,⟨(R u109 Z2326 109),Z6340,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3047 u91 91),(R Z7431 u24 24),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z755,(R (R Z4506 u27 27) u91 91),Z755,Z755⟩,⟨(R u107 Z1815 107),(R (R Z5360 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R Z6781 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3262 u128 128),(R (R Z7767 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨Z1038,(R (R Z4996 u27 27) u91 91),Z1038,Z1038⟩,⟨(R u8 Z2053 8),(R (R Z5693 u27 27) u91 91),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2736,(R (R Z7056 u16 16) u24 24),Z2736,Z2736⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3855,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R u90 Z1343 90),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2237 107),Z5858,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2885,(R (R Z7335 u16 16) u24 24),Z2885,Z2885⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4205 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u23 Z1581 23),(R Z5215 u22 22),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2361 109),(R Z6464 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3099 u128 128),(R Z7510 u24 24),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z826 u78 78),Z4576,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1859,(R Z5394 u102 102),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z6843,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3378,(R (R Z7831 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3707,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1133,Z5026,Z1133,Z1133⟩,⟨(R u8 Z2069 8),Z5756,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2775,Z7148,Z2775,Z2775⟩⟩,⟨⟨(R u8 Z360 8),Z3879,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1359 90),(R Z5154 u78 78),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2269 107),Z6020,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2952,(R Z7365 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z614,(R (R Z4267 u27 27) u91 91),Z614,Z614⟩,⟨Z1659,(R Z5269 u102 102),Z1659,Z1659⟩,⟨Z2474,(R (R Z6600 u64 64) u128 128),Z2474,Z2474⟩,⟨(R u109 Z3145 109),(R Z7643 u24 24),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4640 u102 102),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1882,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1882,Z1882⟩,⟨Z2643,(R Z6889 u24 24),Z2643,Z2643⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,(R Z4918 u78 78),Z993,Z993⟩,⟨Z1962,(R (R Z5663 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2670,(R (R Z6945 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1168 23),(R Z5063 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2178,Z5779,Z2178,Z2178⟩,⟨Z2821,(R Z7228 u24 24),Z2821,Z2821⟩⟩,⟨⟨(R Z483 u26 26),Z4094,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u93 Z1503 93),(R Z5175 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2313 109),(R Z6240 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2992 90),(R Z7392 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4493 u27 27) u91 91),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1755,Z5307,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3210 u128 128),(R Z7680 u24 24),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1026,Z4950,Z1026,Z1026⟩,⟨Z2032,(R (R (R Z5681 u27 27) u91 91) u102 102),Z2032,Z2032⟩,⟨(R u49 Z2694 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3826,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1254,(R Z5083 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2222 43),(R Z5821 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7305 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4158 u78 78) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5199,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u45 Z2330 45),(R Z6356 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,(R (R Z7460 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z767,(R (R Z4510 u27 27) u91 91),Z767,Z767⟩,⟨(R u107 Z1828 107),(R Z5374 u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6795,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3321,(R (R Z7790 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R (R Z5000 u27 27) u91 91),Z1042,Z1042⟩,⟨Z2057,(R (R Z5697 u27 27) u91 91),Z2057,Z2057⟩,⟨Z2748,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3861,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u90 Z1347 90),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2241 107),Z5865,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2890 u128 128),(R (R Z7341 u16 16) u24 24),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z597,Z4218,Z597,Z597⟩,⟨(R u93 Z1602 93),(R Z5221 u22 22),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6480 u24 24),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3103 u128 128),Z7526,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4589 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,Z5407,Z1866,Z1866⟩,⟨(R u113 Z2603 113),Z6859,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3395,(R (R Z7841 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3713,Z161,Z161⟩,⟨Z1140,(R Z5031 u102 102),Z1140,Z1140⟩,⟨Z2092,Z5760,Z2092,Z2092⟩,⟨(R Z2784 u102 102),(R (R Z7157 u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3883,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1432,(R Z5159 u78 78),Z1432,Z1432⟩,⟨(R u107 Z2273 107),Z6084,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2968 u26 26),(R Z7370 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z618,(R (R (R Z4321 u22 22) u27 27) u91 91),Z618,Z618⟩,⟨Z1672,Z5275,Z1672,Z1672⟩,⟨Z2483,Z6676,Z2483,Z2483⟩,⟨Z3158,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u90 Z923 90),Z4692,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1886,(R Z5474 u22 22),Z1886,Z1886⟩,⟨Z2648,(R (R Z6900 u64 64) u128 128),Z2648,Z2648⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,(R Z4922 u22 22),Z1003,Z1003⟩,⟨Z1967,(R (R Z5667 u27 27) u91 91),Z1967,Z1967⟩,⟨Z2674,(R Z6972 u24 24),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5067 u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2202,Z5787,Z2202,Z2202⟩,⟨(R Z2835 u87 87),(R (R Z7264 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u90 Z495 90),Z4116,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u93 Z1510 93),(R Z5180 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2317 109),(R Z6256 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3011 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4497 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1778 u102 102),(R (R (R Z5315 u22 22) u27 27) u91 91),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2521 113),(R Z6769 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3235 u64 64),(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,(R Z4960 u22 22),Z1030,Z1030⟩,⟨Z2044,(R (R (R Z5685 u27 27) u91 91) u102 102),Z2044,Z2044⟩,⟨(R u113 Z2714 113),Z7024,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3830,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1299 93),(R Z5087 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2226 107),(R Z5835 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2869,(R Z7311 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z556 107),(R Z4168 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5203,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u45 Z2334 45),Z6412,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3076,Z7475,Z3076,Z3076⟩⟩,⟨⟨Z775,(R Z4558 u102 102),Z775,Z775⟩,⟨Z1840,Z5381,Z1840,Z1840⟩,⟨(R u113 Z2555 113),(R Z6819 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3327,Z7797,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),Z5014,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2061,(R (R Z5701 u27 27) u91 91),Z2061,Z2061⟩,⟨(R Z2757 u22 22),(R Z7110 u24 24),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3866,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1351 90),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2245 43),Z5956,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2916,(R Z7356 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z604,Z4226,Z604,Z604⟩,⟨Z1625,(R (R Z5251 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3113 45),Z7552,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4601,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,Z5416,Z1873,Z1873⟩,⟨(R u113 Z2613 113),Z6869,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3417,(R (R Z7848 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z177,Z3733,Z177,Z177⟩,⟨Z1145,(R Z5035 u102 102),Z1145,Z1145⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z5765 u102 102),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2792,(R (R Z7166 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z414 1),(R Z4050 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1437 u26 26) u27 27),(R Z5163 u78 78),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u107 Z2277 107),Z6112,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2978,(R Z7375 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z639 u29 29),(R Z4334 u22 22),(R Z639 u29 29),(R Z639 u29 29)⟩,⟨(R Z1676 u128 128),Z5282,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2503 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R Z3179 u64 64),(R Z7658 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z932,Z4732,Z932,Z932⟩,⟨Z1890,(R (R Z5483 u22 22) u102 102),Z1890,Z1890⟩,⟨Z2652,(R (R Z6916 u64 64) u128 128),Z2652,Z2652⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z984 u87 87) u91 91),(R Z4911 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u109 Z1931 109),(R Z5491 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2663,(R Z6923 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R Z188 u72 72),Z3759,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u23 Z1161 23),Z5049,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5770,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u23 Z2805 23),(R Z7173 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z455,(R (R Z4074 u27 27) u91 91),Z455,Z455⟩,⟨(R u90 Z1454 90),(R (R Z5168 u78 78) u102 102),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2301 45),Z6140,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2985 90),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4476 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5296,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6719 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3189,(R (R (R Z7672 u24 24) u64 64) u128 128),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,Z4935,Z1016,Z1016⟩,⟨Z2018,(R (R Z5674 u27 27) u91 91),Z2018,Z2018⟩,⟨Z2679,Z6995,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1245,(R Z5072 u78 78),Z1245,Z1245⟩,⟨(R u43 Z2210 43),(R Z5794 u102 102),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2840,(R (R Z7295 u16 16) u24 24),Z2840,Z2840⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4141 u27 27) u78 78) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1517 93),(R Z5185 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3033 107),(R Z7424 u24 24),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z751,(R (R Z4503 u27 27) u91 91),Z751,Z751⟩,⟨Z1784,(R (R Z5357 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R Z6776 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3258 u128 128),(R (R Z7758 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1035,(R (R Z4993 u27 27) u91 91),Z1035,Z1035⟩,⟨Z2050,(R (R Z5690 u27 27) u91 91),Z2050,Z2050⟩,⟨(R u113 Z2726 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3843,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u90 Z1340 90),(R (R Z5097 u22 22) u78 78),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2233 107),Z5852,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2878,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z586 u16 16),(R Z4188 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1563 90),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2339 45),(R Z6456 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3092,(R Z7503 u24 24),Z3092,Z3092⟩⟩,⟨⟨Z822,Z4570,Z822,Z822⟩,⟨Z1853,Z5389,Z1853,Z1853⟩,⟨Z2575,(R Z6827 u24 24),Z2575,Z2575⟩,⟨Z3352,Z7819,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3684,Z139,Z139⟩,⟨Z1127,Z5020,Z1127,Z1127⟩,⟨Z2066,(R (R Z5706 u27 27) u91 91),Z2066,Z2066⟩,⟨Z2769,(R (R Z7136 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z352 u87 87),Z3876,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1356 90),(R Z5151 u78 78),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2250 43),Z6002,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2946,(R Z7362 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z611,Z4248,Z611,Z611⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z5256 u27 27) u91 91),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6597 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4628 u102 102),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1878,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1878,Z1878⟩,⟨Z2628,(R (R Z6882 u64 64) u128 128),Z2628,Z2628⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R Z4915 u78 78),Z989,Z989⟩,⟨Z1955,(R Z5498 u22 22),Z1955,Z1955⟩,⟨Z2667,(R Z6929 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R Z192 u72 72),Z3763,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u23 Z1165 23),(R Z5057 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2175,Z5776,Z2175,Z2175⟩,⟨Z2816,(R Z7182 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,⟨Z1459,(R Z5172 u78 78),Z1459,Z1459⟩,⟨(R u45 Z2310 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2989,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4489 u27 27) u91 91),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1748,Z5301,Z1748,Z1748⟩,⟨(R u113 Z2513 113),Z6740,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3207 u128 128),(R (R (R Z7677 u24 24) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1022,Z4946,Z1022,Z1022⟩,⟨Z2026,(R (R Z5678 u27 27) u91 91),Z2026,Z2026⟩,⟨(R u49 Z2687 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3817,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5080 u78 78) u102 102),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u43 Z2216 43),Z5816,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2852,(R Z7300 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z521 43),(R Z4152 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1540 u22 22) u26 26) u29 29),(R Z5190 u78 78),(R (R (R Z1540 u22 22) u26 26) u29 29),(R (R (R Z1540 u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2327 109),(R (R Z6346 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3052,(R (R (R Z7433 u24 24) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z756,(R (R Z4507 u27 27) u91 91),Z756,Z756⟩,⟨(R u107 Z1818 107),(R (R Z5361 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z6788,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3263,(R (R Z7775 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1039,(R (R Z4997 u27 27) u91 91),Z1039,Z1039⟩,⟨Z2054,(R (R Z5694 u27 27) u91 91),Z2054,Z2054⟩,⟨Z2737,(R Z7059 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z3858,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R u90 Z1344 90),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2238 107),Z5859,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2887 u128 128),(R (R Z7337 u16 16) u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4206 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1582,(R Z5218 u22 22),Z1582,Z1582⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6470 u24 24),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3100 u128 128),(R (R (R Z7511 u24 24) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4582,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1862,(R Z5395 u102 102),Z1862,Z1862⟩,⟨(R u49 Z2586 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3392,(R (R Z7836 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3708,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1134,Z5027,Z1134,Z1134⟩,⟨Z2080,Z5757,Z2080,Z2080⟩,⟨Z2778,Z7149,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z366 8),Z3880,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1413,(R Z5155 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2270 107),(R (R Z6026 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2958,(R Z7366 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z615,(R (R Z4268 u27 27) u91 91),Z615,Z615⟩,⟨Z1662,Z5270,Z1662,Z1662⟩,⟨Z2476,(R (R Z6628 u64 64) u128 128),Z2476,Z2476⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7646 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u90 Z920 90),(R Z4644 u102 102),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1883,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1883,Z1883⟩,⟨Z2645,Z6893,Z2645,Z2645⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,(R Z4919 u78 78),Z997,Z997⟩,⟨Z1964,(R (R (R Z5664 u27 27) u91 91) u102 102),Z1964,Z1964⟩,⟨Z2671,(R Z6947 u24 24),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z199 1),Z3769,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u23 Z1169 23) u24 24),(R Z5064 u78 78),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨Z2198,Z5782,Z2198,Z2198⟩,⟨Z2827,(R Z7230 u24 24),Z2827,Z2827⟩⟩,⟨⟨(R Z485 u26 26),Z4100,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u93 Z1506 93),(R Z5176 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2314 109),(R Z6244 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,(R Z7393 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4494 u27 27) u91 91),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1771,Z5309,Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z6764 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3211,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z4951,Z1027,Z1027⟩,⟨Z2038,(R (R (R Z5682 u27 27) u91 91) u102 102),Z2038,Z2038⟩,⟨(R u113 Z2708 113),Z7016,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3827,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5084 u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2223 43),(R Z5822 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4160 u78 78) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1547 93),(R Z5200 u102 102),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2331 45),Z6392,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3073 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z772,(R (R Z4511 u27 27) u91 91),Z772,Z772⟩,⟨(R u107 Z1830 107),Z5377,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z6801,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3322,(R (R Z7793 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z5001 u27 27) u91 91),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u8 Z2058 8),(R (R Z5698 u27 27) u91 91),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2751,(R Z7070 u24 24),Z2751,Z2751⟩⟩,⟨⟨(R u23 Z320 23),Z3862,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u90 Z1348 90),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨(R Z2891 u128 128),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z599,Z4220,Z599,Z599⟩,⟨Z1608,(R (R Z5248 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6482 u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3104 u128 128),(R (R Z7530 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4592 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1867,Z5409,Z1867,Z1867⟩,⟨(R u113 Z2604 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3397,(R (R Z7842 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z165,Z3715,Z165,Z165⟩,⟨Z1142,(R Z5032 u102 102),Z1142,Z1142⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z5761 u102 102),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R Z2786 u102 102),Z7159,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3884,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1433,(R Z5160 u78 78),Z1433,Z1433⟩,⟨(R u107 Z2274 107),(R (R Z6098 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2970 u26 26),(R Z7371 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4322 u22 22) u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1673 u128 128),Z5276,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R Z2484 u128 128),Z6680,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3165,(R Z7652 u24 24),Z3165,Z3165⟩⟩,⟨⟨(R u90 Z924 90),Z4708,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1887,(R Z5476 u22 22),Z1887,Z1887⟩,⟨Z2649,(R Z6905 u24 24),Z2649,Z2649⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,(R (R Z4925 u27 27) u91 91),Z1004,Z1004⟩,⟨Z1968,(R (R Z5668 u27 27) u91 91),Z1968,Z1968⟩,⟨Z2675,(R Z6974 u24 24),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z211 1),Z3793,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5068 u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2203,Z5788,Z2203,Z2203⟩,⟨(R Z2836 u87 87),(R (R Z7271 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u90 Z499 90),Z4120,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u93 Z1513 93),(R Z5181 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2319 109),(R Z6260 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3016 43),(R Z7399 u24 24),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4498 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1779 u102 102),(R (R Z5353 u27 27) u91 91),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2523 49),(R Z6770 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3236 u64 64),(R (R (R Z7687 u24 24) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,(R Z4961 u22 22),Z1031,Z1031⟩,⟨Z2046,(R (R (R Z5686 u27 27) u91 91) u102 102),Z2046,Z2046⟩,⟨(R u113 Z2718 113),Z7025,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3831,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1335 90),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2228 107),(R Z5837 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2870,(R Z7313 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z559 u91 91),(R Z4170 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1554 93),Z5204,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2335 45),Z6420,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3077 u64 64),(R (R Z7478 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z776,(R Z4560 u102 102),Z776,Z776⟩,⟨Z1841,(R Z5382 u102 102),Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R Z6821 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,(R (R Z7807 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3679,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),Z5015,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u8 Z2062 8),(R (R Z5702 u27 27) u91 91),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2759 u22 22),(R Z7112 u24 24),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z348 u72 72),Z3868,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1352 90),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2246 43),Z5960,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2921 113),(R Z7357 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z605,Z4232,Z605,Z605⟩,⟨Z1626,(R (R Z5252 u27 27) u91 91),Z1626,Z1626⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3117 45),(R (R Z7556 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4614,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1874,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1874,Z1874⟩,⟨(R u113 Z2614 113),Z6872,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3420,(R (R Z7850 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z181,Z3735,Z181,Z181⟩,⟨Z1146,Z5039,Z1146,Z1146⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5766 u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2795,Z7167,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z417 1),(R Z4052 u78 78),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u90 Z1450 90),(R Z5164 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2278 107),Z6116,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2979 90),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4336 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1677 u128 128),(R Z5285 u102 102),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2505 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3180 u64 64),(R (R (R Z7659 u24 24) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z936,(R Z4904 u78 78),Z936,Z936⟩,⟨(R u45 Z1892 45),(R (R Z5484 u22 22) u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,(R Z6918 u16 16),Z2659,Z2659⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u87 87),(R Z4912 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1939 u102 102),(R Z5494 u22 22),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2664,(R Z6926 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R Z189 u72 72),Z3760,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u23 Z1162 23),Z5050,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5771,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u23 Z2807 23),(R (R Z7176 u16 16) u24 24),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z459,(R (R Z4075 u27 27) u91 91),Z459,Z459⟩,⟨(R u90 Z1455 90),(R (R Z5169 u78 78) u102 102),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2306 45),Z6152,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2986,(R Z7383 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z677,(R (R Z4480 u27 27) u91 91),Z677,Z677⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5297,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),Z6723,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3201,(R Z7673 u24 24),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3586,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1017,Z4936,Z1017,Z1017⟩,⟨Z2020,(R (R Z5675 u27 27) u91 91),Z2020,Z2020⟩,⟨Z2680,Z6999,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z231 65),Z3813,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u43 Z2212 43),Z5796,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2841,(R Z7297 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z512,(R (R (R Z4142 u27 27) u78 78) u91 91),Z512,Z512⟩,⟨(R u93 Z1518 93),(R Z5186 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2324 109),(R Z6302 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3037 107),(R Z7428 u24 24),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z752,(R (R Z4504 u27 27) u91 91),Z752,Z752⟩,⟨(R u43 Z1789 43),(R (R Z5358 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R Z6777 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3260 u128 128),(R (R Z7762 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1036,(R (R (R Z4994 u27 27) u91 91) u102 102),Z1036,Z1036⟩,⟨Z2051,(R (R Z5691 u27 27) u91 91),Z2051,Z2051⟩,⟨Z2731,(R (R Z7036 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3845,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u90 Z1341 90),(R (R Z5098 u22 22) u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2234 107),Z5855,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2879,(R (R Z7333 u16 16) u24 24),Z2879,Z2879⟩⟩,⟨⟨(R Z587 u16 16),Z4190,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,(R Z5213 u22 22),Z1572,Z1572⟩,⟨(R u109 Z2356 109),(R Z6460 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3093,(R Z7506 u24 24),Z3093,Z3093⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4572,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1856,(R Z5392 u102 102),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3357,(R (R Z7822 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z141,Z141⟩,⟨Z1128,Z5023,Z1128,Z1128⟩,⟨(R u8 Z2067 8),(R (R Z5707 u27 27) u91 91),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2771,(R (R Z7144 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z354 8),Z3877,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1357 90),(R Z5152 u78 78),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2251 43),Z6008,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2947,(R Z7363 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z612,Z4252,Z612,Z612⟩,⟨Z1656,(R (R Z5257 u27 27) u91 91),Z1656,Z1656⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6598 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7604 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4632 u102 102),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1879,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1879,Z1879⟩,⟨Z2633,(R (R Z6883 u64 64) u128 128),Z2633,Z2633⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,(R Z4916 u78 78),Z991,Z991⟩,⟨Z1956,(R Z5503 u22 22),Z1956,Z1956⟩,⟨Z2668,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R Z193 u72 72),Z3764,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u23 Z1166 23),(R (R Z5058 u22 22) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2176,Z5777,Z2176,Z2176⟩,⟨Z2818,(R Z7184 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z477,(R Z4090 u102 102),Z477,Z477⟩,⟨(R Z1464 u91 91),(R Z5173 u78 78),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u45 Z2311 45),(R Z6188 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2990 90),(R Z7388 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4491 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1749,Z5302,Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6741,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3208 u128 128),(R Z7678 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1024,Z4947,Z1024,Z1024⟩,⟨Z2028,(R (R Z5679 u27 27) u91 91),Z2028,Z2028⟩,⟨(R u49 Z2688 49),Z7010,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,Z3818,Z244,Z244⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5081 u78 78),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2217 43),(R Z5818 u102 102),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2861 u64 64),(R Z7302 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4154 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z5192 u78 78),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2328 109),(R (R Z6348 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3056,Z7439,Z3056,Z3056⟩⟩,⟨⟨Z758,(R (R Z4508 u27 27) u91 91),Z758,Z758⟩,⟨(R u107 Z1819 107),(R (R Z5362 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,(R (R Z7781 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1040,(R (R Z4998 u27 27) u91 91),Z1040,Z1040⟩,⟨Z2055,(R (R Z5695 u27 27) u91 91),Z2055,Z2055⟩,⟨Z2745,(R Z7062 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3859,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R u90 Z1345 90),(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2239 107),Z5861,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2888 u128 128),(R (R Z7338 u16 16) u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z592,(R (R Z4207 u27 27) u91 91),Z592,Z592⟩,⟨(R u23 Z1592 23),(R Z5219 u22 22),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6474 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3101 u128 128),Z7517,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z828 u72 72),Z4584,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1863,(R Z5396 u102 102),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3393,Z7838,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3710,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1137,Z5028,Z1137,Z1137⟩,⟨Z2081,Z5758,Z2081,Z2081⟩,⟨(R Z2781 u102 102),(R (R Z7151 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3881,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1430,(R Z5156 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2271 107),(R (R Z6028 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2960,(R Z7368 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z616,Z4280,Z616,Z616⟩,⟨Z1665,Z5271,Z1665,Z1665⟩,⟨Z2479,Z6656,Z2479,Z2479⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7647 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z921,(R Z4648 u102 102),Z921,Z921⟩,⟨Z1884,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1884,Z1884⟩,⟨Z2646,Z6896,Z2646,Z2646⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R Z4920 u78 78),Z998,Z998⟩,⟨Z1965,(R (R Z5665 u27 27) u91 91),Z1965,Z1965⟩,⟨Z2672,Z6949,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z200 1),Z3771,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z5065 u78 78) u102 102),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2199,Z5783,Z2199,Z2199⟩,⟨Z2830,(R Z7233 u24 24),Z2830,Z2830⟩⟩,⟨⟨(R u90 Z488 90),Z4108,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 Z1507 93),(R Z5177 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2315 109),(R (R Z6246 u16 16) u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R Z4495 u27 27) u91 91),Z724,Z724⟩,⟨Z1772,Z5311,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z6765 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3232 u64 64),(R Z7682 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1028,(R (R (R Z4954 u22 22) u27 27) u91 91),Z1028,Z1028⟩,⟨Z2041,(R (R (R Z5683 u27 27) u91 91) u102 102),Z2041,Z2041⟩,⟨(R u113 Z2712 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3828,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5085 u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u43 Z2224 43),(R Z5828 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7308 u16 16) u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4162 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1549 93),Z5201,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2332 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3074 u64 64),Z7468,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z773,(R (R Z4512 u27 27) u91 91),Z773,Z773⟩,⟨Z1833,Z5379,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3323,(R (R Z7795 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3674,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z5012,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u8 Z2059 8),(R (R Z5699 u27 27) u91 91),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2755,(R (R Z7081 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨Z341,Z3863,Z341,Z341⟩,⟨(R u90 Z1349 90),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2243 43),Z5869,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2892 u128 128),(R Z7349 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z602,(R Z4222 u102 102),Z602,Z602⟩,⟨(R u93 Z1614 93),(R (R Z5249 u27 27) u91 91),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6484 u24 24),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3105,(R (R Z7538 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4596,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1869,Z5411,Z1869,Z1869⟩,⟨(R u113 Z2605 113),Z6863,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3399,(R (R Z7845 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z175,Z3716,Z175,Z175⟩,⟨Z1143,(R Z5033 u102 102),Z1143,Z1143⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z5763 u102 102),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2787,Z7160,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3885,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z5161 u78 78),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u107 Z2275 107),(R (R Z6100 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2973,(R Z7372 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4323 u22 22) u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1674 u128 128),Z5279,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R Z2485 u128 128),(R (R Z6686 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3167,(R Z7655 u24 24),Z3167,Z3167⟩⟩,⟨⟨(R u90 Z926 90),Z4716,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1888,(R Z5477 u22 22),Z1888,Z1888⟩,⟨Z2650,Z6910,Z2650,Z2650⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R Z4929 u102 102),Z1005,Z1005⟩,⟨Z1969,(R (R Z5669 u27 27) u91 91),Z1969,Z1969⟩,⟨Z2676,(R Z6976 u24 24),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1238,(R Z5069 u78 78),Z1238,Z1238⟩,⟨Z2204,(R Z5789 u102 102),Z2204,Z2204⟩,⟨(R Z2837 u87 87),(R (R Z7277 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z500,(R Z4124 u78 78),Z500,Z500⟩,⟨(R u93 Z1514 93),(R Z5182 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2320 109),(R Z6264 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3021 u27 27),Z7405,(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4499 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1780 u102 102),(R (R Z5354 u27 27) u91 91),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2525 49),(R Z6771 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3237,(R (R Z7722 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z4963 u22 22),Z1032,Z1032⟩,⟨Z2047,(R (R Z5687 u27 27) u91 91),Z2047,Z2047⟩,⟨(R u113 Z2719 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3832,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u90 Z1336 90),(R (R (R Z5094 u22 22) u78 78) u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2229 107),Z5841,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2872,(R Z7315 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z565,(R Z4172 u78 78),Z565,Z565⟩,⟨(R u90 Z1556 90),Z5205,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2336 45),Z6432,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3078 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z809,Z4562,Z809,Z809⟩,⟨Z1847,Z5384,Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R Z6823 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,(R (R Z7811 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1122,Z5016,Z1122,Z1122⟩,⟨Z2063,(R (R Z5703 u27 27) u91 91),Z2063,Z2063⟩,⟨(R Z2760 u22 22),(R Z7113 u24 24),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3873,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1353 90),(R Z5148 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2247 43),Z5980,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2928 113),(R Z7358 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z608,Z4234,Z608,Z608⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5253 u27 27) u91 91),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2435,Z6548,Z2435,Z2435⟩,⟨(R u45 Z3119 45),(R (R Z7560 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3432,(R (R Z7851 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z182,Z3741,Z182,Z182⟩,⟨Z1147,Z5040,Z1147,Z1147⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5767 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u23 Z2796 23),(R (R Z7169 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z434 65),Z4054,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1451 90),(R (R Z5165 u78 78) u102 102),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2294,Z6120,Z2294,Z2294⟩,⟨(R u90 Z2982 90),(R Z7377 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4473 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5290 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3181 u64 64),(R Z7661 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z960 u27 27),(R Z4905 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u45 Z1898 45),(R (R Z5485 u22 22) u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2660,(R Z6919 u16 16),Z2660,Z2660⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u91 91),(R (R Z4913 u78 78) u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1949,(R Z5495 u22 22),Z1949,Z1949⟩,⟨Z2665,(R Z6927 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R Z190 u72 72),Z3761,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1163 23),Z5055,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2155,Z5772,Z2155,Z2155⟩,⟨Z2808,(R Z7178 u16 16),Z2808,Z2808⟩⟩,⟨⟨Z460,(R (R Z4076 u27 27) u91 91),Z460,Z460⟩,⟨Z1457,(R (R Z5170 u78 78) u102 102),Z1457,Z1457⟩,⟨(R u45 Z2308 45),Z6160,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2987 90),(R Z7384 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z679,(R (R (R Z4484 u27 27) u91 91) u102 102),Z679,Z679⟩,⟨Z1731,Z5299,Z1731,Z1731⟩,⟨(R u113 Z2511 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3205 u128 128),(R Z7674 u24 24),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3598,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1020,(R (R Z4940 u27 27) u91 91),Z1020,Z1020⟩,⟨Z2021,(R (R Z5676 u27 27) u91 91),Z2021,Z2021⟩,⟨(R u49 Z2682 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3814,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1249 u87 87),(R Z5078 u78 78),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2213 43),Z5798,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2843,(R Z7298 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1519,(R Z5187 u78 78),Z1519,Z1519⟩,⟨(R u109 Z2325 109),(R Z6304 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3042 107),(R Z7429 u24 24),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z753,(R (R Z4505 u27 27) u91 91),Z753,Z753⟩,⟨(R u43 Z1801 43),(R (R Z5359 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2530 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3261 u128 128),(R (R Z7765 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3653,Z87,Z87⟩,⟨Z1037,(R (R Z4995 u27 27) u91 91),Z1037,Z1037⟩,⟨Z2052,(R (R Z5692 u27 27) u91 91),Z2052,Z2052⟩,⟨Z2734,(R (R Z7052 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R u90 Z1342 90),(R (R Z5101 u22 22) u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2236 107),Z5857,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2882,(R (R Z7334 u16 16) u24 24),Z2882,Z2882⟩⟩,⟨⟨(R Z588 u16 16),Z4192,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u23 Z1580 23),(R (R Z5214 u22 22) u102 102),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2358 109),(R Z6462 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3098,(R Z7507 u24 24),Z3098,Z3098⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4574,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1858,(R Z5393 u102 102),Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6834,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3375,(R (R Z7829 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3688,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1131,Z5024,Z1131,Z1131⟩,⟨(R u8 Z2068 8),Z5755,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2773,Z7146,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z357 8),Z3878,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1358 90),(R Z5153 u78 78),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2252 43),Z6016,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2949,(R Z7364 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z613,(R (R Z4265 u27 27) u91 91),Z613,Z613⟩,⟨Z1657,Z5268,Z1657,Z1657⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6599 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3143 109),(R (R Z7631 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4636 u102 102),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1880,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1880,Z1880⟩,⟨Z2639,Z6886,Z2639,Z2639⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,(R Z4917 u78 78),Z992,Z992⟩,⟨Z1959,(R Z5507 u22 22),Z1959,Z1959⟩,⟨Z2669,Z6944,Z2669,Z2669⟩⟩,⟨⟨Z194,Z3765,Z194,Z194⟩,⟨(R u23 Z1167 23),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2177,Z5778,Z2177,Z2177⟩,⟨Z2819,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R Z480 u26 26),(R Z4092 u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u93 Z1494 93),(R Z5174 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),(R Z6236 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2991 90),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4492 u27 27) u91 91),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1754,Z5306,Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z6752 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3209,(R Z7679 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z4949,Z1025,Z1025⟩,⟨Z2029,(R (R (R Z5680 u27 27) u91 91) u102 102),Z2029,Z2029⟩,⟨(R u49 Z2693 49),Z7012,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R Z1253 u72 72),(R Z5082 u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2221 43),(R Z5819 u102 102),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7303 u16 16),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4156 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1544 u22 22) u26 26) u29 29),(R (R Z5196 u27 27) u91 91),(R (R (R Z1544 u22 22) u26 26) u29 29),(R (R (R Z1544 u22 22) u26 26) u29 29)⟩,⟨Z2329,Z6352,Z2329,Z2329⟩,⟨Z3061,Z7448,Z3061,Z3061⟩⟩,⟨⟨Z764,(R (R Z4509 u27 27) u91 91),Z764,Z764⟩,⟨(R u107 Z1827 107),Z5373,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z6794 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3319,(R (R Z7786 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3660,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1041,(R (R Z4999 u27 27) u91 91),Z1041,Z1041⟩,⟨(R u8 Z2056 8),(R (R Z5696 u27 27) u91 91),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2746,(R Z7065 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R u8 Z309 8),Z3860,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1346 90),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2240 107),Z5862,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2889,(R (R Z7340 u16 16) u24 24),Z2889,Z2889⟩⟩,⟨⟨Z596,(R (R Z4208 u27 27) u91 91),Z596,Z596⟩,⟨(R u93 Z1601 93),(R Z5220 u22 22),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6476 u24 24),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3102,Z7522,Z3102,Z3102⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4588,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1864,Z5401,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z6857,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3394,(R (R Z7839 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3712,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1138,(R Z5029 u102 102),Z1138,Z1138⟩,⟨Z2083,Z5759,Z2083,Z2083⟩,⟨(R Z2783 u102 102),Z7152,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3882,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1431,(R (R Z5157 u78 78) u102 102),Z1431,Z1431⟩,⟨(R u107 Z2272 107),Z6064,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2963,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z617,Z4292,Z617,Z617⟩,⟨Z1668,Z5274,Z1668,Z1668⟩,⟨(R Z2482 u128 128),(R (R Z6670 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7650 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z922,Z4688,Z922,Z922⟩,⟨Z1885,(R (R Z5473 u22 22) u102 102),Z1885,Z1885⟩,⟨Z2647,Z6898,Z2647,Z2647⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,Z4921,Z999,Z999⟩,⟨Z1966,(R (R Z5666 u27 27) u91 91),Z1966,Z1966⟩,⟨Z2673,(R (R Z6958 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u23 Z1171 23) u24 24),(R Z5066 u78 78),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z2201,Z5786,Z2201,Z2201⟩,⟨Z2834,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z489,Z4114,Z489,Z489⟩,⟨(R u93 Z1509 93),(R Z5179 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2316 109),(R (R Z6248 u16 16) u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3005 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z736,(R (R Z4496 u27 27) u91 91),Z736,Z736⟩,⟨Z1777,Z5312,Z1777,Z1777⟩,⟨(R u113 Z2519 113),(R (R Z6767 u16 16) u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3234 u64 64),(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R Z4957 u22 22),Z1029,Z1029⟩,⟨Z2043,(R (R (R Z5684 u27 27) u91 91) u102 102),Z2043,Z2043⟩,⟨(R u113 Z2713 113),Z7023,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3829,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5086 u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u43 Z2225 43),(R Z5831 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2867,(R Z7310 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z551 107),(R Z4166 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 (R u90 Z1550 90) 93),Z5202,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u45 Z2333 45),(R Z6404 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3075 u64 64),Z7474,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z774,Z4556,Z774,Z774⟩,⟨Z1837,Z5380,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3325,(R (R Z7796 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R Z5013 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2060,(R (R Z5700 u27 27) u91 91),Z2060,Z2060⟩,⟨(R Z2756 u22 22),(R (R Z7094 u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z344,Z3864,Z344,Z344⟩,⟨(R u90 Z1350 90),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u43 Z2244 43),Z5872,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2902 49),(R Z7353 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z603,(R Z4224 u102 102),Z603,Z603⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R (R Z5250 u27 27) u91 91) u102 102),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6488 u24 24),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3108 45),(R (R Z7545 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4600,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1870,Z5414,Z1870,Z1870⟩,⟨(R u113 Z2612 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3412,(R (R Z7847 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z176,Z3719,Z176,Z176⟩,⟨Z1144,(R Z5034 u102 102),Z1144,Z1144⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z5764 u102 102),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2789,(R (R Z7162 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u1 Z411 1),Z3886,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1435 u26 26) u27 27),(R Z5162 u78 78),(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u107 Z2276 107),(R Z6108 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2976 90),(R Z7373 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1675 u128 128),Z5281,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R Z2486 u128 128),(R (R Z6688 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3176,(R Z7657 u24 24),Z3176,Z3176⟩⟩,⟨⟨(R u90 Z927 90),Z4720,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1889,(R Z5478 u22 22),Z1889,Z1889⟩,⟨Z2651,Z6911,Z2651,Z2651⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,Z4933,Z1009,Z1009⟩,⟨Z1996,(R (R Z5670 u27 27) u91 91),Z1996,Z1996⟩,⟨Z2677,(R Z6977 u24 24),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1240,(R Z5070 u78 78),Z1240,Z1240⟩,⟨Z2205,(R Z5791 u102 102),Z2205,Z2205⟩,⟨(R Z2838 u87 87),(R (R Z7291 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4128 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u93 Z1515 93),(R Z5183 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2321 109),(R Z6284 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3028 107),Z7406,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4500 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1781,(R (R (R Z5355 u27 27) u91 91) u102 102),Z1781,Z1781⟩,⟨(R u49 Z2526 49),(R Z6774 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3250,(R (R Z7740 u64 64) u128 128),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1033,(R Z4965 u22 22),Z1033,Z1033⟩,⟨Z2048,(R (R Z5688 u27 27) u91 91),Z2048,Z2048⟩,⟨(R u113 Z2720 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3835,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u90 Z1337 90),(R (R Z5095 u22 22) u78 78),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2230 107),Z5842,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2873,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z573,(R Z4176 u78 78),Z573,Z573⟩,⟨(R u90 Z1558 90),Z5206,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2337 45),Z6440,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3080,(R (R Z7487 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z810,Z4566,Z810,Z810⟩,⟨Z1849,Z5385,Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R Z6824 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,(R (R Z7814 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1124,Z5018,Z1124,Z1124⟩,⟨(R u8 Z2064 8),(R (R Z5704 u27 27) u91 91),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2762,(R Z7115 u24 24),Z2762,Z2762⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3874,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1354 90),(R (R Z5149 u78 78) u102 102),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u43 Z2248 43),(R Z5982 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2934 113),(R Z7360 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z609,Z4240,Z609,Z609⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5254 u27 27) u91 91),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),Z6556,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3134 109),(R (R Z7563 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4620,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,(R (R (R (R Z5446 u22 22) u27 27) u91 91) u102 102),Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3433,(R (R Z7852 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z183,Z3756,Z183,Z183⟩,⟨(R u23 Z1159 23),Z5046,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5768,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u23 Z2797 23),(R (R Z7171 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1452 90),(R (R Z5166 u78 78) u102 102),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2299 45),(R Z6124 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,(R Z7379 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4474 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5291 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3182 u64 64),(R (R (R Z7666 u24 24) u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z972,(R (R Z4906 u22 22) u78 78),Z972,Z972⟩,⟨(R u45 Z1905 45),(R (R Z5487 u22 22) u102 102),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2661,(R (R Z6920 u16 16) u24 24),Z2661,Z2661⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42087 ok42087)
