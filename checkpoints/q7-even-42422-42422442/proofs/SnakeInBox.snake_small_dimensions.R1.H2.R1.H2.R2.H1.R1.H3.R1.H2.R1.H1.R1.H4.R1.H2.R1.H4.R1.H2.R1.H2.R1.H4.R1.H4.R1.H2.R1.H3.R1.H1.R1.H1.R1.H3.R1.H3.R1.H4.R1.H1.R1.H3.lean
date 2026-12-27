import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s29696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 33538124898341) (lf 109964048269376) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192721) (lf 9127264264) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017742) (lf 8707709976285125509168) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268844169) (lf 14227767331) (lf 10268844169) (lf 10268844169)) (node (lf 12953460909) (lf 8855392024062220468288) (lf 12953460909) (lf 12953460909)) (node (lf 1007643) (lf 1062926485121794060) (lf 1007643) (lf 1007643)) (lf 9298276040563618513108)) (node (node (lf 44533509398537) (lf 105562780467216) (lf 44533509398537) (lf 44533509398537)) (node (lf 1581247) (lf 122605076414478) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 1098969579281874982) (lf 1925351) (lf 1925351)) (lf 1148555359906676926)) (node (node (lf 10478020865789331144716) (lf 9150666008041444212760) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1044953874296242312) (lf 1062972120223285308) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175145161) (lf 792723699739787300) (lf 16175145161) (lf 16175145161)) (lf 3522881))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 90671650296583557193433100) (lf 116561923440716) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 134704470204565) (lf 6272532573176966791180) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 129754184122416) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476885643) (lf 17046683683) (lf 11476885643) (lf 11476885643)) (node (lf 16443220133) (lf 8855446071655795523656) (lf 16443220133) (lf 16443220133)) (node (lf 9224371956932425629850) (lf 6936741461720796839950) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 66527500640313)) (node (node (lf 792721505079378060) (lf 9298023783451228373008) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 106115624304816) (lf 129756533358700) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315693637) (lf 1044931881311469616) (lf 7315693637) (lf 7315693637)) (lf 3244301)) (node (node (lf 319523) (lf 927836086473162780) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947140) (lf 15839518828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 11006509092) (lf 15772246187) (lf 15772246187)) (lf 3457359))) (node (node (node (lf 11074084997) (lf 878296495538143256) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 139652204838996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2023635) (lf 6936714439023520940044) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 1071960072789819452) (lf 1990771) (lf 1990771))) (node (node (lf 112709673787531) (lf 1135014321366990912) (lf 112709673787531) (lf 112709673787531)) (node (lf 171531867463704) (lf 1004380791356112904) (lf 171531867463704) (lf 171531867463704)) (node (lf 16980353237) (lf 765699907515662356) (lf 16980353237) (lf 16980353237)) (lf 16980599019)) (node (node (lf 14295441557) (lf 900803493189877784) (lf 14295441557) (lf 14295441557)) (node (lf 125908377215173) (lf 1004396186532397094) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 103364831084604) (lf 7449944167) (lf 7449944167)) (lf 3490077)) (node (node (lf 15369347237) (lf 1135017065582231580) (lf 15369347237) (lf 15369347237)) (node (lf 1062970472097415308) (lf 8781316786604770230280) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639725) (lf 6936768498711723900970) (lf 139104127639725) (lf 139104127639725)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 131954482479132) (lf 13355835527) (lf 13355835527)) (node (lf 4228177935) (lf 8855446056262632734764) (lf 4228177935) (lf 4228177935)) (node (lf 8120901705) (lf 8560081960708442816524) (lf 8120901705) (lf 8120901705)) (node (lf 13724936101522781798484) (lf 134153572876356) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 79174434898054) (lf 7526956208386795044880) (lf 79174434898054) (lf 79174434898054)) (node (lf 68723839311901) (lf 950356287794053132) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890961569) (lf 130851816718356) (lf 123709890961569) (lf 123709890961569)) (lf 139104664527037)) (node (node (lf 88520954929301) (lf 7379472332187444281368) (lf 88520954929301) (lf 88520954929301)) (node (lf 15503777927) (lf 116010288545840) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040712) (lf 1099005863165591656) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244337)) (node (node (lf 127555161342116) (lf 1117024657037197340) (lf 127555161342116) (lf 127555161342116)) (node (lf 44535523155985) (lf 7231862342004387381256) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298226494919463764140) (lf 107763548586026) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195245)))) (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 59927477723179) (lf 123158187999296) (lf 59927477723179) (lf 59927477723179)) (node (lf 696403) (lf 8707709954294892953608) (lf 696403) (lf 696403)) (node (lf 1144046262788341966) (lf 8560172052492199690288) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7379382255801213173892) (lf 15033720928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132504104607917) (lf 8855446067257749012544) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810635) (lf 127552744914956) (lf 1810635) (lf 1810635)) (lf 8523800679)) (node (node (lf 79724190736521) (lf 123154966773776) (lf 79724190736521) (lf 79724190736521)) (node (lf 1581121) (lf 1004396185324437524) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 93469226237994) (lf 1990891) (lf 1990891)) (lf 3252619)) (node (node (lf 10478164998020038557708) (lf 12885426204) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15772262603) (lf 12617244732) (lf 15772262603) (lf 15772262603)) (node (lf 8255283307) (lf 96768029491236) (lf 8255283307) (lf 8255283307)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 138552156323916) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 720657313635139596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488242360368) (lf 882808885621522488) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 15944059559941) (lf 1080971124496269356) (lf 15944059559941) (lf 15944059559941)) (node (lf 16376103076) (lf 8855446073854818779212) (lf 16376103076) (lf 16376103076)) (node (lf 8389402717) (lf 792711605111881742) (lf 8389402717) (lf 8389402717)) (lf 136905641238745)) (node (node (lf 3422724115) (lf 7600977371862391160848) (lf 3422724115) (lf 3422724115)) (node (lf 565315) (lf 950352990869733412) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 11812470832) (lf 6778560549) (lf 6778560549)) (lf 3490065)) (node (node (lf 1368227) (lf 918839882200645660) (lf 1368227) (lf 1368227)) (node (lf 130305886871749) (lf 720652915320127496) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 130852890460196) (lf 68727060930637) (lf 68727060930637)) (lf 3293521))) (node (node (node (lf 13221601413) (lf 1144021517937393688) (lf 13221601413) (lf 13221601413)) (node (lf 4228259879) (lf 139653010145376) (lf 4228259879) (lf 4228259879)) (node (lf 1826967) (lf 8707601870102859120652) (lf 1826967) (lf 1826967)) (node (lf 16846332147) (lf 127555966140476) (lf 16846332147) (lf 16846332147))) (node (node (lf 112711552868493) (lf 1144024269602144328) (lf 112711552868493) (lf 112711552868493)) (node (lf 16845873323) (lf 1004399483054063624) (lf 16845873323) (lf 16845873323)) (node (lf 794719) (lf 87970862989332) (lf 794719) (lf 794719)) (lf 2089211)) (node (node (lf 1677910023) (lf 1143997876691763224) (lf 1677910023) (lf 1677910023)) (node (lf 8412670172896167502018) (lf 14966636582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 1098981673909780540) (lf 16577798375) (lf 16577798375)) (lf 3227941)) (node (node (lf 15503515783) (lf 1080976068271767580) (lf 15503515783) (lf 15503515783)) (node (lf 100949364644900102929465358) (lf 792721504474628104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 8781442906086034505770) (lf 132507057823917) (lf 132507057823917)) (lf 3539297))) (node (node (node (lf 9739988966106397196292) (lf 11543085091) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450033) (lf 7600959383852160712768) (lf 1450033) (lf 1450033)) (node (lf 16711885013) (lf 9395650572) (lf 16711885013) (lf 16711885013)) (node (lf 139104664576213) (lf 1071986461069115472) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113259362508934) (lf 9663905808) (lf 113259362508934) (lf 113259362508934)) (node (lf 1581245) (lf 116007872626700) (lf 1581245) (lf 1581245)) (node (lf 123709958095008) (lf 846766900637040676) (lf 123709958095008) (lf 123709958095008)) (lf 1139548160517701820)) (node (node (lf 972865490711134356) (lf 8855211858086892765208) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 57729259970569) (lf 1062965522348212272) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 1099009161700474990) (lf 136905372803303) (lf 136905372803303)) (lf 3326259)) (node (node (lf 127555161325704) (lf 1144050653250650140) (lf 127555161325704) (lf 127555161325704)) (node (lf 62128917192783) (lf 6936741458422261956616) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 11409162282) (lf 8523751535) (lf 8523751535)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 139650862661696) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728659) (lf 8707745983091911983112) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 1062946276331094064) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2885804043) (lf 16107044931) (lf 2885804043) (lf 2885804043)) (node (lf 16174686353) (lf 9372026958916594040896) (lf 16174686353) (lf 16174686353)) (node (lf 2056415) (lf 134149814779916) (lf 2056415) (lf 2056415)) (lf 2040055)) (node (node (lf 97316511015049) (lf 139647641436176) (lf 97316511015049) (lf 97316511015049)) (node (lf 1441187619047702584) (lf 122606687879206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 1044928582776586282) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 123708011454609) (lf 14227767324) (lf 123708011454609) (lf 123708011454609)) (node (lf 8634004080183119200394) (lf 129757338239056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 846766895268331556) (lf 16040960235) (lf 16040960235)) (lf 3457353))) (node (node (node (lf 4630585349) (lf 878307490117713936) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 131955220676686) (lf 130304007577765) (lf 130304007577765)) (node (lf 974919) (lf 792721504743063564) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 655416) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 42334217805837) (lf 918841539252813888) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819161239) (lf 8855446074954330406990) (lf 12819161239) (lf 12819161239)) (node (lf 6241820701) (lf 8560136005003482988558) (lf 6241820701) (lf 6241820701)) (lf 1121531563521933528)) (node (node (lf 1220629) (lf 8265069165716397735952) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 950362886474530852) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 127554087092274) (lf 15638241445) (lf 15638241445)) (lf 3326229)) (node (node (lf 1315106069726666786) (lf 1080969471201902620) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 121509793800333) (lf 630578719991365640) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630988) (lf 792724799251415078) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 109964249595932) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449600049) (lf 138555109113976) (lf 7449600049) (lf 7449600049)) (node (lf 9076798002143725928598) (lf 6936741460621285212172) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159701) (lf 134153036005436) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7527046280383705464964) (lf 1135019269370642508) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 137451705696426) (lf 14966390792) (lf 137451705696426) (lf 137451705696426)) (node (lf 1827023) (lf 10738630676) (lf 1827023) (lf 1827023)) (lf 68727329366077)) (node (node (lf 1237139) (lf 112160387203096) (lf 1237139) (lf 1237139)) (node (lf 8412670172895966150788) (lf 1062965521945559082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 1062957274937262148) (lf 16040911015) (lf 16040911015)) (lf 3162407)) (node (node (lf 11879637129) (lf 1008919572671741980) (lf 11879637129) (lf 11879637129)) (node (lf 1071978770998051014) (lf 882793497022201864) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104127590605) (lf 7231970447087142141994) (lf 139104127590605) (lf 139104127590605)) (lf 3309923))) (node (node (node (lf 9740205143287027277828) (lf 12886237248) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4362477585) (lf 7600977398250670227520) (lf 4362477585) (lf 4362477585)) (node (lf 15101272217) (lf 8560136003903971360780) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028053) (lf 8781713156148537688168) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854093) (lf 918813493921284112) (lf 26939175854093) (lf 26939175854093)) (node (lf 2072765) (lf 1071979316256817164) (lf 2072765) (lf 2072765)) (node (lf 942183) (lf 1062939682751217700) (lf 942183) (lf 942183)) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 7527136356769936703512) (lf 1269787) (lf 1269787)) (node (lf 110514274869385) (lf 14966718512) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 6494019616045590200356) (lf 15638257865) (lf 15638257865)) (lf 3326265)) (node (node (lf 15772000427) (lf 112161729380396) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418185) (lf 8707628889501600137224) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735119) (lf 130853293113386) (lf 8523735119) (lf 8523735119)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 131954818023496) (lf 33538124849165) (lf 33538124849165)) (node (lf 102762089264516544363790356) (lf 127552476479496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 8781695110963702595632) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13624254603) (lf 16643981379) (lf 13624254603) (lf 13624254603)) (node (lf 168232929878050) (lf 8855355999663247949896) (lf 168232929878050) (lf 168232929878050)) (node (lf 1728667) (lf 87970460336142) (lf 1728667) (lf 1728667)) (lf 2089207)) (node (node (lf 97317584773261) (lf 7379562399781945344016) (lf 97317584773261) (lf 97317584773261)) (node (lf 106115691421873) (lf 116011094507580) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852597349) (lf 96767761072176) (lf 7852597349) (lf 7852597349)) (lf 3227913)) (node (node (lf 123158188531856) (lf 16912449564) (lf 123158188531856) (lf 123158188531856)) (node (lf 59928820162629) (lf 1062977070374420584) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 103365099356196) (lf 16846282987) (lf 16846282987)) (lf 3490125))) (node (node (node (lf 4630683653) (lf 10200834072) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 123159530176596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777863) (lf 1062937482385784844) (lf 1777863) (lf 1777863)) (node (lf 1085498367919587504) (lf 8707746011679214305340) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 81000834017453136398098442) (lf 1080969474624847936) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16510337174) (lf 9372081013107238862932) (lf 16510337174) (lf 16510337174)) (node (lf 15101305045) (lf 1071934784022380558) (lf 15101305045) (lf 15101305045)) (lf 8523849851)) (node (node (lf 117108257235091) (lf 9372026932528314974224) (lf 117108257235091) (lf 117108257235091)) (node (lf 97926681115943859833552900) (lf 1062965521542905892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 127554087092280) (lf 16443547845) (lf 16443547845)) (lf 3375389)) (node (node (lf 11611185285) (lf 918844280247222300) (lf 11611185285) (lf 11611185285)) (node (lf 990904631520952460) (lf 6936615357632695353352) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091627) (lf 8560136018197622521894) (lf 139104396091627) (lf 139104396091627)) (lf 3391835))) (node (node (node (lf 9597689991) (lf 116561319460892) (lf 9597689991) (lf 9597689991)) (node (lf 7449436199) (lf 8855364991469339918380) (lf 7449436199) (lf 7449436199)) (node (lf 5973385241) (lf 93467883945996) (lf 5973385241) (lf 5973385241)) (node (lf 68727329300565) (lf 1062957271447371844) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1171471) (lf 1117015865977405536) (lf 1171471) (lf 1171471)) (node (lf 137451705548954) (lf 950349690724188172) (lf 137451705548954) (lf 137451705548954)) (node (lf 12986944728738600517712) (lf 103364025614356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050138345532)) (node (node (lf 10330428896601853558792) (lf 131951596797976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15503794375) (lf 14966669354) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 130852622024784) (lf 1908841) (lf 1908841)) (lf 3162411)) (node (node (lf 15637815461) (lf 1135023662652096540) (lf 15637815461) (lf 15637815461)) (node (lf 8781650092016033906830) (lf 10738532360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167116) (lf 9002857878166480322602) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3228009))) (node (node (node (lf 110511187370119) (lf 13691543628) (lf 110511187370119) (lf 110511187370119)) (node (lf 62126769446957) (lf 8265069192104676802624) (lf 62126769446957) (lf 62126769446957)) (node (lf 1007709) (lf 882782498147827724) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 130857722298476) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44533509398543) (lf 1116971880478375952) (lf 44533509398543) (lf 44533509398543)) (node (lf 139101174472877) (lf 1004393985898496014) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925349) (lf 91270202982438) (lf 1925349) (lf 1925349)) (lf 140204578824383)) (node (node (lf 15944730714125) (lf 9298023787849274884120) (lf 15944730714125) (lf 15944730714125)) (node (lf 972888033719779464) (lf 1004410481660166204) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712016101) (lf 8707628904894762926116) (lf 16712016101) (lf 16712016101)) (lf 3375425)) (node (node (lf 26941055131685) (lf 131952938975276) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418129) (lf 792708306576998408) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058063) (lf 11811618864) (lf 132507192058063) (lf 132507192058063)) (lf 3309941))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 112163071557696) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 7231970428395444469768) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788374758) (lf 8781496952580097933360) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 110511187435657) (lf 14228414548) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 9150539929242110165056) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608356753915930) (lf 1071933684510752780) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2023543)) (node (node (lf 10035389090457605750796) (lf 109960827043856) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 17114341567) (lf 1004406080526581774) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 11141382182) (lf 1990887) (lf 1990887)) (lf 1148553160883421374)) (node (node (lf 10478164980977407000588) (lf 9298275989428408090648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 1071979319478042684) (lf 1663051) (lf 1663051)) (node (lf 16712016073) (lf 8560081973902582349860) (lf 16712016073) (lf 16712016073)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 123158993305676) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406084) (lf 6936615359831718608908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992464) (lf 130853695766576) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624500363) (lf 17046986878) (lf 13624500363) (lf 13624500363)) (node (lf 16443220117) (lf 9372081006510169096264) (lf 16443220117) (lf 16443220117)) (node (lf 1810525) (lf 765690007347609614) (lf 1810525) (lf 1810525)) (lf 13872496543863466164312)) (node (node (lf 792721505079378056) (lf 7527172381168909221904) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 106115624304800) (lf 129757338665068) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315693605) (lf 1062946279820984368) (lf 7315693605) (lf 7315693605)) (lf 3293453)) (node (node (lf 352291) (lf 1008900880973791260) (lf 352291) (lf 352291)) (node (lf 100344237589254090412032012) (lf 15973736558) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 8707908128071660404772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490127))) (node (node (node (lf 13221568645) (lf 900827138058944536) (lf 13221568645) (lf 13221568645)) (node (lf 3288686631) (lf 131956428636256) (lf 3288686631) (lf 3288686631)) (node (lf 1728663) (lf 7231862344203410636812) (lf 1728663) (lf 1728663)) (node (lf 8255348851) (lf 12617121852) (lf 8255348851) (lf 8255348851))) (node (node (lf 112711552835723) (lf 918844288233209928) (lf 112711552835723) (lf 112711552835723)) (node (lf 1405189058732695576) (lf 122606285029384) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 16980353229) (lf 792721505279934484) (lf 16980353229) (lf 16980353229)) (lf 2072827)) (node (node (lf 14295408773) (lf 918817891967795224) (lf 14295408773) (lf 14295408773)) (node (lf 117111478853765) (lf 1004399485067329574) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 1044938478381236284) (lf 7047274535) (lf 7047274535)) (lf 3522845)) (node (node (lf 1324114368157466630) (lf 1144024264971190300) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1695823) (lf 738678308946083848) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 792726998274670634) (lf 130307900154029) (lf 130307900154029)) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 136352529055772) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600039) (lf 9150666019036560490540) (lf 7449600039) (lf 7449600039)) (node (lf 8120901657) (lf 8707655913298387664908) (lf 8120901657) (lf 8120901657)) (node (lf 13724936103172250566740) (lf 1062977062656868432) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 927820697673220230) (lf 9150269686876188377104) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 68723570745373) (lf 1004399483322499084) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709958095064) (lf 747687708834709540) (lf 123709958095064) (lf 123709958095064)) (lf 1139548161054703836)) (node (node (lf 88520954912905) (lf 7527046284777389129752) (lf 88520954912905) (lf 88520954912905)) (node (lf 1646665) (lf 122607358312496) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 15570567272) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309873)) (node (node (lf 1044931881714614408) (lf 1135039055815114780) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 53331750412361) (lf 8707601867903835865096) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007367613317292) (lf 1044928579018293290) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 131954281152576) (lf 59926403964941) (lf 59926403964941)) (node (lf 1745107) (lf 8781496930589865377800) (lf 1745107) (lf 1745107)) (node (lf 1144045712696983758) (lf 8707746005082144538672) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1138699) (lf 15033983072) (lf 1138699) (lf 1138699)) (node (lf 132503030833297) (lf 9298167925027583557696) (lf 132503030833297) (lf 132503030833297)) (node (lf 2056413) (lf 9003074034455920082956) (lf 2056413) (lf 2056413)) (lf 16712130803)) (node (node (lf 88520417992845) (lf 131951059927056) (lf 88520417992845) (lf 88520417992845)) (node (lf 35738356260921) (lf 1004399483859370004) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925315) (lf 846770199171924010) (lf 1925315) (lf 1925315)) (lf 3318163)) (node (node (lf 106113677861009) (lf 13422362652) (lf 106113677861009) (lf 106113677861009)) (node (lf 13758980235) (lf 14966816828) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 846766893926121508) (lf 7315742795) (lf 7315742795)) (lf 3293509))) (node (node (node (lf 872488965) (lf 107212047613968) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 139651667968076) (lf 130303739125925) (lf 130303739125925)) (node (lf 729159) (lf 8781316788803793485836) (lf 729159) (lf 729159)) (node (lf 13577312604388730732592) (lf 1062952873400696888) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 24740957921293) (lf 1135014320024813612) (lf 24740957921293) (lf 24740957921293)) (node (lf 16376103060) (lf 9298167931624653324364) (lf 16376103060) (lf 16376103060)) (node (lf 6510321693) (lf 96766553096206) (lf 6510321693) (lf 6510321693)) (lf 1121531563521933528)) (node (node (lf 3422773267) (lf 8265060158517142978576) (lf 3422773267) (lf 3422773267)) (node (lf 1614019) (lf 1004396186398179364) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 10737877042) (lf 15906709733) (lf 15906709733)) (lf 3522833)) (node (node (lf 1400995) (lf 927847081589604380) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 6493884492663606050824) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 134151425392676) (lf 68727060930605) (lf 68727060930605)) (lf 3375445))) (node (node (node (lf 11074183301) (lf 1335324) (lf 11074183301) (lf 11074183301)) (node (lf 3288653839) (lf 136355548954736) (lf 3288653839) (lf 3288653839)) (node (lf 2023623) (lf 90169349013516) (lf 2023623) (lf 2023623)) (node (lf 1126035163149394130) (lf 8781713131959281877052) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 112711552835717) (lf 927853686511222860) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819194011) (lf 1004406080123928584) (lf 12819194011) (lf 12819194011)) (node (lf 778319) (lf 1044923084413141012) (lf 778319) (lf 778319)) (lf 2056435)) (node (node (lf 10268893331) (lf 94568200896536) (lf 10268893331) (lf 10268893331)) (node (lf 7822338331541218279556) (lf 1004399485335765034) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 12617777212) (lf 15638257863) (lf 15638257863)) (lf 3260709)) (node (node (lf 11879637157) (lf 1117004865827602460) (lf 11879637157) (lf 11879637157)) (node (lf 100949364644900102929432590) (lf 87970057437192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 96768432144426) (lf 139104396091597) (lf 139104396091597)) (lf 3162467))) (node (node (node (lf 9740205138888510980100) (lf 11544059948) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362477613) (lf 8265042170506912530496) (lf 4362477613) (lf 4362477613)) (node (lf 14564368537) (lf 9395699724) (lf 14564368537) (lf 14564368537)) (node (lf 16980549875) (lf 15838576720) (lf 16980549875) (lf 16980549875))) (node (node (lf 113259295359110) (lf 774698303697944592) (lf 113259295359110) (lf 113259295359110)) (node (lf 12953559213) (lf 122604942393356) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062240) (lf 882795697656070180) (lf 123709958062240) (lf 123709958062240)) (lf 9335178535360133824700)) (node (node (lf 972861642219094152) (lf 9150359763266782461976) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729796874249) (lf 1062972119417978928) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 15973220462) (lf 132506789404873) (lf 132506789404873)) (lf 3178809)) (node (node (lf 1400875) (lf 1144052852273938460) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 7231889363602151653384) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 8707908131370195288106) (lf 7584211023) (lf 7584211023)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 112163608428616) (lf 33538393350157) (lf 33538393350157)) (node (lf 1744981) (lf 107761266884616) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 1071953475720052784) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9597722763) (lf 16107724912) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607889) (lf 9298276011418640646208) (lf 132504104607889) (lf 132504104607889)) (node (lf 1826971) (lf 765699907113009166) (lf 1826971) (lf 1826971)) (lf 17114783987)) (node (node (lf 97317584773263) (lf 7600833256674315042832) (lf 97317584773263) (lf 97317584773263)) (node (lf 1441187619047702576) (lf 122606956314666) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 1062942981286101034) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 105563922038928) (lf 15033171996) (lf 105563922038928) (lf 105563922038928)) (node (lf 1679437) (lf 130849266360400) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 8560136017098110894116) (lf 16846266603) (lf 16846266603)) (lf 3375437))) (node (node (node (lf 2483134469) (lf 900827137522073616) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 136353267253326) (lf 130304007577741) (lf 130304007577741)) (node (lf 974871) (lf 846764700271607820) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 15838576696) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 80999653353768227677749252) (lf 954870336271843392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16577454247) (lf 9372081009808703979598) (lf 16577454247) (lf 16577454247)) (node (lf 8389369933) (lf 103363622961166) (lf 8389369933) (lf 8389369933)) (lf 136905708339416)) (node (node (lf 46731190542357) (lf 8855364976076177129488) (lf 46731190542357) (lf 46731190542357)) (node (lf 46734412161093) (lf 1004406082002976804) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1310770) (lf 16443613413) (lf 16443613413)) (lf 3408153)) (node (node (lf 10773348923200854310916) (lf 1116998268757737500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886822541) (lf 8707493781512778776584) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 96768163708966) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490133))) (node (node (node (lf 1105927) (lf 112161125400604) (lf 1105927) (lf 1105927)) (node (lf 7449485327) (lf 139654620758136) (lf 7449485327) (lf 7449485327)) (node (lf 6510288981) (lf 765688907835981836) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 107764890763326) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 918828891648401546) (lf 1144026468625399884) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 137451705696410) (lf 1004380791624548364) (lf 137451705696410) (lf 137451705696410)) (node (lf 2089183) (lf 6936714443421567451156) (lf 2089183) (lf 2089183)) (lf 14020088513050675347548)) (node (node (lf 1237127) (lf 113259898847256) (lf 1237127) (lf 1237127)) (node (lf 1630279) (lf 1071979318270083114) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 13154648132) (lf 16577781927) (lf 16577781927)) (lf 3227943)) (node (node (lf 15637815463) (lf 1080977167783411740) (lf 15637815463) (lf 15637815463)) (node (lf 999912930287337614) (lf 1044923083607834632) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127590573) (lf 846770193803214890) (lf 139104127590573) (lf 139104127590573)) (lf 3342691))) (node (node (node (lf 9731907719) (lf 13087801408) (lf 9731907719) (lf 9731907719)) (node (lf 7583834161) (lf 8265060184905422045248) (lf 7583834161) (lf 7583834161)) (node (lf 16711885001) (lf 8707709956493916209164) (lf 16711885001) (lf 16711885001)) (node (lf 16980582645) (lf 129757942218856) (lf 16980582645) (lf 16980582645))) (node (node (lf 44531361898509) (lf 927820693310242832) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091053) (lf 14161117196) (lf 16980091053) (lf 16980091053)) (node (lf 942187) (lf 11007164452) (lf 942187) (lf 942187)) (lf 14093884496544902398014)) (node (node (lf 1946378259) (lf 7600923333064909127704) (lf 1946378259) (lf 1946378259)) (node (lf 128107668906181) (lf 1826866) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 6936741473815424745508) (lf 136905372803301) (lf 136905372803301)) (lf 3244349)) (node (node (lf 15771984011) (lf 113261241024556) (lf 15771984011) (lf 15771984011)) (node (lf 44535388905489) (lf 93467615510536) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735787) (lf 134151828045866) (lf 140203907735787) (lf 140203907735787)) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 136352864600136) (lf 59927477723173) (lf 59927477723173)) (node (lf 102762974726248130400632852) (lf 134149546344456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 127555160834096) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403045515) (lf 16644595832) (lf 10403045515) (lf 10403045515)) (node (lf 1378164161560985618) (lf 8855365006862502707272) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 2056395) (lf 1062937482520002574) (lf 2056395) (lf 2056395)) (lf 2023655)) (node (node (lf 97317584773257) (lf 7527136352371890192400) (lf 97317584773257) (lf 97317584773257)) (node (lf 106115691323553) (lf 122608164274236) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258181) (lf 96767761121328) (lf 7047258181) (lf 7047258181)) (lf 3293449)) (node (node (lf 1008911880453030032) (lf 17046683676) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535388872717) (lf 15571083368) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 107763145932836) (lf 16040943819) (lf 16040943819)) (lf 3359055))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 131955623329876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2023641) (lf 10738565132) (lf 2023641) (lf 2023641)) (node (lf 132507124990128) (lf 107764756545596) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81000834017453136196747268) (lf 1080969471201927232) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16510140566) (lf 9298240000213807661152) (lf 16510140566) (lf 16510140566)) (node (lf 15101305037) (lf 9530114062) (lf 15101305037) (lf 15101305037)) (lf 8523833451)) (node (node (lf 14295408787) (lf 10200776728) (lf 14295408787) (lf 14295408787)) (node (lf 117111747322053) (lf 1062972118612672548) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 129753110380600) (lf 16443547813) (lf 16443547813)) (lf 3391773)) (node (node (lf 1351813) (lf 927851479636181020) (lf 1351813) (lf 1351813)) (node (lf 1062962225558880396) (lf 639585919246123016) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873101) (lf 8781496947082539794470) (lf 132507057873101) (lf 132507057873101)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 123156241842204) (lf 13355786375) (lf 13355786375)) (node (lf 4228210703) (lf 9371873825534146887724) (lf 4228210703) (lf 4228210703)) (node (lf 6510288969) (lf 6936768482219049484300) (lf 6510288969) (lf 6510288969)) (node (lf 13724936103172250681444) (lf 13153992772) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 1135030264486920288) (lf 5301739535) (lf 5301739535)) (node (lf 1548349) (lf 1004392886252634124) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 107762072190996) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088509751603462204)) (node (node (lf 10330573011789929414664) (lf 136349643374616) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13490512007) (lf 950362887279837232) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642341) (lf 134151156957264) (lf 66528037642341) (lf 66528037642341)) (lf 3391789)) (node (node (lf 15637717129) (lf 1144030862041055260) (lf 15637717129) (lf 15637717129)) (node (lf 44535523156041) (lf 6272631650169745866760) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167084) (lf 103365502009386) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309929))) (node (node (node (lf 13490004103) (lf 13691805772) (lf 13490004103) (lf 13490004103)) (node (lf 62125695672337) (lf 8855365002464456196160) (lf 62125695672337) (lf 62125695672337)) (node (lf 761883) (lf 8707745985290935238668) (lf 761883) (lf 761883)) (node (lf 16980549861) (lf 134156257230956) (lf 16980549861) (lf 16980549861))) (node (node (lf 26939175837705) (lf 1134986279256293392) (lf 26939175837705) (lf 26939175837705)) (node (lf 16980091053) (lf 1004396184921784334) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 846768000148668454) (lf 1990885) (lf 1990885)) (lf 140204310388927)) (node (node (lf 33537051025429) (lf 9371810764144247308312) (lf 33537051025429) (lf 33537051025429)) (node (lf 1044945627757707400) (lf 116011093852220) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 93469494558756) (lf 15638241481) (lf 15638241481)) (lf 3408193)) (node (node (lf 33538393350187) (lf 136350985551916) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192777) (lf 8560081958509419560968) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 7231970450385677025328) (lf 140203907735759) (lf 140203907735759)) (lf 3342709))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 59926403964965) (lf 113262583201856) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553901350691461298487312) (lf 846751502105542664) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1080995317913796814) (lf 103365904662576) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13490069641) (lf 14227767363) (lf 13490069641) (lf 13490069641)) (node (lf 16174686381) (lf 9298113881832055013440) (lf 16174686381) (lf 16174686381)) (node (lf 1827037) (lf 9395896332) (lf 1827037) (lf 1827037)) (lf 8523817079)) (node (node (lf 10035389090457605750792) (lf 112159850332176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 17114341567) (lf 1071979316391034894) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 792727003643379754) (lf 1892547) (lf 1892547)) (lf 3162371)) (node (node (lf 10478164998020038606868) (lf 9372062965723380514840) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5302231115) (lf 12617146428) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 8707655926492527198244) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178821))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 131955086458956) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117540287063797563540) (lf 639588118269378572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992432) (lf 134152230699056) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (node (lf 16443023509) (lf 8265069198701746569292) (lf 16443023509) (lf 16443023509)) (node (lf 6510321749) (lf 93468018163726) (lf 6510321749) (lf 6510321749)) (lf 13872496543863466033208)) (node (node (lf 792721505079361672) (lf 8265042144118633463824) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 869299194305052832) (lf 1728672) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852564549) (lf 1071953479075741744) (lf 7852564549) (lf 7852564549)) (lf 3326221)) (node (node (lf 417827) (lf 1080958476085461020) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947084) (lf 16376389748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 127554355527716) (lf 1941613) (lf 1941613)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 1080971123154092056) (lf 10000375941) (lf 10000375941)) (node (lf 3288686607) (lf 136354475212896) (lf 3288686607) (lf 3288686607)) (node (lf 1827015) (lf 738667310071709708) (lf 1827015) (lf 1827015)) (node (lf 7852679219) (lf 8707908141265799938108) (lf 7852679219) (lf 7852679219))) (node (node (lf 95117487743109) (lf 927851487487967304) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819341483) (lf 1004393985495842824) (lf 12819341483) (lf 12819341483)) (node (lf 1135030266232471756) (lf 846764700808478740) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17114816755)) (node (node (lf 954846693886673028) (lf 927825091356753944) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377247941) (lf 1004406082137194534) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 1062952876890751036) (lf 7449927719) (lf 7449927719)) (lf 3178789)) (node (node (lf 1368199) (lf 927853678659469340) (lf 1368199) (lf 1368199)) (node (lf 61028331806735) (lf 747685508200841224) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091621) (lf 8560081977201117233194) (lf 139104396091621) (lf 139104396091621)) (lf 3490145))) (node (node (node (lf 1122313) (lf 138551552344092) (lf 1122313) (lf 1122313)) (node (lf 7449403407) (lf 9298239971626505338924) (lf 7449403407) (lf 7449403407)) (node (lf 15101272277) (lf 8781442889593360089100) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028083) (lf 1071984262045827152) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 927820697673220230) (lf 9297843639466133225488) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1423172670715166748) (lf 950362884863918092) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1013431976714764448) (lf 765702107344224292) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548161054703804)) (node (node (lf 720660063086346376) (lf 7822194189957278826520) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 57729796874309) (lf 1044951123838697520) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044872) (lf 1071986464424575084) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3162419)) (node (node (lf 127554490237064) (lf 1144046255204073500) (lf 127554490237064) (lf 127554490237064)) (node (lf 62127843434569) (lf 6936723444023752441864) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 1062942977796210730) (lf 1957999) (lf 1957999)) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 136352327729216) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728707) (lf 103363220307976) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 107763951239216) (lf 1974385) (lf 1974385))) (node (node (lf 1006739467) (lf 16107044899) (lf 1006739467) (lf 1006739467)) (node (lf 12953460881) (lf 9150666030031676768320) (lf 12953460881) (lf 12953460881)) (node (lf 1810587) (lf 129751768203276) (lf 1810587) (lf 1810587)) (lf 17114800375)) (node (node (lf 97316511015053) (lf 136349106503696) (lf 97316511015053) (lf 97316511015053)) (node (lf 35738356228145) (lf 1062972117538930708) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925283) (lf 882798996190953514) (lf 1925283) (lf 1925283)) (lf 3326211)) (node (node (lf 123705863905425) (lf 13690830876) (lf 123705863905425) (lf 123705863905425)) (node (lf 15772278987) (lf 14966833214) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 11006312484) (lf 7315742763) (lf 7315742763)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 13087408144) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 116562057658446) (lf 130303739125901) (lf 130303739125901)) (node (lf 974937) (lf 738678309214519308) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 12616958008) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42333143965709) (lf 900827140743299136) (lf 42333143965709) (lf 42333143965709)) (node (lf 16375906452) (lf 8855392031758801862734) (lf 16375906452) (lf 16375906452)) (node (lf 6241820749) (lf 7231970431693979353102) (lf 6241820749) (lf 6241820749)) (lf 136905708437736)) (node (node (lf 10403094675) (lf 8855355968876922372112) (lf 10403094675) (lf 10403094675)) (node (lf 1630403) (lf 950356289404665892) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 103364830920754) (lf 16443580645) (lf 16443580645)) (lf 3178773)) (node (node (lf 1351717) (lf 954868679756480540) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 6936606350433440595976) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 6936741474914936373286) (lf 62129722466349) (lf 62129722466349)) (lf 3391829))) (node (node (node (lf 13221666949) (lf 1597468) (lf 13221666949) (lf 13221666949)) (node (lf 7449485351) (lf 138554572243056) (lf 7449485351) (lf 7449485351)) (node (lf 1630359) (lf 6936723446222775697420) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 129754989428796) (lf 2007157) (lf 2007157))) (node (node (lf 774698310208405636) (lf 1008918479804039244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16845889707) (lf 1062972116733624328) (lf 16845889707) (lf 16845889707)) (node (lf 1040479) (lf 1062937482922655764) (lf 1040479) (lf 1040479)) (lf 2056427)) (node (node (lf 10268893319) (lf 105563317338136) (lf 10268893319) (lf 10268893319)) (node (lf 8412634141899923931268) (lf 1004406082405629994) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 12751994942) (lf 15638257831) (lf 15638257831)) (lf 3309861)) (node (node (lf 11208532105) (lf 1135019264605519900) (lf 11208532105) (lf 11208532105)) (node (lf 131405532717199) (lf 87970057486344) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 846770192461004842) (lf 139104396091565) (lf 139104396091565)) (lf 3195235))) (node (node (node (lf 9740205143286557491204) (lf 11543273516) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288702993) (lf 8855337980866691924032) (lf 3288702993) (lf 3288702993)) (node (lf 15101272265) (lf 7231970430594467725324) (lf 15101272265) (lf 15101272265)) (node (lf 16443662549) (lf 15972810832) (lf 16443662549) (lf 16443662549))) (node (node (lf 1187857) (lf 864770297587531792) (lf 1187857) (lf 1187857)) (node (lf 16980123837) (lf 1062965519932293132) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 90170691551268) (lf 843877) (lf 843877)) (lf 1139544861982818492)) (node (node (lf 972865490711134344) (lf 9371720692151699734552) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 99135754527527676485877828) (lf 1071979318672736304) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175145191) (lf 16375873652) (lf 16175145191) (lf 16175145191)) (lf 3211577)) (node (node (lf 10994736873683535806474) (lf 105564659515436) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434513) (lf 765686708812726280) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735147) (lf 127554758180906) (lf 8523735147) (lf 8523735147)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 59927477755949) (lf 116561655005256) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327135043605) (lf 1062924286098538504) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 11811815472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403029131) (lf 16643981347) (lf 10403029131) (lf 10403029131)) (node (lf 1080969475564863632) (lf 9372081002112122585152) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728715) (lf 792721504877281294) (lf 1728715) (lf 1728715)) (lf 2023667)) (node (node (lf 88520417976457) (lf 8855211853688846254096) (lf 88520417976457) (lf 88520417976457)) (node (lf 1441187619047669808) (lf 116010289201200) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 1098971778305130538) (lf 1876069) (lf 1876069)) (lf 3178761)) (node (node (lf 123156108083344) (lf 16107044892) (lf 123156108083344) (lf 123156108083344)) (node (lf 59928551710789) (lf 130856849883216) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 8707709969688055742500) (lf 15906726091) (lf 15906726091)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 918841536031588368) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 138552290541646) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777875) (lf 87970326118412) (lf 1777875) (lf 1777875)) (node (lf 132507124990184) (lf 104466221613116) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 81000833945388945089052676) (lf 1008911880586788928) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12752044182) (lf 9298239993616737894484) (lf 12752044182) (lf 12752044182)) (node (lf 6241755165) (lf 882783597659455502) (lf 6241755165) (lf 6241755165)) (lf 136905574121688)) (node (node (lf 10182981044251920580612) (lf 8855446040869469945872) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926681079912863791333380) (lf 116009483239460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 103364830920760) (lf 15906676933) (lf 15906676933)) (lf 3424537)) (node (node (lf 1315106069256880132) (lf 1135012667535654940) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130306960629901) (lf 76974940848136) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824868412175078228012) (lf 7231970444888118886438) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3539285))) (node (node (node (lf 1006706695) (lf 112163272884252) (lf 1006706695) (lf 1006706695)) (node (lf 4228210727) (lf 139654889193596) (lf 4228210727) (lf 4228210727)) (node (lf 5973385289) (lf 8707628891700623392780) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867093) (lf 12751339582) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918828891447050372) (lf 1008922877850550356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1126004373065121946) (lf 116009215295500) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1843297) (lf 6936741465019331723284) (lf 1843297) (lf 1843297)) (lf 14020088513050675347516)) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (node (lf 5302198343) (lf 1099000916034355242) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 127554087092304) (lf 15503777959) (lf 15503777959)) (lf 3309863)) (node (node (lf 15637733513) (lf 1135020364117164060) (lf 15637733513) (lf 15637733513)) (node (lf 1071978770998050958) (lf 1062937482117349384) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 130307497500845) (lf 8560136020396645777450) (lf 130307497500845) (lf 130307497500845)) (lf 3178857))) (node (node (node (lf 110510650499207) (lf 13423108168) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583703057) (lf 8855355995265201438784) (lf 7583703057) (lf 7583703057)) (node (lf 14564270233) (lf 8781496932788888633356) (lf 14564270233) (lf 14564270233)) (node (lf 16712114405) (lf 130857453863016) (lf 16712114405) (lf 16712114405))) (node (node (lf 26939175854089) (lf 1008885487810871312) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953559213) (lf 14966423564) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 765703206855852070) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544365527102)) (node (node (lf 1269907) (lf 7822284261949826400280) (lf 1269907) (lf 1269907)) (node (lf 128106595131529) (lf 130856849883192) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 765702101975515172) (lf 132506789388489) (lf 132506789388489)) (lf 3277117)) (node (node (lf 1053936882281627786) (lf 116559775957036) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192781) (lf 6936768480020026228744) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 96760781750320) (lf 132507192090831) (lf 132507192090831)) (lf 3178869)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 138551887888456) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771141) (lf 720654015100207116) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695729) (lf 8781713125362212110384) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476787339) (lf 16912769148) (lf 11476787339) (lf 11476787339)) (node (lf 1378164161560985618) (lf 8855392028460266979400) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1663131) (lf 10738581518) (lf 1663131) (lf 1663131)) (lf 2039929)) (node (node (lf 720655664502898824) (lf 8265006115321614434320) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106115557105825) (lf 14161281104) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258149) (lf 846773497706807344) (lf 7047258149) (lf 7047258149)) (lf 3326217)) (node (node (lf 1008911880453030032) (lf 900814488306286620) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 59928820162573) (lf 1071986468652433516) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1062939679261327396) (lf 16040943787) (lf 16040943787)) (lf 3408207))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 136353669906516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777815) (lf 6272631652368769122316) (lf 1777815) (lf 1777815)) (node (lf 132507124957360) (lf 1044938474622943292) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 81000834017453136398098436) (lf 1080971125838446656) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 135252682260630) (lf 122608163643452) (lf 135252682260630) (lf 135252682260630)) (node (lf 16980386013) (lf 130851414065166) (lf 16980386013) (lf 16980386013)) (lf 17114833147)) (node (node (lf 10268876933) (lf 774702701744455704) (lf 10268876933) (lf 10268876933)) (node (lf 125907840344261) (lf 14161313828) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 1310776) (lf 15369543845) (lf 15369543845)) (lf 3440925)) (node (node (lf 1876133) (lf 1008916274136809500) (lf 1876133) (lf 1876133)) (node (lf 1062970472097464460) (lf 78074452492296) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873069) (lf 103365233573926) (lf 132507057873069) (lf 132507057873069)) (lf 3375457))) (node (node (node (lf 10134610055) (lf 123158389325852) (lf 10134610055) (lf 10134610055)) (node (lf 7449600043) (lf 8265096202707324796972) (lf 7449600043) (lf 7449600043)) (node (lf 8120967257) (lf 7231916387398939181068) (lf 8120967257) (lf 8120967257)) (node (lf 13724936103172250681428) (lf 127556503011396) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 113809185431691) (lf 1135039060579942512) (lf 113809185431691) (lf 113809185431691)) (node (lf 35738221912093) (lf 1004393985764278284) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585320401457348688) (lf 9932767252) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139105067245805)) (node (node (lf 10330573028832560988180) (lf 138548666662936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15503843527) (lf 1004406082808283184) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 1310800) (lf 66528037642313) (lf 66528037642313)) (lf 3457327)) (node (node (lf 15637815433) (lf 1080987063388209180) (lf 15637815433) (lf 15637815433)) (node (lf 53331750412365) (lf 6493992579054663139336) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 882798990822244394) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342697))) (node (node (node (lf 9731907717) (lf 13825761358) (lf 9731907717) (lf 9731907717)) (node (lf 62126769446929) (lf 9298086860234290741312) (lf 62126769446929) (lf 62126769446929)) (node (lf 1007691) (lf 107761535320076) (lf 1007691) (lf 1007691)) (lf 16980549845)) (node (node (lf 44531361882121) (lf 1143993478645252112) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564735) (lf 1004399483456716814) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1044926383753330726) (lf 1876163) (lf 1876163)) (lf 1148555360443678942)) (node (node (lf 33537051025421) (lf 7822320290746845429784) (lf 33537051025421) (lf 33537051025421)) (node (lf 8560262138234951729288) (lf 122608163618876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 6936768495413189017636) (lf 136905372803273) (lf 136905372803273)) (lf 3440961)) (node (node (lf 26941055131661) (lf 138550008840236) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 8707655911099364409352) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 846773492338098224) (lf 140203773485263) (lf 140203773485263)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 33538124898317) (lf 116561118134336) (lf 33538124898317) (lf 33538124898317)) (node (lf 101553901350691461164236816) (lf 8560136001704948105224) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1144046262788374734) (lf 882802289357127728) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13490135177) (lf 14228676692) (lf 13490135177) (lf 13490135177)) (node (lf 106114751766673) (lf 9371900858127027437632) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810643) (lf 8707908114877520871436) (lf 1810643) (lf 1810643)) (lf 8523800691)) (node (node (lf 10035389090457605734408) (lf 116557896908816) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 2089151) (lf 14966439950) (lf 2089151) (lf 2089151)) (node (lf 1892515) (lf 93469226188842) (lf 1892515) (lf 1892515)) (lf 3187075)) (node (node (lf 10478164998020038606860) (lf 11543085084) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13893214411) (lf 14161510460) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 8781442902787499622436) (lf 7449976939) (lf 7449976939)) (lf 3195205))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 136353133035596) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406036) (lf 78074720927756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510795824) (lf 12616958002) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 15944059559947) (lf 918841537910636588) (lf 15944059559947) (lf 15944059559947)) (node (lf 12617810068) (lf 8855365009061525962828) (lf 12617810068) (lf 12617810068)) (node (lf 6510321741) (lf 6936768483318561112078) (lf 6510321741) (lf 6510321741)) (lf 13872496543862660726840)) (node (node (lf 1204243) (lf 8855337954478412857360) (lf 1204243) (lf 1204243)) (node (lf 106115489988768) (lf 1826976) (lf 106115489988768) (lf 106115489988768)) (node (lf 7852564517) (lf 1098975076840013872) (lf 7852564517) (lf 7852564517)) (lf 3375377)) (node (node (lf 1351843) (lf 1144008871808172060) (lf 1351843) (lf 1351843)) (node (lf 100344827939107644646129676) (lf 5239505895649074839560) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930661) (lf 129753378816036) (lf 68727060930661) (lf 68727060930661)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 1116999920173121560) (lf 11074117765) (lf 11074117765)) (node (lf 7449485355) (lf 138553498501216) (lf 7449485355) (lf 7449485355)) (node (lf 2023647) (lf 8560027917512914272268) (lf 2023647) (lf 2023647)) (node (lf 8255332403) (lf 8781695117560772362300) (lf 8255332403) (lf 8255332403))) (node (node (lf 112709673787525) (lf 954873085252239432) (lf 112709673787525) (lf 112709673787525)) (node (lf 12684976283) (lf 1004396184519131144) (lf 12684976283) (lf 12684976283)) (node (lf 1826911) (lf 882793497827508244) (lf 1826911) (lf 1826911)) (lf 17114816747)) (node (node (lf 1677910035) (lf 1080947480969052184) (lf 1677910035) (lf 1677910035)) (node (lf 117111747289221) (lf 1071979318001647654) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 1071960076145508412) (lf 16040927463) (lf 16040927463)) (lf 3195173)) (node (node (lf 1892519) (lf 1008918473160097820) (lf 1892519) (lf 1892519)) (node (lf 100949364644900102929465414) (lf 765699906710355976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 8707655929791062081578) (lf 132507057823949) (lf 132507057823949)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 139651063988252) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567661961230) (lf 7527172407557188288576) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 14564368585) (lf 96766418878476) (lf 14564368585) (lf 14564368585)) (node (lf 16712114419) (lf 15570108496) (lf 16712114419) (lf 16712114419))) (node (node (lf 113259362508938) (lf 9371630615761105649680) (lf 113259362508938) (lf 113259362508938)) (node (lf 1423205656265465900) (lf 1004406080392364044) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1013431976714764448) (lf 792723705108496420) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548161054572732)) (node (node (lf 7969714099905612644488) (lf 8264916047727113371672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 44535120437257) (lf 1044957720908464176) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860028488) (lf 15839002732) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3227955)) (node (node (lf 127555161342088) (lf 1135043453861691420) (lf 127555161342088) (lf 127555161342088)) (node (lf 44535523123217) (lf 6494019600652427411464) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574799) (lf 1071950177185169450) (lf 69826572574799) (lf 69826572574799)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 138551351017536) (lf 26941055082509) (lf 26941055082509)) (node (lf 1990867) (lf 104462731952136) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 1044931877553176624) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885787659) (lf 16107462768) (lf 2885787659) (lf 2885787659)) (node (lf 16174817457) (lf 9298239982621621616704) (lf 16174817457) (lf 16174817457)) (node (lf 1827019) (lf 130851279847436) (lf 1827019) (lf 1827019)) (lf 16712130791)) (node (node (lf 88520417992841) (lf 138548129792016) (lf 88520417992841) (lf 88520417992841)) (node (lf 35738222010417) (lf 116009483894820) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 93469226434602) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 123708011454617) (lf 13825064988) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893197963) (lf 1062972120760156228) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 7231970443788607258660) (lf 7449960491) (lf 7449960491)) (lf 3408201))) (node (node (node (lf 2483101701) (lf 864780748316999696) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 123159127523406) (lf 97318390243469) (lf 97318390243469)) (node (lf 729111) (lf 765699906978791436) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 13153894456) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 42334217707533) (lf 918839888039215168) (lf 42334217707533) (lf 42334217707533)) (node (lf 134153036398740) (lf 9371900865823608832078) (lf 134153036398740) (lf 134153036398740)) (node (lf 8389369941) (lf 846754800640425998) (lf 8389369941) (lf 8389369941)) (lf 136905708437720)) (node (node (lf 945840594210685075) (lf 9150503874056812068880) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1663171) (lf 1004399484933111844) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 10738073650) (lf 15638241477) (lf 15638241477)) (lf 3293461)) (node (node (lf 1315075282931302404) (lf 1008911876090232860) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 130306960629957) (lf 7231754255613330292744) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 93469628776486) (lf 68726792233005) (lf 68726792233005)) (lf 3424597))) (node (node (node (lf 13221798021) (lf 109962102112284) (lf 13221798021) (lf 13221798021)) (node (lf 4228259855) (lf 139654083887216) (lf 4228259855) (lf 4228259855)) (node (lf 2023575) (lf 6494019602851450667020) (lf 2023575) (lf 2023575)) (node (lf 68727597867123) (lf 130854501072956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 918813498284261508) (lf 1080976073842098252) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 104466222497946) (lf 1071979315988381704) (lf 104466222497946) (lf 104466222497946)) (node (lf 1843423) (lf 1071944682177413140) (lf 1843423) (lf 1843423)) (lf 2072701)) (node (node (lf 1253527) (lf 109961363914776) (lf 1253527) (lf 1253527)) (node (lf 8412670170696942895236) (lf 1004410480452206634) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 107762877595716) (lf 16040911047) (lf 16040911047)) (lf 3326245)) (node (node (lf 15637733541) (lf 1144026463994478620) (lf 15637733541) (lf 15637733541)) (node (lf 131405532684431) (lf 846764700003172360) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 11408965674) (lf 132507057627309) (lf 132507057627309)) (lf 3260771))) (node (node (node (lf 9740205143287027277830) (lf 13087637548) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7583703085) (lf 9298059838636526469184) (lf 7583703085) (lf 7583703085)) (node (lf 16711950553) (lf 846753701128798220) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028069) (lf 16375513168) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 900799095143366672) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548461) (lf 1062972117002059788) (lf 1548461) (lf 1548461)) (node (lf 876647) (lf 1044925284241702948) (lf 876647) (lf 876647)) (lf 2089087)) (node (node (lf 972865490711117960) (lf 7379562404179991855128) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 128106595147973) (lf 14161412144) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016103) (lf 6936723459416915230756) (lf 16712016103) (lf 16712016103)) (lf 3277113)) (node (node (lf 11611234443) (lf 109962706092076) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395977) (lf 8560054936911655288840) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735143) (lf 129753781469226) (lf 8523735143) (lf 8523735143)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 123158724870216) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400632900) (lf 9127460872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 8707908134668730171440) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476770955) (lf 16644333688) (lf 11476770955) (lf 11476770955)) (node (lf 168228701880338) (lf 8265060189303468556360) (lf 168228701880338) (lf 168228701880338)) (node (lf 2056403) (lf 846764700405825550) (lf 2056403) (lf 2056403)) (lf 17114783975)) (node (node (lf 97316510998665) (lf 9150359758868735950864) (lf 97316510998665) (lf 97316510998665)) (node (lf 1441187618913452080) (lf 122607358967856) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 11409817642) (lf 7315726437) (lf 7315726437)) (lf 3211529)) (node (node (lf 123158188531864) (lf 16643981340) (lf 123158188531864) (lf 123158188531864)) (node (lf 42336231399437) (lf 1826896) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 8781496945983028166692) (lf 15906726059) (lf 15906726059)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 1080971122617221136) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 139651802185806) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827033) (lf 1044923083876270092) (lf 1827033) (lf 1827033)) (node (lf 1085498367919587504) (lf 882808886426894396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 81000834017446539126980612) (lf 1008913531800387648) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16510337190) (lf 9372026969911710318676) (lf 16510337190) (lf 16510337190)) (node (lf 8389369885) (lf 1044913185855504398) (lf 8389369885) (lf 8389369885)) (lf 2056315)) (node (node (lf 10268876947) (lf 9150666003643397701648) (lf 10268876947) (lf 10268876947)) (node (lf 97926681115941660810297348) (lf 122606553006116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 10738073656) (lf 15906676901) (lf 15906676901)) (lf 3522841)) (node (node (lf 1417381) (lf 1144019866924613660) (lf 1417381) (lf 1417381)) (node (lf 1062970472097464516) (lf 720654014831771656) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824881924623227781164) (lf 846767994779959334) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3359067))) (node (node (node (lf 2617319431) (lf 116559171977244) (lf 2617319431) (lf 2617319431)) (node (lf 2886000655) (lf 8265060173910305767468) (lf 2886000655) (lf 2886000655)) (node (lf 8120901717) (lf 8781415867995595816972) (lf 8120901717) (lf 8120901717)) (node (lf 66528306045013) (lf 130854635290686) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 918828891648401540) (lf 1135023667417153620) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 137451571331226) (lf 122606285062156) (lf 137451571331226) (lf 137451571331226)) (node (lf 12986944728738600517712) (lf 8707709960891962720276) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050675216444)) (node (node (lf 31337759285257) (lf 123155503644696) (lf 31337759285257) (lf 31337759285257)) (node (lf 13893181639) (lf 14161362986) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 129753110380624) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326247)) (node (node (lf 11879620745) (lf 1144027563506122780) (lf 11879620745) (lf 11879620745)) (node (lf 1071978770998018190) (lf 1098966279136378888) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127393965) (lf 8707709972986590625834) (lf 139104127393965) (lf 139104127393965)) (lf 3211625))) (node (node (node (lf 10268778631) (lf 13423370312) (lf 10268778631) (lf 10268778631)) (node (lf 35737416605713) (lf 9298077853035035983936) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711884953) (lf 103363488743436) (lf 16711884953) (lf 16711884953)) (node (lf 16712114389) (lf 134155988795496) (lf 16712114389) (lf 16712114389))) (node (node (lf 44531361898505) (lf 1080943082922541072) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980123837) (lf 122606285078542) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 91270202933286) (lf 1892581) (lf 1892581)) (lf 14093884494345342271550)) (node (node (lf 1269899) (lf 8265006119719660945432) (lf 1269899) (lf 1269899)) (node (lf 1044953874296258756) (lf 1826872) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175145189) (lf 8560054952304818077732) (lf 16175145189) (lf 16175145189)) (lf 3350935)) (node (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 53331750395921) (lf 7231916385199915925512) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735783) (lf 96762392363056) (lf 140203907735783) (lf 140203907735783)) (lf 3195253)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 139651399532616) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311307415701) (lf 6051171644292049518604) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 9003074054247129382960) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624270987) (lf 16913031292) (lf 13624270987) (lf 13624270987)) (node (lf 12684927125) (lf 9298113886230101524552) (lf 12684927125) (lf 12684927125)) (node (lf 2056347) (lf 6936714440123032567822) (lf 2056347) (lf 2056347)) (lf 66528306077753)) (node (node (lf 792713258540826760) (lf 8855301925681393827856) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 869299194305052832) (lf 14966587472) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852630117) (lf 96767761317936) (lf 7852630117) (lf 7852630117)) (lf 3195149)) (node (node (lf 303139) (lf 918828887084204060) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 1099008066416705644) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 1071946878650286116) (lf 16846250155) (lf 16846250155)) (lf 3440975))) (node (node (node (lf 10000343173) (lf 774708756306296856) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 138552693194836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728711) (lf 6493992581253686394892) (lf 1728711) (lf 1728711)) (node (lf 132506990739632) (lf 1062952873400860732) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 95117487743115) (lf 1116999922857476160) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524816023577) (lf 1004379691844468744) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832804045) (lf 747685509006147604) (lf 14832804045) (lf 14832804045)) (lf 16980599027)) (node (node (lf 117108257235077) (lf 864774695634042904) (lf 117108257235077) (lf 117108257235077)) (node (lf 112713432342661) (lf 14966620196) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 882808891795603516) (lf 1892455) (lf 1892455)) (lf 3473693)) (node (node (lf 11611185285) (lf 1080973869248479260) (lf 11611185285) (lf 11611185285)) (node (lf 8707854107422429315212) (lf 720657313366704136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 11140726822) (lf 139104127639757) (lf 139104127639757)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 131952334995484) (lf 11208351879) (lf 11208351879)) (node (lf 7449436175) (lf 8855392013067104190508) (lf 7449436175) (lf 7449436175)) (node (lf 6510288921) (lf 792710505600253964) (lf 6510288921) (lf 6510288921)) (node (lf 13724918087124272316500) (lf 129755526299716) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 113809185431687) (lf 684626310076760080) (lf 113809185431687) (lf 113809185431687)) (node (lf 68723839311917) (lf 1004396184787566604) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585320401457315920) (lf 127553281785876) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 139104664527069)) (node (node (lf 10330573028832560971784) (lf 139648178307096) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 13893165191) (lf 950367285326413872) (lf 13893165191) (lf 13893165191)) (node (lf 13282196226605860044900) (lf 1062977066146562152) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211569)) (node (node (lf 96768164659336) (lf 1135030259721961500) (lf 96768164659336) (lf 96768164659336)) (node (lf 62127843434573) (lf 6936714436824497684488) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 8560172049193664806954) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178861))) (node (node (node (lf 10268778629) (lf 13826023502) (lf 10268778629) (lf 10268778629)) (node (lf 11216124835161333661712) (lf 9371873836529263165504) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 614427) (lf 1044912086343876620) (lf 614427) (lf 614427)) (lf 16443547861)) (node (node (lf 44533509398541) (lf 94567664025616) (lf 44533509398541) (lf 44533509398541)) (node (lf 8523358271) (lf 122605076365326) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 1062940782262845478) (lf 1876131) (lf 1876131)) (lf 1148555360443547838)) (node (node (lf 33537050976269) (lf 8265060162915189489688) (lf 33537050976269) (lf 33537050976269)) (node (lf 1044953874296258696) (lf 1062965523153518652) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712081641) (lf 7231916400593078714404) (lf 16712081641) (lf 16712081641)) (lf 3506497)) (node (node (lf 59926672416811) (lf 139649520484396) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843385361) (lf 96766150443016) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452495) (lf 8560136023695180660784) (lf 140203773452495) (lf 140203773452495)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p29696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109a7e7c4c30dd13d567aa8f8c8ebb20943f8875c9f9b04cc0c24fcb8816109a7e4c6850d720bfc7a04fc79f3a1a927a0c4cd1e813f1625e8fc3899e11c42714fc18c9a1b9a7dfc3051e1b134c7864fa5881204cc7d24fbd828604ec0144fbb889a112c15c4fb989821baa7dbc0ad03053ed61c384a09f47134c7d14fb3827a00a27c5c4c909521ae47c547ad895e1eb215bc301099e3c3215ac2b5089e0ada7d8c7410f8e20623d6c6b90d0a102422b86550f593e4e34c8f929f5f053c0b4c46b02d13e4e2698f929f5b0c047d5c2e906453ea6245848d05a53e9e2048fa58caa106a7d1c3071e19139e267847109cd3e8636383129f3f020c75244e9899e13a23d6c41b0f5a1ecc40987c71002208440c86a30de2183c3694f9d8ace2002799c6851e653c9e264845d09523c9a7cdc4090666105a34bc8010d491a4e34986970a253d567aa83149f3319343524f97899e11b427147818f061e027cac8250f431fc43d04f938d7a1bfa7c8c67d09821b9a7c7c13302b93e3622e84ab09b53e2e3798f4f09b5109e0a084269f1311842ae86a689af116c1fd84d69f0f103c2504f1985da3c623e7c76f09ea1f9c3e74f858982109a7a1c4ab1e853e0e2f486289f0304dc0144f0588163c127bfc4bb09c93df62378f209ef71b0c7ba4f7988ee3c8239ac8050e693dde347868b0a253dd617886e69ee712f478cc6c30dcd1b1e78c881c8d8b1b1c36285129ee3007c06a4f6f881612fc2134f6d8816109a211c33b08453dae25484c90ef21ef4407831309ba187c36c4f698a56176a7b3c40b08451f163e387c49ecb16443168f089ec709c41894f6181a602b463b4f5f8cce19d42894f5d82663ca62048f289eb711dc0b44f2f88b210247974f599d063d5e1888f558f8a1f1c3bf4f5382620a9a798cf310f593d4618083229e9f1ef47a6c81f10393d2e0a782b89e931b0c7a3c4c30b961ba27a2c2e11e293d0e22f84da9e831bcc40e881f0ef20c4279fc5e90de93cae2678f2a9e7b0d5c1bf4f3b8f461b5a408c81310213ce63df8e829e6f1ecc3e388190dad2ea6056806717511e3e3d688130f1d1ebe40287ae9e6b1024229841b1d463a0a799c4cd0d723c5437988111e63204c4104f2f88360574399c7ad10261cca796c6c90d1a134c18186fe9e5711bc78f4f2988361ebc402873d03093c9e36b84db0f471e8c4084f25829e05a2791c64d0dad19be332866f0a253c8634886ae8e77204c39d4f1f897a139a78ec44f0d5d3c6e3e287c7100d3c6640f87789e2f053c34c82b89e2b1ae436b45e3899e178a789c67708d21aba0d9c03b03653c4625f833b08493a461c78e908aab025c76345538aaa154c2284f0f8b3a180a786c6c90d321bfa785c09701993c2629585dc9dc704340664ee19dc21d1a370c6e10a66178206bc5510c05034e069800f01ad1d261728ee30e913aee21c843b1d751dd63f387749e0f151c3014f058972109a781c69108e6160c3584f01813a07d277fc4a11d020eac06a4efd801a03823c5c7bb0f153bee3a887449df30eb41da84a09def0d641bf4ef586b600a2779c08f01750cde1948415066d1fee0cf85270361166e026859a8e1f196c35ac70f0ff51ab6356843b0d691f663fe87d89de316442ed4eef82ee05d4014471f901a1c7a776c4c30dcd3bae18286028e0b1c140054ee982ea0b4a773c1a105313b9629b85da9dc71ff43b9435186560ecc1a843398652149420a83388ecb0ebc1d484a08e6f202c3b247138e261cda3fcc49b07791c2e38587f88ddb13d43ef880b0f951b96372848b0dd91c1e1958350853704a432281a50f0a1c1c3b2829a9dc320343af47e58e1e1f923a8c80b0ea11d4e3ef85b28e131c243a947d389ea1c3c3e94edf8bb23b762c9859509413b6e2c886029db31d9440587f49daf165c0fa4ed582520a5a769c6e10bb53b463b2880b0ed51d66195804f0a7a0d32397c32b009e14f41a7470b8e161cba1e0c80b0eb10e060d2838100120a6a1ddc3c109120eea767c47506fd1c8e3dd87229d9b1c843c4c7fd0f113b2e3f18ec98ffa1d22763c59d03e9178e25c846509c9177e2ef84f90bc503a6297858481cf039c00b80e89d8b30041b48e60983716140ec852b047d3006600869f18353b0e28985f90bb93b062a88ebf8b22182a75ec315100620143be4ebb899e1bf424d83d08f231fc43c84eb9899e11b42724eb7899e11bc2734e95899e3a5275ac0cf09760662749c4d11d253ace04b822501993ac61b9836f08a13abe2ce86048b3f167c0fa4ead85ae3aae36686cb0a250e062a181c286f70e0421c837a8b370cac210853906a116662cd859909413aa623a816a9d4f036c4a94ea588ea05b2751c7bf0acf204c3d645658ace13b42b24ea1896210640c18e9f8f5e201439e4e9d8956060c26c873b0f47204c3df47118e221e8a74dc46d099e3a4424484e29d3305040b54e9789a20d5c74ac38707a53a4e1ab83d69d230d5c26783d28e031b243804e8f899e12ec27146098d861baa303c387076d05be30485010c0d05960b7843d02c90b463c3880d0f490b3e168849f059d3a3629685849d1716fc2e885129d1309f41fc80ad020517062e085d30a253a1e043837c9d0b18543088e449d07132422984a509b53a0604a8099094139fe0cf81b29cfb39f4019802f175d39f6621802b17c1) (ReplayFast.packedGroup 6 0x201e40390f18f8a136a877c72b103543b62e585c5069943ae04980cca1d3112c1bf50e786ae0f4282ac73b10224152872c47d074940862e29020a1c71a2c32550e180920d2a86fc49d0779437602490db8a720d3a86cc3552069435e23b90d58afe1aca82dc4a508a60fbc199905aa1a7037c014505da0ba106a868c34f0a6a0ef2867c4c30dc5433617886ea8ea713d43a950cb8faa157a376c10b07a516d637685b4a1931af434686fca18f02040b650c5887211340b550c381020662860c14f217942fe2bc8512a17b11dc0b550bb810e3aa285cc7a10f8542de1ee9034a16b053c0b6501d810e4072859c5590d4542c62c885dca15f11b427550ad897a3ae27e3cfc7083542ae024834ca153405c36950a7878e3e5437850a581260342851c8210ace106a850c57f0d591cce399841aa13f010c044509d874a1e5c39f509b8b0615e41a646e38d861b8a848c6b90d0a424284cc5a9015a323284bd0030941425636184a09fdb19347f650938d721bc2848c5e70de1423e24d83bd076e01241a7508d808a0332844c79b1e9a4222845c6950c9542261e3908788fa1bc2842c38d0bea0f423e5c5870a2e15842d987cb0fad420e35c90818d0a1bc201fc03f011141fe01e83b8a0fb140c340478f8f1e105a83dc09d1d8d41e634286f2a0ef16641e68390a0eb0d5c1e9507387160ee2838c6851f151ede3db87d6a0df010c1a5506d8a66176a835c331082d41a604980d48ffb054c3fe506788de138a832c6b90da5418e25286551d0641867518416a0bf021423985831e7941762b387bf09b5416e20c85670f7e1362806c4ad0666403420c47118e221fca82cc68520af1ae437950559fba1b5a829c5a90c4d414640a86d6a09f14e41a6504d870e0f42825c4bd09d11a5e22c8655095e106c797856708661a5a824c46f09d53b8673f8ee104fd411e28e8e7ea08b166430250438cfa3d9a820c759055940fe2f486f69ff716041bd4f8f8e6a1eec2318ffb1f1d1cce399815aa07b025c06a5039a0721a8a81dc4b908ca138a81cc43106d940de35e86fca06b0e141e35031839e0aea7c6c55903d13d7625590309e8b112c3594f35809a0d3276ac5a507793a6619d8e989d8711bc7474ea18bce0f1a74ec4d5032d3a662c1837a903f14bc1a44813837a06ec383480d8e9a1c8c05e4805897e11a4402480b807e010c21248058cee3d9a401c35706f11ff60a880288fef164476147f189623d723f3c4091d411f862648e9c8fbb129479a41b38a5206ca3e8c4b71e891f1e2648f8c834b069476a44df88d63a6214ec4c909bd0a660d28298852f069414e41ed834a0a5a0d1c1a303d90cd619483348363067c0d8441b8812106a20bc409082d137626484dc8de7133437946f5899a1bd2378c4cd0de10f2e26583ca878f132c1e343c989960f220dac19f036906be0cf81ae8e531f1c39447418f8e1d0238cc7fd0e311ede40687b68f9b20343fb4787901a1e1a3a3c80d0e8d1f2e40687e08f2f1fc43cb47bb900a200a386c8130e191e5640987948eb7204c3ad4483903e120a3bbc7770fb91e363bb878c8f531eec3d4471b8f761c6a3b7c7e70edd13d640584f48e0b202c38244f58f9613d23dcc7d109e91ede3e684f489071edc241470d8f72120a005c70d001540ce2a181c38342070a26bc4c909ad40c622f84d989921362211c467097e108a37bc4cd0ded40be23b9000a05b0644274433980720ce2780c1ab1e0115560d58554a0571544757459f8356167a380c4d30e010d261958348869f0cac1a7464b881e192a097c411025d139626784e4884b102c2124429881610a21c8c32f07210d2e195834a869b0cac1a643d389a20f4a0fac1ab03e90f5626883d487a313441e843d789a20f5a1ecc4d107b11bf626986fc8dff134c37f470389a61c0a814c46d1efd3e4e1828f92a04f11b4747502586b21142811c387077940862dc8692a03f13441ab84509eff133c7bf501d829e3aa280dc57d08e6400280cc8190f331f1c3cc50178f662062807c691201d40563488f4aa0271a443585011829e05aa807c64d0d5d40363c7836c9e8713247a14fa588c612dc7d244db8992136a805c387201312ec1db500790021a8a275c4cf09d540160a08faea0071b0435f85128f07171480147438f061d0a801c5b90a25207625e8f968fff1a9c3ff881f099a20743794f1f899e3c7a3b3c7fd0ecd3cfe2668f3ea0031a44359442788d6109a7ffc0c70051106620484189ffb3f6c18b4ffb88661a9a7fcc73b0ef53fde25e84e3899e138a393c79b0e4d3ede25a8fb69f0b11a47c24f2989623ca2790c4770ce63c827fac1a705513fce34686ae9fe3012c0a24f17860e3c5a213c67d084d3b1e0d58ec69fdf05dc1c584a09fdb1024098841a9fd70bc47a34fe9829e11427f3c44d02cd3f5609884b51fa91ece3e387b28e571e0c395479b903e1e6a7f2c6c305e20b4a7f1c03d01993f8626686851fc13b5e0d58ed6885f12f40afc6c30ce63dd20acc15f085e05627f0c5e90c521bdc7efcf4d0fd13f76240847903093f6e0ae87350ef93e162058f848847102c2114fd9815a0f840814f1188163c427ebc7c90f020c5a3f7c7f10fdd3f5605681889e3b10f478e45698d1e15a43554fd389861b8a7aac4c91ea93e163388f849f1f11647c74fd184ca32aa213c40b0982)) (q (ReplayFast.packedGroup 6 0x9341298add241e2b4a5c7cb71243a089457a4b0d8212039a566cacd161a2e7c5c7842123e5489e26884d30c5a05ba912c235167d488e26884d3242f167490b4235846a08a457a5221853e487a11ac23515e9487e0b58196a3d319dc8f4511b88a6446a11ac235243b124c24882d6a43709145ac521985fa3d3437a52178aa2182a90ac24b1681484e3bb8756a42300cc0d7520f89a2027402f80eaa41b0aa421082a6a41700d419a8ecd016948260178e7ea40f165c1138f00a40b148c9018ecb9d9616ca8bdc5410a3a45ec901c0331cfd48063ac834d008607a2277c4ed09de16ca8ffc78d0e3947f6238818d1efd47ee2f886f4a3f300f4084919e95372a6c54c83e3154d2a6e1ee83ef153547de2c885d88ce311a426086711ecd47d62fc835d07a10d1625f83870b8e0d141db50978986425a8f9c3750a5e010c1a751e988ee05047b791e908513ede20d8e9f1f6d47c622d83e309b10a7622d829ca3df0a2c31c508988b60d541f185f1053a42243de51ed87d2179c21586f1085a10c426c90b9078d10ae41288270f421f141e3842b09b147ae62d8d7d043a38022bcc5790d6147a6348814f0d6205ac8f3c0430a5e0dd41a651e58b2e14dc11585dca3c708a402380d4a3c321842ae8850a3bf1fbc3e151dd8982130c38351db86c616128ecc5350a721b928ebd1d71c0a362410c8c66a3af475c6cc820f18ed475e106821318953bf677e80cea3ab47546ea8d9303f237fa8ead1d503f608346bb51d59b0608046e251d3a3a6364c638820f1bfd474e8e98c61041a311a8e9c2190426360a8e8d1d11af6316410c8ddaa3a346cc1038201189546ce8d98d98a39f473c6c8820318dd473e1038201188947366e98c53043235d28e5cc3b043233ca8d6d1cb235a31441028c40a35b082c8d651cb98e636541018dd6a393472410382191af1472662a82011891471e18482870316259a8e2c20b1c7d470e08683d2a383003c00f8144a37f39246f682011b4946f604d80e0a377008c00a80d4a37306f433d82a8a36f0a0419051b58e561f22083c0ad020d46ce63b82031bb546c60c78f1ea35f3644637820f1bf946b610e8d72a3573a0484651a98e7606028a6cc3b1ace082c68b447ba29a1a9a0c4c077005106060c0847b0311469e2c08f3ca34b129c26c51a3894e0fd426c51a18092467e04980cea33b025c06747b78f6e15828cdc1a9034e078a8ccc04b009e10928cbc5050a1618128cac4f90c09464e0d582cea32311f41e3518f9e9a1bc216ac48b091a0b528c6c00d019d462e1c780289e23119c788518988ce0dfa8c3c1f50b3a165c31d51858a0216128c1c045009210928c0c07d00e600a28bfc09301c945f622f84daa2f715848bcc7770e9d43fe1af80df07a53fee0428ffaa0bb129482e40a9a1fe0cd2005c0a9001545de2b0806b22eb1c6c3ed5173812e45c601e80cea2df0e141e4516d8b9a1ba2750c3f1070a0d54750497d88ae11844be4aaf8bd62aba8b5c4bb09d145a628485dca2cf3b2439051658b5e1b628b1c5cd048145768ae916522c6370410c8c4ea2cb07e4107820d18a1458e100820318b545768ae8d7d187e081c6b8515da2ba30f41098d72a2c307e4108820d1bad457e10082051c0145760fe81fb1881456e2ae8fe0a2b3173411d5157809a1c1a8aac47909b5152e7a784d88a93152c2a48450a26714b48995153840208346e55151866610628a7d0171e29453678d84d882bb118c3dd87350d4e10cc0ae514b845a3b5a8a4c2810481451e0f88512a28b1f4c3a7496792ce27d286ac46f0d224352891d12306ed450e33d86e4a2630bb489a496793da44c44b3508f903a12f42e5908f1e8d44f62e58606a2630c0417491151f52138a890c30105d23ea284cc5e50c6d25a617b86e492cf42644f6896913da44844b3512d82e23f9279cc73b1e71298e26185cb076d1f861fb80ad0fc1259e84c898712ce298c89e8a6094c7261c84c89ed14c625a6890896894c7259c8908a629d4711cc2be837694cb0654149832094c704cc2588a6114c63a0c89687be94c7298c5308a651d063a8c7d2509993ea27b48989099097a1b0c17683010dd23f9416780a11dad42664a589ed130e44c40c88133228613344fe87ad13f611bc7479098a28727b415b89fea283204436b509991fe27f430685df01a642644f8400b815a029c19a878d001544fe02380cca27b04cc2588e830f7e159c20d864d13da0c041768ff0a2770e5c2414f8384ea3e0a89cc09d005144de03d8028a26b0c0419051338a561b92896c5670836193418082e922593b962cb8ee4a26306544f6912f86020ba41468320a25b1a4488a86b1056a073c154512b897a445427151298912138a893c09703e9449631986aca247010c3835121832a0a4c18082e90641447e29d8680a23b0a3c190511b894a136288cc5fb07a138de1998e36a22f168405181f4a22b10f421d83010571444e07681949fe33f9415582a9025a3fc2888c6850d49443e2b8857b0a254436299910b8b22144a884c6c905a5441e7668334a20b160c359510388fe0e9252ec5a9133d259e4b3896508be29724b3c45908a6259a880ce7f21ff1e343a745ff8bfe17f428950fd8a6a0d327e0c2db1f8143ee23884eaa1f3105c7cecf9d0d4543de0a08424a1eb14e41a450f38b020dfa86bc69121ad) (ReplayFast.packedGroup 6 0x7ec10a8b2b15a22cea224c515001208d44f6844714b208340fc8ac115a22d32223cad7088e2c44586444795ae06ec0de81a7001208d44f684cf159a0a9490e84c70656111c08a810b012e11247c08196888f069c248832b088e192c54d85971595131e2238491054a192c0de81a7001208d44f684c71536165c57880231597144c0e38aca95e3002476b44c7886e0a942428f6715ae2b340de8009088a045404b83792296131a56bc009046a27b428a8b1716362b5c0fd821516262b445914ad7962e2c6c1098ad695df003400780ea8a2b487456e8acb164e0c6c004823513da06ac0e582a9159a046428a859703ea008c29981c70522144c33585da95b7036c51a4a9b95ea2e2c10f8ba08a2b2bc45738adb04362bba11acb270a2a08d454d4449888a11240e2806295fb06ac16b4ad1812e452a263c48f090a01142634235846a04645684515846a0c242678afd0a2a2c9a57ec2350612133c58282c5164e2dc45ac8199021609145834ae3862a1b1c37b4adf80260352568c30915992b065c08b5d04222cca263c34f098d145608c8198898f0edc06a4235846a2c1c5688b27098e0c2458284930922145457e84cf089210dc14f819715820662568cadf164d131e5938ae3046a2c1c26884c7021e039a263c309099e112421b819702d60a7c1518ad1167e2bd45b98ba50056131c0d74ae3846a2b7c571849309222bf616b920f15952b8e5808b03061e2bf256fc309159a08d40898b0695a7044c0734a5b8c8a0a5a28aca5b0a2a2b4c59781fd058a2caa569c20f04060b145a54a5b95c62b6c10681f915ce0b1456f4a598a2a2b8c573820d15b5145628a8b2f04262cca28ac20f04322d7211acb27046a2a6c28a8b71058a486a11acb27061208d45938309159a0c245938a591682133c224843701da065c0aa816b05462bd45d28b3f15a2149c0198ad3036929661848b41159a002458584d109a62bd459f8ba317162e5c10c83c514b60a442f48a589683072c5654b11899e2bfc0cc4b0d899e112421b921e9617124424982d724462b2a578caf1043a08645c0451595ea1454582cb8d16e20c345bb4aff8102065a569c055157f2c143a6451586122b34076811b15a62bfc019830900122b4402a8abf00d21c5c3a39211036a087410185150a3a149c5d08b5917362e942cb86331da52afe2678abe960b1c6c0344ad395a62e3257fcb3f0612133c224843724412bee38d874c95f314042ee4af19666087c59d4ad396ee0c2c5c54ac9870a1ae48f64abd8ece0a6254dcad317151dd6503833314010b963228129052d04ae2c385b2801304ac1778009014a07dc0db9149050208e455e8af1160e0b941298ba285cb2cfc908874d0e361c8c3a58775006602942678b6d16ba09945a182e5159203bc02a806902aa2c5c08f819485cb2db4019830903aa0b945b3817f162e2c2c0b1863d15352bc6907809d168a077a56ec49109260b4a567cec924212a6e04684d1099e2b3c05b8393032a02145b1861515360f145584acf899e444a55ed227244607821d0d02b03c504ae1778009014a06dc5938acd050609042d2812b09a2111426984cf086e28445048a05157a283c8b185d71416280c2f383e9094e0e1426e87bd0f7e1f0c3cd87950fde3a841d0862314020cc42ac808506f92af635c84a9157a1efc40886d30c9a0aa255ec4dd09b647c474183dd08ba28045038a03141a021474c47398c8a196a323d167016504ae0958b72898f19143a28737053104ae177921d164e06dc00481f7098e111c22482a705520aec098920f24462b340768acf16662af45818033242202343a2874d0e6e1c8c14c81ed016e02cc323812b072612d40c2859b0e7244ec5bc4acf959e2b4e5bb830f16e12b3e0db800903ee089c5cb8b3f17422e8c1ce86110b0e4812566c4cf03312b2e223844905752b1e0e482ba9583043c0b54abf82aa065a11ac4cf02360662004c2ef03ee2e3c5668009244a00bc0d787450ea208d455f84d109a62b042ce92230c1614fc5a48ac580ae070a561c36b0ac12b065668ba2957f09a411d823909a22b0404980eb01ce017c0858b1104862c4a004cacd171e09a411a84d1001208ec11c8ac101262afc0758ac700be090c5624ac189a2134c5608ec115862bec1218af89587091490a4ac196a609145824abf89a22c323fdc0ed01cd00265668b8f001208b45788abf09a2134c7608add04962b4c04e8b4080132b345c78269244a08d40fb8241012e1fec3a287470ea21cdc3af8acb00122b3c5ce8b45160a2b04561861f17292b0e1258b4704d2134413f80db03aa18dc5184ac1861e2dd2004c09709a2488c0048ac504962b04073810b158500262ce84d109a6182c29f9223168a2d241258aff038600240f64b4589a22d02565c4d117062b2c9118b4504962c0c5a0c05901d52c2626884d302dd2b365c79225173e2c245a047fb833e06cc0d781b10ff600dc28e852315992c261168b0903ee1344126825317222c1c07380ed16aa09fa5c8cb9116060c3c5804b9189a2039c085920f16212d5630c861317212d065c78b41173d2d3e2a0856096831344123824d04a62d0457d805f012603aa584c19f03ee1d8476481b3035e06c401780370a2a14742938523159a08b41238b4f16122d541d9842122ad2b365668b98973f2e3c13482350472))) (q (q (ReplayFast.packedGroup 6 0xa0c1204fb1896e3ec294bc58124913ec617185af24f23ec436c52159ace48546b152958a02176a949d0591e623e9a948c7c523e14a3e28685daa51b0d1c1dc4e87810a16047fd82911d0d2e461f88b90a517016401452898caa1182943c3131ff2061a942c0ad06661f9a941c02f03694a064ec89c10666273293fc64d15ad45568aa90789ccb05d473250d1a1a20ee293ec7911acd49ee27a87f4a4f312d40588186a4ef07bc16b5275854e06dc14a524781ce32728ccc0ab030d460e13c83169f2b017c070480b8666491c86c40518686202c8c1919900a13aee75d85fb0912122c1e8844b0df9206e2d484b7015a0fe40c3873f8e7e1d0c3cb881b1f2943661ed90d897072e0c16781ab1ddd49ce39b81a4a4e311749354fa7895e3e9a5cdc4bb17364132937ceef094149b60498124a4d712a426d446187e21182934c5a913b949962fd8698a48f491c932526786664992395c72b0f69118625683330aba1182932c457095a105a931cc6717fe03bc6555261810e469a812c69b2049462e114918aa4bf06dc15346998d321c0e18387028f2314d41a4446188c21e4287cc35710b140e625982df22c9168632685a09d7b19ec33585128ebb19342d286e284cf1bdc3ae82669003115c87c4791882e1ec42b38791100240e22d0cebd0d490e462d08390a4bb3aac25051518caa34ea1d3d019074d3c162328f04900711b44014ef5865a3bd283bc2df20ed3e262ac9122972312b42ae91511722159c21888011f11492e801924aa2470d5c23691231fcd496e38f87169d7717ec75d84e2a4b307e46cc52578a561612917c1b7050648ba92ac3850811494e32a86d6a49b493401446798cf2174c37552518aba0fc4314524f8d7a45b2926c7fd038a01cc06f835f00c5492e37486e70cd21702924c08506fd491e3d087b0a41f13dc907450789fe141c2c2524589fa14142c24fc788ae3f1a921c093247d490611385dea47f0164070523d9e9a1bda91dd1d9069148e62998b04a46f024c070523589fe14342ee4fe18aba3f82919c7fd08a145a627d9168a46308346d3522f80e648b60e281dea457069c0d58238a45307a4887921ea44b3d3483c52238aba399a910c43b087a0aea90fc1e903be15347464fe184ea3f827d3c4571f4d487629a85950bb1486e2cb85d8a42b14ac2c2920f8a0217628e7c43b087a0ae280fc43d08760aec5d2901e9a771ae48e74ccd999a34ea902c4f90a121a02666cccd02ae2f528f6c2310bbd478e112918aa39f2d6482c4437886e12828e6c4fb0a1217628dbc38507ba17c421586f6a2df17c406d916ea3630d6c1bf51a588ce469a8c7c3dd2349462e04b80d0a1a70374869515f9bb6372c1068d7aa2af1af4374514b851e32aa80fc1c500511c0618187008a231a54288901ea2930a24190513b8b7a144a89bce431bd2082473550658caa16bc832511383f6345a884c5fb0d7a1bf481086e8a1ef0c0c19050e587ba29ea863c53522ad42fe1ab8acaa1530ccc72d43959022159c25984570caa105c1ca8408a0c30fbc199906109b1407e1ab901f15961ff283bc5af0da9418e1808321056a072c1534395872a1b4a829c1a7054d40361f78926a01315641bd4ae384e61a142f482ff15c53fa6006800f01c13f9e2368f3c9f2b1b6423c90e49f03443c769c46d06ae0ddc1bf8043226d3b0623182bf0d4d3a8e6c28b8f1b8d3a860db81de9d3302fc06280289d0f204c0f44e65829604ba71bc14d00c52e960d482ba919f053c467816c926310e47f3485986fe0de442bc52f0e0d1e3e1fc83f507be24c2204c409095a1c321b6c85710b200a2038c78f06d901be037800100e12e8634285e70dee3e548b74b9f829e431a5cec89d113e00a25cdc43909c92e662569150972b08749024b5d89122d725c8c45520192c162cb8b0485eb0bd48db4b8f83f2457a5c6c45320c52e0e1839108884314e4210497d812e478a0d9c46312f9067e0cf81b28f5b13343d6442588ca10925c0c47123612de63618b7785e23e425bac3d707aa0d7c8c54b7389ae0fec3e187ef0c552c060de81bb16012db61f18355078d2d8e2508b5d813e41da46ec14f010e137a468d18f0f79233e21d82ba915722a445588d10b5a2372454c8cf0b5216bc45448cf919e16ac4534b59904220443694b5588ca12e47b34b43865e142c196850516852d4e195832f20112d2e195832d08da02141bc4b49865611ac87b4b47a02e1b521bec08706f92d167318e0f0c2639925a1c60307a12d0624f86e8908f211c2ae884286fb0cac196847506f92cee8e791cc965f06b48d6821b23912cae16584a096471b0c3744b1b88ea0cac19685811d0d232e34c8fe8918b232c1ee83ef1189232e46583e311852c5e195832f14c52c4e195832d010611d41bc4b1187b638da586c32f065a4462585c32b065a3a8a583c477081a0cb43488fe8960b089c2ee4b0391620ccc4594b01856a07140e38af19dde3aac1694ad785de2b360db82a8959703741c783d2958312bc854841a95370fe482944258972109252cc0ab015a27c2210c421069d1fc62b790be8db711643f846d58daa11e436d44c78b56189a224cadd06020022223c34f076d0d46024853506a1002628a8009046a27b42238a5908922d74597820104362d2c5688b6a88931454004823513da111c52c84491666) (ReplayFast.packedGroup 6 0x160c9844fbd9f7a3db29b5c4c109414da60c68f2aa65f130c2eb932ea6cf036c9884d4f86c60ccc1f98c3521c2353a9b2c07f02d5040e08184dca4bf0bbc92f5363810205aa9b0c2ff02cd4d7e29786aaa6bb1274246833f018e0ee2984c47306fd37760d482b4996f146c9844bbb977632da65ac6850ded2eee5dd836919692fb66ee836917d936fe6df8265197539f60188e7ca6b714ac2ec53599c9e376c9abc2591b794d5625786551e654d4e8ae823913d94d463268f72a69f0c0415a82a903960c7a94ac67321413d5e7ab8f429ee70bc47b9493784e224da581cb0311594a0e76680ba9197134c4654e8589ee4a52725c52725051d763ae86a29b2b11c45cfc18d173d35f66be8e851c7a183c71f4d7d9c82391c30d8e4a971f35f48b08b8f1b8135f66be8d9503fe35ca740c0d309863a029a6ce510d3e39228a1c5c522854d2e2fa90e6a207130c2eb86e2a1c7199c8714ed185823b4452d4efb805e2b1477d8e7e8f33148c10e9202830f0b8425b80ad195220643a087992206061a9a4c79b1e9a40d49a3c4310de1135e34284d694bf16bc2d48a5ea5eb12dc17192f4a68b07bc014415f8986057a7a5c69106023d2a9a1c19506454d0689084e4a67f074c359533d85c649e28a4c2f922910c161828e34a043408431790369e7f1ae479f533b8d0a4c3a838c45d20e11a9e3538312a4f70bfc35c84a908be4ccc26d8f8b0f7a1efc34486871e9a204437a86d90dae17b428f927b0cbd4ce62bf86aaa49f0bec927515b84e6456a99bc2bf15c54cd634882b89ed71a343814ea585c21ae47b58f4d1e7d01e60a680791d494cce34282bf1e814bce7268d99040a376a847c5cb097a1ba4372908f09364bca998c4bd0b9a4cbe36182f30dd14cb625e932b9f86064a2e3c5c70a254ca633a852b0d59032e06180cb00514c9e297834ea64b0e641b38334a64707dc2ee53218c220f1420141a38b1a068a8e4c5cf0775326e1328c9aa35b34a464e80f1187530f68d691c9043e082461e51a18c2204aa839c12902693c8e0188f2300d51c2e28e81b48cc346848fc83788633352c6a683191a51139e0c684e6827f063c2734139810611d425f833b1e2204fc1bc81391dea030483944158252105432281350e1619828dacc0d06d238ea068c023002a0342493c62106d6249a5d0c3df17413c8e57d819e88f7117423d4103a36a040a278cf231e090a5e3a88737158a13c414b531f8a360da40378f1ba3fe0cd226bc45d0aba135c78d86a2a63b386c34f8e24a6374c6c70d86151c294c6e30c86171ccd4c6602a802b01de01aa98bc5170a860dac30d8560988314a49574c3f988230fa7e5c46b1f9501462338050a62b063c4b3531386022c7c16782b5054e0aa40e381c51f7a19fc33681f30a252c7e1808b00963b2c7458f84a0a6231e6c7a6930a8d4b118c15f86a4a3d7154488e8f0e9fb30f441ea835f01c1312623b86ae98833104624820d041e31ca624cc4118c608648f54c41843608741088c5a987f31246208c3f043e47aa620c215188131266c28c49042636521e4c38507c2036c1e487271fb14c3e17f903ea61b021c7f3530b87960f242189086a6130da419a52e781da4b9c53583ff15114c1e2cb8f00a23f447c1554ba5829e1a445d2401b803600840704b5d893a2d7290ec3a924392e6622a8b989603069c5804fb789623eda399c4590e654a6e94d83b89e8b10e47a253058aa23c3a981c09d1f294c0609887dca5ff019c60b5141890245043bd4c41842e310297ec7bd09b94bee3f881e899531ae436c4c25984a03ec65452b785be4ada32dd27b0cb54be632687dca5ef1ae437a52c586ba0f4a8dbd1b7258a29b28dbc3fb236d4bd62d586d89edf11a47b750318d220aa435686af087a40c23dcc6530cb21ee2979c539076d4bc600e8023065a03841e952ef8aea4bba8c5c04723154bbe2b58512a5db081c6e552eb84d60c4a974c5cf0779447e88f82a6a47b48f43de52e7a5ce24642008a6ca5cf0ff41fd891ea5cb12a478a52e380f23aa2970c5d70dd54b7e3d186d8a5bb16041bb52db870e0f5292ec40b09a20e1c8fa925c9f6b13447da52d99c5a38cc1048dcea5af3a5c2c252d58f0e1f5a969c1c104814b461c390e6a59f13448fa8f86a0d741ac1dd525d868a49727c3c5131d563e1a88cc38722314b361ae83d6a58b0fec9624b738aba2dca7cecf9d083546de1f48a68a1cb0d742284167894e46da0a5c3f521c904de0a5813702cd4b2e099841a9fe30bc47f852c99d0203521cbc39708114b1e1c390fe94cf0fec1fa8a66a58b0f8c53d52c38a6a1c1a960c2051a154afe7a092bda55a0c4295dd0f11a794ae629181b08843013421052b784f20c4a95ac43907a543c6694830f1a95201e29e834e89db13b456247ff861e346214ec355053a1ef43cd90b68d4f43c43bf44798d0a1ffc3538479100d1ffe34287fea567130c06485d720454ac68458e8b0dd5399609b8e64a2ab11748aa413f88ea04fc02851558ef21dfc7a687c522a94abe3a381b4a55b1dec39d8fdca55719f478252a982620aaa3aec75d0c4947668ec8706a3070b748c14fb98cfa3ee2953c2831a513b561c38ed4a54b173c1458240a54713441c3834523ea3aac25092a1a1fe3bba94fc69f1a794a7629a85331ecd2e0e1838b82a53714d42ed5299836e)) (q (ReplayFast.packedGroup 6 0x10b482b496589863ed24b1c5e72691258613987cc927b0bc47a446b58d6a3e8c4ff484186fe0dec19f8ef4907f0d541f285e7232242023aec66b27091ad64fe84bd1f8627f44b3896b0d6a12f4895819309d11ad63ae8685097a139c81d84e3127a210441f8965087610f425882911ee6258415d866b0ab2071c35a4961903a258436182f11ee63d1c3268963066620023aec4bd0eba139c4a54bc5831a13924f7c4bd20591d764a5898711fe2e044f68685097a09c44fc85e9178a4c3c57189ef1042208c412901d0ace1eec3f78131028227d422b84b108361a7c3ae496b93fa259c7e2842f12d52f2e36182d6978b0ffc5e2496793fa259c5e584bd2076261c15f868505fe27d409984b10d864afc7e08fc6979727f421789fa8cb74b2c9c185250cb5259e4fe815513da40ec4b3865e978b0bfc8ad4bc38d2a0ae2214c14108512c461749312925f12ec7e1471186aa0f6c13985eb24a21c4481a480782823dba3fac4bb1da91f5618481928f271e4c1d241878b520fe40c347cd9f421bd23dbc0451ee2051234bc2bf0d2d194632b86510f6d1eb609987ac8e730ba49a74731a24240b2396c1a9034e0782038c45506660f6c1aa80708e5704cc0338b990e56041a393c4c322791ad631f910d0c79198e35f8eed22d1197e1768f50879700c465b410580ce0d5406d83e7020a1c9c1e545dd831a41222d8c4bf24b9158e8698b74882b0e745ca433786c61e4458842e58a5618b42ed42a18b2218bc836429b8b2218bc2ee42979fb2039a09ac0491dfd04a629790aa80d3186c34f836b0ac900e69cc8cf3082a00e40ff93991a520a8414f81d703b201a46aa8d371a5e356c60b8cc90d3e055c39c4069839607640eb82a1053e163414d8ccb1ac234c45e98d3919fa055c01681290a3e0a5c02b87df0e2a1cb40348ed100da04d41ff83f30caa16c214dc1cb03ae0a8414f861b0ac60a6c19b8cbf1a0233dc1b585650faa1cdc17245638c36145c2a181c3179a2efc5eb8bcb0d3e49cc86541c38a86015c0e14415807207fc1048d1d03ae07640e58bcf1a8633ec2a180571a82070e98b87d50ea2070a1c0c157005a01b219cc11701a50cde0e58cf90d3e0a84680429b85362f140e58bc2853707440eb8ce28073342419c8d0d066e0d8c9cc8ce50072342c10a8d0503ae072c5e38cf50062015c35a939919ca00e468582151a0a076468881cb19ea150c19c8d0d03ae2f1c20a8d1480730ce46868521066e0d8c9cc8ce505360a7c01c8cc086730cdc1b1939919ca0ce45e381db03ae07346888d0519ea145c30e8543042a158468587d505421d4439b8d151a0e19141c043399a124e64672833706c60ce468a82a5054233046858d07005a055c10a81291a0a072c67a80570ac50ce69cc8ce5009e07dc19b83630b4a0ce467a81cb039e4e3c6828d11271a085430e869f1a16159414f87db19821c6c016815727410ce619b836300ae0ce4660802d0cbd0a5e09482968673147c9cc8ce5066e0d8c14f8d0b042a34140ec8d110d3e150c9099032866f4e6467293a7178e0ce40ec81cb1a2233d468485170a860cdc686853d009e0d3c20987311a2a1a7c3e6829f1a161b443318ac50ea21fd23e6c7311a2a1a7c66081571a0e1ce60948ed08e63013c29e834f082610846608d07005a055c0949073052e1cb219bc339273233940ec8d11039633d42a193a7178e015c28b8d0900620da419b8d0b082a345435ac2a51982197e68381570252158e03682970e2910561b485170d3e1b442b187d70f9a1ce46834337978e0da4018829b853e0a846608d15066e0a8414d8d1486734e646728d05042a342c14f939919ca16949c7938d008e341410a8d0b0542345428f93a7178e330401683391a1a201c2098d071a1204a43228157026a1cb439882970d6a33d432f81cf125d0ce69cc8ce51a0a085468582a11a2a0ce414dc29b1a0d0ce6016939919ca341410a8d0b0542345428f83390b5e34240ab84151a0d4e9e9cc8ce50b4a07dc02093a7271e34149c681cd19ea092c649810921d54e9e9cc81d719c94e9604493a3802e0332771c0931dc54e86036806f00aa03b48758c92a733081468b4c398ea22b12617d399186630bc1048c38a73f3394678820919d14b069cf821b25814e7e68982011a893c263198f08a73b010c87e49cb93964e5e68b820319e54e561cd80fd1245484e909856291c3238405780b111bd238647080ab1285272e4e582a11a2e081c6a549cba72a4e5c9cd88f991f202ac05789caa73707643565397a72e4e529ccd3991a26081c6a25399843e082c685539783b24a7e6b6929f1ac524be34f8d1091f324bc05888f8a72b4e449c9cc3b1a5207f468b539183ee034a9c7d38f042e082c682538f9a2607f4691538d986230e40ff8c2e8d2f04cc34b4f0582823c129c5c46d2252439a882c4730d2244129bfd37f17314e261aa83e70795421e3429086a70f455418a53858d7e422a8b2c4b705c64592843d1f10be21ef43cd8f4d210e2db29c1c133083148f691e8f42a703195482e537f8f561e6c86c4eb783223ada9bec1910bc5406680c86d8a6f70afc7165039a67a120481c537985c249ea965c4b1259541463d7848120a14dde09984591f6d01460a180509edf19dc7b75375807a02249b9c017019d4dc625d83b8a6df12c40998182a6db) (ReplayFast.packedGroup 6 0x117414e8fa3114a179c1be889f0952152c848437d8d0a117442684ab09b211ec3de87c10f863d343dd87ef0dee1a8c3118629061a19342d2896910e50a762ae88770ab20df2071c17910fe142c0118505003a038c439829d057e20f478b8d95114a03ac305882d0be2036c65e429d853a227c1788c2b02e2213436184bd01c621cc43f8409162e20748b6887b10ee1ba443785a505ba34c2204cfa3114a038c439817915c6224a14ec0e310e605e4195829d084a2d54660884d054620f4170937a853b05e40718873081a0cb4443884d05c21a5c41e8471119622940c3c2ff26a9038e0c3888709721194426887f002a008c00e8cc1107a3a3c7cb902d10f621dc41680e3019e02244634187909a21fc0c384091126121444f829d056e179c4524485830e10244498413109a05e434e887f002a142c013850517023e4c0a290270c02211a204c4bb205a33ea14ec4130a1e05e434e84fd0d9e1a0432a850b0a0a224c15b88a50c021eb441e818f1ad1061e209884d02f21a7443f80150a16143c01184fd10f6061c14e88771a02224c5a5882d019e02b4204889f0bb22b2434086551915102643d884d02f221fc0c3829d10ee34045a5882d015a005401180cf0826142c013850517023e4c41e81450c02121214ec80b26fe1954099889f170220f20c3c5e50e022c4a0bcc87f11360a740c383091e5a2294426882b1d862c2c419887b10ee177444f86b919f2221c2f890d90f3a1e5425a838509960ccc9bf840902f20e8a415c29d1136061c4268f2d114a21fc00a850b004e141400e88930c02179c41584bb204e3adc09f8877011220b441e8cf9028a019c4438133178120ae449850b09fa21ec42285dd909a1b3c7958b81097a30ac78c8b9d032220f40b8864d26ee20b20c3c89b053a21fc28585050bba231430088a5109a1774449882b030e10bc44f418790e620b42678015004e00740c3887b160e20f40c98cf9205205145df482b9126179c41548c396a630a4663482b9126142c27e882b26d247f4422c5d9159239e2415c015004e20f467c86f18de2221a2eec32b002a009c7618b0b10f621dc41585dd109a40ec41e8887028a2112415cec310f62c2c00a8023019e230c41e81931055230e2678b06906b0644824483388de0cac1969049032220cc2c18376906720cc41a83e7118520ce1f083db106530ae267832f081a12f484a48c59136142c282868d0c0a1c0a14ec29d1115201601c8d22890b04cc615445ba6224bf2218c3dd094e10b421884d9217240d214ec45b11360a7424246f1828a04cc67044858a161414449887f10f61bc4439860507ba1a6445288050bce2e7488d87bd0f361212378c50b0a0a224c43f83dd1e5a180445285e71cd90a7622d889b10fe2c2c46286f1053a3dac589c5f111490a76585829c8de32c2c462887f0bca0a7643d829d10ed10ae253838508564d2437887bd085a136257bcc8501e23852564c87b0b52227a402c4a71591121685b843126c1116e44d845b090a20b222dc89b100a13542428af7162621fc1f588a508b6224c2f38cdb09ba4d9c3de4b139e5a066222dcb0b10ee116c1f580db0be24e243cd87bd223649ac5ce4af7803a121401180e310fe036c57b8b06900b20f444d848509aa00540138805032a05146648b0b109a221c0998ce51625332600a8027028a13540ca801d177f022443b884d110e019c0998bbe908704cc66e44859f4621fc00a8027109a33d44218485107a2014443814502662c4c585887707c63322589c8a510fe142c2828601199e224a242c32b065e2c1c24283b8908733d4426887f014a0324437884310e634dc18082e3202a213441e880519ee3d0a421c0c910de029442684d519b60b74589883d100a210c67bc8870f7e04cc8d44b13865e2c4c5838877090a12442498b1d87c62c7267accf7109a0054013818b107a201422f8887028a04cc82e864d19e933de26a887319ee065a69bc15f113d2016195880499bf0b8465448439e86210a663c32b065e4dc2464c19122d521262558fcc908f491446481331092211c69b48c999be33842ae85e71191235632a88d4985303242ed4bd186560cbc25f83b89753119c5d3c4c10656410a463c067015a2e9a415c015003a022419580270046178c0a288c710a20db4415833300ce2f42463cc29120e2ea44634c29865604cc6638c29066602b44194d559ba6370c1068d749a0b19546824d39885a1bca69bc5e71ce934c61c283db096a49e4058909c9a2b376c70281ff1c99342606491c89a0f10941528b549a0b1b5c40890069a030cac196846d25b933ee1958015065e008c25d8e8f204e119486883b70b9e03325d3c0db174d30f62299060965f2cbc61e4b9d865600540138023003a221c3388b9c99b7336c42e84b7096233f266dc4a919f52116199813319b520d645881911069210e8f884dd10860fa4585884499f712ac2528cfa99fb0cac67e4ccf8bce333a67ec8db0ce2235267dc32b002a009c011801d06da19c44324cf9865619dc5aa44298cee10a267bc235160d33d617482aa99cb465c34c4ce385d2447a665c45d2701330625c8b48885311ac2144cbfa5824e7a5a0c48d168132de2f58a7e97af07540b64bd38b9244ea5e6c327021e48fa4b5c093231a45fa3cbc79707451f8609887e082d305040b44967a4d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3b468fc8c0c8cff19fc7b64ec59c0a32cc75bc24b1b793ad62e78e8981920ef273ec5a91511212679c8848820f019c0834e5d8a5e14b47b34e01832e352a6ddc25704be36ea6e3d29b0bbd370607d80bc9ad3085c5bf4c1b8886306a162c2c50571337617789ec98d3102c21f843525861e44021837e98c71c847649046989f149c73f4c1980864b0a609c51d0a861582206c54708193006243843509c51036207840d0a56442a5a8c62f165316443024afb80aa03d40354ad3807a1034208809325152afe55f8b3904122ca255fc21b04022d4221bc435086d100e0178157157e06d2168c33505a2100a3d3c0f707321e9a54cc1fb18e52a5e54b8a99189e082462d4a99843e082c6e04a9798c6371c1038e00838307041544a1389ee13e4301490387fa100454c48cb803a008c070417988aa3e6a002c31b0226064c002809f02260c6c17e8179205e28340cc8623207611c474784e3094626245088a0f108a281c50184cd20b21ae4949882110220e540bd8f1482f3044c569831b033239f423884e30912122c0bc86fd079e232a37bc475010e3cf2350c6a107f20fd449246a19246100454b417988961bec1e84005800a027c0898fe906362b4c06c81930332188c75d903b08e23a3c986834b205e1a840bc86f707e20ffc48246f79cb6399c2ae8a27066628f20bcc9031426262c50d8a15143a3a242d490ef02f11a864858a19144a28ec1f990a8854312241e8400582260c6c0c9831b013e2b4c089814f0332188c81d84711d1e138c244848b091a00140b58cdd05420d5c89183770a7214f415642a1985641bc0e881d705420bbc16b42a185fa09a416b82bb05b6112c3418313055a0f443bc82a10bca3d3437b8a2b04cf35a463e8e5b073a397a002c31b0226066423884e3094612342458489090e2b4c747903b0c46053c04f902f02aa3fa413482fd0262058c7f3834b04ce112c03083cf057603840e58093013a0b5c16d82ef05460a5431a85a506261dec2b38811000a2bec60c86a1180238c46098e2e9833306472e8e6718270d9c9ca4afb91f227ea350c6a10d3e3b1420d86d5153d00166258c9118d632240028c6884cf3fa426882fd08a20f4434182b315f60b5c8f1826695f70a7c0f242678bca3fa41a5826901b20b5c0f5809d240e41ec07081f70446014c57d8d6904ce28aa57dce5b182639746cd836b15f535a66b48e6b073632326b4c399073e32122a4c09d01c1027e18d8ad30226074c04f86310326066423884e309120f442258161829e0aea04fc11306360a54177831b022607640ee829515a6064c0cc847102c205ac221805d237a0384049809d013e08fc2958d6882c30c6c08981d9052a2b4c0b08093013a026c04f823f0a5635a424b82d682c30c6c089819302c2074c0a085491837110415d454982260384030831b0326066423881dd052a3fa456984d108a2152434884e3091212ec75a83d110b21bec7878c1a95f700bc0d7806d95f601b273ec4870636044c0c98fc3033135a60c9819908e23a3c2688d6909160b5a6b4c4a10d863b7a6b0c5451df5356e25d84bd23ed2cae1668b2a9a6f00ac07e806a8f4f333c1b387890f4e4c82698c36512d134061a490f526bd152e254845d0a96420a67ccf4f210533de7a6908299eb19549334c1586d23052672cce5117a09d44184ce584e609c441b403f82c64dcc01f49278202249a670c031263d310601b8c4088f3117423c4969807625a2204c4530811337e25b8cde99bb027491f4071895a01c266dc4592705333e29093249993083c9014c3d894e30f2660c22b1dc90b962c882e49917019473e4c2b8212490a614c45925952d761c6934a962f0cbc58b4b439686038a1c8c49516b9028e0518390961b2c340714bc184e209b44f64bbfa5f648a25d4c4c325612e7618092748a23103c288400b8652002a5c8c4571f392e0622b8b90969312cc8324b1b81924a9258bd2f101c51db625e916c8a330ba483140058d3e146476882c1000a4abc3b64b138c52477c88d4b0b85ba4662571c03d21d52b26365908a92d314a4054819e91ab01241a883b3231243f2463c5231cfd231646291670f312316019839d01e602da461c3dd126521fe291920890f7385464282171cd521de6428e6b043a3682423cd6b1aba18446b34845941e210e50386551419111e2f184bb2052111a41fc2ff1e7d20f613b883385ba0c4a416c2e90a16143c01184fd060244845a482cf0d0220ae56b81f49017235446d479f8a1613f446146f1852644c2311c4bd265a13a2300c4710325177606d8cb288f71e7c411883e881304cc82e437d85fe41c214ec5f105fe1bda0bcc2e10caa1b52071c29d01c6222c0bc837d10fe3e8c45286851636422443b437d853a05e4071888b08ba21fc204889f095211ec26c87bd1e9a0df4242c5f1210511ee19583eb07c620b47fd88768813222c20483dd162e21ea204c37d107a0054013884d081221dc5d48887028a210a204c88b109a12ac843429d81c6222c0bc869d10fe224c1f4829d107a102423d8877248a15744268f5d0f7a358c3cd8f4d032e20fc7c988a488f7102414e883d10fe224c2858015004e14147d188a50c02179c4268ba90de1102643f80e31116224c1f4817908ba227c25484d90f7a3d34848837d9f46229214ec87f01c6222c44983e902f2) (ReplayFast.packedGroup 6 0x1ba42d28f9307f2290484382750c4e1fcc7cb8729020e285215bc7e10be217a45564287947e28ec14389072122288425a82bd0b520adc52090870d7209d454d87e90fd63d3440890810da63dc451e43259f760b4c1e842878d460af48488191215e2a7c26b82eb050e0c041924a6594be16b455a46a3857a42441b1819114421a8c61d90e11aa641246ae8365073248523f0caaf156d1a8e1b18191144202946ae8eb1073a49f226bca210bbe297c6b342f99442177c0698a5f19190af64c8895514ca424451082bd0de2241c0ca80ad1876034c18082f8857b299451c82bd032a241c22f909114420c0417682b51fca0c7c0e581710fc20a9a15eca3914ca0c047c98a3b05da424451084b5057a3fc4326828d148228f47a187c10f76117c34284d70d4615641808887142a021458081e8a19741c4128908294cb29944aa42d3893612741694a65947e42445108a391e861efc85c830105d20c845328322a173204439d933d09024592848d09121534454747509d8a8e1aca84ac6151bfd42461c982f71471422e702831b1c693f8651e8a151d4b0ffc7f04a81815609dc94348d18916126c1dc42f985120be419242f785ee26422dac27305fe17a481f883f10661bd431486270d0e1a2435d85170b690bde17b8a2111a22a022e3c5bb0b8d2a0e03f81de950312ac84a8ea521223e8c8458fa315022a0c5428a8708ba17a467c84daa123281c78b8a41147628f499782ff212227d2752ca07212a3c840a78f17266a28ec51f8a4105fa3a9284ad0d7212a281c78b908ba1160bfc5205095940e3e8c2e584c30dc6290451e82ff0f8e1a143de8f4d196a0a742f28a2d070e1c9c96890dd0df542468aa8832a117290451f90711479422617f82e10efd421e2f48a3aa0570b749754f67854a07a2796c1991a9531568eb8b1b95a235e2468ca2105ee3d2c1808a3d163628fc78b8a411f761a1435c8f2d11a249c258dc887060237740a78a2109860bb488a82b50eba2b747b685531d162c8a56fc05f23790bde17b8990877f1b0c17886731752315415442f785ee255451083bf15be3d0c3de8f4d140e2c6c7d18a3f148220fc51d4b1b940e3d0c3e48781147e221c51e82e1057e0c5c7ab826b04e20bf44fa890705de2c0458d4adf877e0bdc4aa8a2115be3d0c3e48781140e0bc43ae8883110e28f451d82bf266e460c52089f50d320c1c7b382cf0cf617fc81582b495bf130c2e58fa30dc619347a187c10f76281c352ca3d0d4a29021dfc95505ee0efc8438a07147e22144409378877f2884261875d05e219cc56f86e3055231544438e8a85ef0bdc4aa8a21077e421e7d18a40877f0efc1808fbb1e861ef47a68a3f147a420c796c5e50be241345164a65a38e06521dfc3011bba0ad417482cf09aa3cb499a83bf14823d0c3df8811147628fc44386b925ea27d40f881ef0ffa06fc15481c71ebd0efe532832285ef0efc51042bd85ee19cc78e82bc877f0c047f2849d056a130c3ae82ed2326221c58f81c7038a0a9c7458eef009a01141df4fff81823ffa227c44f087a4ce283ec48125e91a9634286a4906709e441950738156060215ec6910ce61ab419081d3057941b60c7847126813a8e9488826988f3a8c8368d93043e311a836c21b043a31c2751cc871b460864722419b833634a26c2c5f92599082e63b8e4d0416376a00bd0ff070e005a6aacd551d4608046c24ea39d463642832c8d506f5005e006801701a9418e02b854322ed41865fa820117cd155e21c843b0aad417698e8df8a0ab07f470292ed18cd375e1978dd6a087123416b41fd83fa376c1098c589d4735540fd8d809b0b374c0fc8dfc9af3457c6bc92591c0935e68a981fb1b1135c6196832f07a2038a5c7cb8f1d4635c40fd82151af135c66c282091ae13a8e5c7916104363a8a81ac67d0dc94076196832f2032038a7e0c0971f81406680383d0a0130cc48045007a0f6445c1e944ad8cd2144a0bcc4ad02f13f3631d85470c7d19a626086bf0cd21b9a6ebc32d07a6038a591c2ed16452b7e0098025028a414a010c02115bd132e265925498ab1a6c15581bb038e05140a882ba83fb07f40fd8c769533126c8fa9002952f2a5c7e68c5503fa2a6262acfcd1bae084c62a4fcd842a085c0ff8c508023007c00880d49f8300f406a4fab88164daa689c0391a253e7622e84d89e0f16443168f069f37172c0694f718c9a3df27b6c44308820ae2612c269020203d46124d5f9abe35441b28d569ed713dc83e4dbf9b7e39b27b3c6c31ebb130c970475390321d040c0414d829a4b8a28fc51f0ea53d46180818b1f550e961fc85a90749259e0cc81648eff0c4c3bc877f1e9a1f144b34f4f84e20bfc7d090589e93184430c8d229e7f07d488b81770941231610e88c49e7312dc82a4c999d3e2e62095c60f02553256290803506691f2e30787ca976f2edc60b8c9901ea347a5dbcc9501f204045db4c95979203dc64a4f2b8c620dfa77fc2ff143d3bee0eb872f03b20dfa77ac05700d52be627b8af888a311440898b249ddb19943254eb19aba354c1cd8c3a8df7130c1de46f9821a45fa04dc469069d01762a385910c061bec37c92270a5e3ac402e8fe9013612843b291dd23ed3ac62978eb108a216142348fe9069d3b961a78edf897e408a02ec05d01c13b5626183b8874b11fc24090190749)) (q (ReplayFast.packedGroup 6 0x1ffc69541ed83da19143878768911b06046a2839f14491f9e27a8a428e273c840cd44f583363c8427a45a38b4619cc26186e30ba23a2c2df8f770ade1ac227ac19b0ce60c240cb8fa308261b0c17884f504e617a434882ab0552012c0a2817502a20b5c15d81cb260a349227ac6730826292474187c9053e1e0417e883309ea27fa32dd0250b8116d618987790ef63d3439d85671fba34e420d45a38d861a2c77644f585f62b3214fc6731fe1056e09985e905fe1164258930f0dea10cc344868709021aec32d87b10f6a1fbc3c087130e8616d40ad80fd26dd066e27a8a4d1f46168c0cd829f09ea243c52a84b11cca11bc44f889d0d22053c17f8ce30576071c0e2878300523bbc27c81f31d5a0b6c1778f4b0ed712043a9ced915021ad236dc1b715ae199e7f682a689eb199c7d185a303360a7c4858a4f029e4cd417e869105761ae4170815508de224444682710f9a0c4c2f785ed0ef21dec7a688110de61f44343864d0cb21ac427a87d303a61dac3b482990db5199e55a829f1f46053c3a9827d05c24cd417e83130ef632e433389fe8ea7168c7d189108e7f074436dc2c11be90a7e2d18fa3053e29347d185a3053e25742d1819b1f460a7c52a890f026611bc3fa8ed90612064c17f85e924fe11640998c290f563d3437a84811efe3edc514429f853e2ad44ac890b0962116417081331462193417f827106261dec39d8ad7030202ac4fc429f949e257c170829f24fe0c2e258830a853f1164488827d02660b841848193052a346468e8cc305460a7c6938ce70ca6196414c87370e8a06c40da80ab0db600ec24087e68e673b6483986b48db702ac3a992f48ccf06dc17782e106261dec7a9927f1e710c2e36d90511851066e2d18309033611dc348902f029e0aec0cc8bd68337168c333830b03362932185c309033a34f46a590f1061635345ce8131206219343ee8a468ccf0c240ce82e11a96066c668895883370c241778273052a066a2d1ca9f1b2a168a0a9c1530ffa3bbc93b45a39f462a7c39f8a5516862574526889d02660bfc3fa82db1db217a422c8133096206dc14182a90c9a199c20d87ab0f6a3d343a1903f0dea060e21984810e66060c03280a50b451fd613982ff1e964ab4189473f953e365454f873f156a0b842588959026611643fa89f924fe28c68a7841a8feb0bfc35c82e104d61f3418985f10ef628c439d88112172060466f8a25014a1fd239fcfa3149e3e8c54f895f08b204cc17084b11d8628ac2d4873f13fe2b5c3268ac109023ca239fc5a905c242e4058877b03021cfc95b83f107be3bfc82f8a36956b1ae41708f4a953f3e8c55a82e1148e2a7c1848ab505c20b744fe8197149a09cc9534f5185c2295254fcf79153e3cee23b8e4b829e4d8a699c83313f92ad655a814f1ef2193404090bd02621f745248a43148e3ce4410883e956b0c242588ab5032e352c668895712be0bfc79d895899a334cc348813319a20a8c14f8d6d0d5a3c74679864505760a6439b874503aa392c5ec49618bd20bfc35c89609e9717a417f89609e7709cc353445588aa4a1276cc2dd05c21ad2769c2170db124de13989369d6309ac4fe430d9c6a0c34716491784e209ac48b4ce3827a4d9265cc73b10220e32516c2851459309e29a837a977f3b6414c4b0b9a520c346a64adf83fa381255bcf3b24d50ab60098025034e05141564ab588a611644ab45098a061422557c5ff01cd2ab63268f78953f04c497c45098a12181254ec36b20c51e0e7af8ac90af2144a304c3f50c4d15d6178875d1d7a1e0c30442b7947a25547d183c90aea030c15b8a4105fe29043428a39057e3d5c23c8f5505ba1564138923d13ea241c2f285cd23dd15d61e480c31f4615d2516c5c90aee18fa50ac6cf0d4b4cc435a4575857e0adc36793310d6a0b7413583170efa1eec9a886a4856f290451f82ff0d720b8499940c39476027e51e8575142a0f246ca8fa30186241c13e814f08e2221c4418a410d0a0bfc81f8fe110520d5c3c08e65217604f4043930d107a0c4c42c857b13ea0b6c170809f147d030e6ca8fa302de0adc48380e7145a0fb406d8cb8813f06dc3ae84bd0bae0e1c81184e5076e030c1a78ed31f023f6474b859d059e027c11d4a15879215d451c87c70f7a3d3478b933b148127be7fc81808aeb28ec4aa85751479168e11c81f1177d15d61e48fa3266e29021e4c107140d0e3625b907d16150bd69ae8eee820f041c4c84289871a168a0c5c3012239041e2ba818b020e1bc4483909114420fdc05683012292034c6424107820e3d2c0838575147a28fc443888303164244510814f06023d4493887bf21720ba456e9115059e0ad417a89f503e23db415c813d051207bc2a98695019e144c5e992d285eb0c045e18ce28317424408382f51f26290451d82ed1442053c1808fad15ba3f9488a82cf056a062c24c849d15be154c84389071e1e09d41e483d514591fce51083dd07ea0be45568475010643e217cc3f507de2a7217ad09114421fcc48380ad06020bd417c47f39ea2041a3f0d19d04751ca6936812285f328842ef80d305f2323455a86a38b5a27f22bacfad020e063c51c4107820e264226bc2e9064d041e1808106857b319c61380f919090a1e2e485750c7d041e08382e92239041e4aa8a3b2122288415e828713de241c36184bd05da) (ReplayFast.packedGroup 6 0x27ec52885cd20690a7e0a18309032e049c15b82f90d9e19f41788d491a5a19145df829e85f30be42b78143112a2264093927b14a115be7d1814314a5147e17d87fe85b33f3431d860b0b3a1b3416c44dd961a40820f6c1ed02860c2409380c3200a0664218c14f08d605049b141ed824e050c0618fa305f22de40a181ed1e861ef47a68a4b14a620fc52842f9828629120f6c143130a260c4c082732111050e0a190d503d90a7e322865c83e7113456541ed828640ec0a1842f024e28ec51f82e11f462584520414383da4a540f6812703e63e140a184690ce6404c5d38671213619cc1788ff50b4507ce0f98f2109560bdc3398f0305f213743e487810ce628ec14f883315ae27d214fc2fd053d07ce3678cfd1f4628e47c2814308d219cc80984c11cba19c484d8673202615bc0988a43111229248018ba905b61fd20f6c12703e610c43488fa31e26241c51f851f03da2902218c15b147107ce0ad81f2874f020c2be90c50d1508d62d780b11f62459423f83a683e7049c218823506123e8c51c81f3147e0b844408885148249ec4aa4431824e1a4451c84ab05ee0e4c2188f3b189204c409e864d0fe613743df8a3f0bdb0b8479c443185ee0c240cb843105de352c28fc2e1147d10c61c985df1ace299452f89fc880b1dec2da43a588d219dc7de41ed85fe07b2188c0ad074a206a110d2bd1e820c44219842d1fb507ae2f8843126c106b6027837a82e316a4304415b8d223c4a0a8cedd0bb5049e3e7815b08e2049c0b882ef02a229440e0889b112e1b0c3ae81a5829e0bbc73281b719c620e416b82cf1dde01dc0e290b503be0aec002844b1c6d05460b882ef03ee10140a88783024e12c417086b9112a22641388f4b06261f343bc877b0bde17b47a6873b1022415c65486d70d0e193428f8fd5055505c6202815101da1f3c09384b11db2245c189877b0eb6069435a8753030604c452880ab02e21b0c17882d703d60a9c0d68220834b1014093815101da245c3e78ed906261dec408873b0ef23d340ad81550f0612c435c905719521b5c3e68683085a1a2434385870cb217940a782bb112a22643ee89fb0fa628cc05590b90ee21da40c08a27034a4134098873f2189194e7a69056880b0bfc3c1418589764ba20c1c6b50e663fe441e415b824e256c093815103060b843e78ed901da061499889370d860b6c3c18309112a22640c98a4b02b6289c1fc872b215a286a0adc459026612c41c98f5d02b61934851418583060b840938a5083070544076830903060bc40c98d4a8307054407687830f9e049c25883090326256c52882ff0266116435c827106261f743e6877b1466179439d8b9b030202b45134151824e054448687cf05c2049c0c1818d08e23c7c52841838f9e3b6417082db0f9e049c0c1933114a1060e7d18b430f06049c2588283036e256c099845914a21d7456b82ff112e292c36d864d0bd21eac3da8f4d0e861bd40c1930e82a30544093890d1b2a1f3a0a8c12712b6049c48687e702661e0c3e7812705fe061452884bd0d860bc499886e713f619341358150830b12c409384590f060bfc32986b90fba061439e873b0f5e1dec2024653904220a42b38781080b1f441894185826612c40c28173030211643c18a310cb2193432986b9024e226444a86f30dea1a242f687b90fa61ea43b48a5b0f9e183426a812705222b5c4fd826b016210146fb47dd85fe17c48fd87cd0fba20823f3c783024e256c09381330fea292a3e7c7cf1d061efc2b384530fce12c436d82dd024e27ea333c667055120e60f881ef0a2600a434d8ac6838319ec0e047ff851648bc0db8e9922c51f9e3c187cf024e0bfc25884530d4e3a0c3df87dd8ace1f4613586db13f51f3e0938a448f073e8c0938a528e5b11d493047138262392a387d0c320211a2e0419308858304f40df82a683e72c1c0f941278582049c86a8235160e0c240f9c14f0d220aec7328ba508ee15fc67181c5038e1a2c3588eef00521e0c151867503e63ab2345c47726c606647ad444f8d1e1a2c5e942c1824e4a543898fa3024e113c16090d505fe1cb43268ad70336255c4fb8133015627bc41e444f889e1c3a389c7131f46049c22782c18c1a0bfc3e88e830f7e20443de8f4d08a612c44ae883b10720b847ac8f8b0d723c5465486530cb20b0434486f50b0e1f3a3e8ce830f7e20442b3873b0f7a3d3422984b10266102466d864d15ae066c35381811fba1bd437986890d0e1f4466f8eb08fa30ca42c3839f042e21a428f444f889e114c2588e8314aa1efc17085670d4e1f4436dc2ef0db51f463e8826b12d91f4674187bf10221cec17084b1026606047ee8ed313fd113e17e9335089e1934204895e8e273e8c093870f21aa242486a872d0c9a2b5c0cd8f030e26288c4ab89f7142e02c409983be8e274354396864d05221c4a396c95718521ebc40a87d1148d1c4e2bf872d21aa1a44564844f15ae0aec0cd81c705fe291c4fb888b0d7209ac2e390990f991c3e86a8a488b6b0bfc7b144f59f420a721dfcc9903010ab605283ba83db09c43bf419b85ba0b844fe4151896216d2093c127085e066a093c7130826066c33984f5055a0c243f381970d223a0c3df85670e76114c36784b10d860bc415582a90262012c3ee8419028a14940138127025a05441df82d7057647940e5888d03da))) (q (q (ReplayFast.packedGroup 6 0x71c67186951dde00a47f28a55207228ac2e381a51616066456582d8834b0a440e8819902d9027e03c8f171cca04f437987bf024e12ac22e809f030d05a6235870f1f5d04f60058169148e1d7403c814f111622243618e6505e246e411082dd13ee497c0d2813d203e20e40bb82d68443002c0b48a4705e201e473284271472088417f888b1112050c170831113ee09ac258812708ae002c44588890d0a13d40a48a2f0ef21dec7a68567196a199c2f281bb0ac50c4604082f123723994361875d036e2b5c28f81a5050611d490f42e1801605a452382f106123cb20b4c079029e088400582ff024e0c241709355147205a486184de844301e478b800b1491062626185cb0e4e4b4481190dd0dd5027e0db82fb0b9a0a141209159012e06dc04f81c51f660a9a04fc1b7013e3a820c3c56715ae497c36d864d026205042f68ab8830712fc7e54163801e0c4a04fca83031101e6005809f00f2255c4a586f30f921e040a4c2ff2055051e35c92f4813f027c03c81470de61efc2b384ab024e11740a18ad70db619f415b4147824e0bfc838895c813f002c4ab40799f46257a005c1470016049c34280790d9e05240a3860d028640ec04f84b1024e115c00586850db63cc498741498d6a0bfc98786c72055051e0a3847100f212f45e2800b028e0524485807905e240ec0a180c30962223c44986c308e21d748dc82ff034a060a0a4c47100f21b3c74793311b2a1ad476c814914b205660588904828f051c81d8143056e01e440e8163129d051e81d8143056e049c0ac8959057e01e425e81470c9a1b8c17883632076061c512879106662b5c76c8e28830f01e400584bd028e193437182f1220616fc76c818705fa3f941678177105505661b1903b02860adc03c93311db20564110833305e248ec71d4221a076050c15b807902c625420c1c0790d9e1ad40938753107a1204912877882b324f403c400b80f212f400584e71f4605620b1d351028d05664af903b028605640618a4f028e19340b18a1f15ae002c09382bf2076050c0ac80c30266293c03c86cf0d6a460c3bd877d0ace057404290090e79058e09381470c9a0afc09980790d9e15745c08f8f14561df4881865a82b340ec0a1800b00f2412c0c682b71fee10ec25e81590d7a3aec58690370bee17cc9278ed9103a12f449e8f7305e23af4374887910fa0cdc43a4159a076050c00580792096063415b860d097a257c3388133266224f476c8a2b0c120efa0a3c4b10622049a005c00b1f4609c4488400b80f21b0c25e86cf099e0c247d1800b12220bc40a386b51db202ac0a4829516b6316c740913f23560a9a0a3c75d1f46228c45284710d8607040d2400b9f46051c0ac8ed912be2444450800a82b33e8c0a384b1024e257c09982bf24fe05620a4c2f1127a034c63b414780f240ec0a18fc5056d01e61108d952076050c03c80c30962049c22b8149028e1a1417f8a4d261e208441485670f021b6c6994079844211c40a4814720760bfc51f890f113a227c73281631efe3c945148131027a02b4202818305b6139436b848b091a287416b80792689058e0a48221024e051c342890f207628fc25882ff086616d476c8ad7050a06dc92f864d0262058c7c68b90886712c409384570ef21dec7a6856720f21b6c3b54221a076050c15b84b1024e05240a3868504423b644ae8133057e49fc7e34221828e0bfc81d8143056e25740c3c12702660afc1104149828e061c6ca8148830f051c170903b024e3d3c0c3890682930b84093903b0286061c15b41479f4605240a38471173e2442189c38b21a10c4609982bf02b105267d18f510291056679784331f8d052652a814708e21e9c2588149149e0c447478a2a8293049c2588655029e399445288a308e2133c1388159145602b40a482fd056a0ae47b685530d2a338c0e28029062627fc83b88190e821ecc0c08cf5026242ec50f431385de2f4c14281b703de08ea0acc12708ae12c432a8271029e399445288a308e2133c25d815905fa0ad415c8f6d0aa61a542e38ce3038a3bbc014838b076e128419886b71e6e105a0acc1270caa12c422b814906260294055877b13fe159c2e7906a82934a1c8a08312828f1a5c3d3400b824e0afc09984b108ae3ff418b8433028e05243bd877d1f8e1cec2b387351f1e195c0c0873d02b20da4005469792be1a5c52a47a79f4640ec52046098d9e28ac3048a4e88570f74215403f807a00fa288c50f0a211e0e6b88b748ceb19d42bc41c185f60702095c51702551dc601887a68ed30234462475b805e411a3a1c39f1929192e365864a8e7f042457146978d2e049a39ec4b119b51cce0188cce8e571474664448f820e26b21c8c48f07211bce3e3812682871a740a1433787260cda36bc4131a9d1a963178af68d3702745e6468b85d22c7a331c6630dc91a262a087ca8d0f3c44151842281e303c45de46719f2e287a32ec2bf1f91196e8c186b48cb3036c51941ed8326178a093c14303da049a322c4651d1d054e36181530cb507b681d81ec880b02b420281808c1302c435244058e7610122d1c3c301b6491a144c5f503e20a222b7c4d10d364392218c3eb0be2116a0f6c1ed061215bc2188199200910c60f684310adf050c093c12714790be6659829f848a376a0f6c14312b6049c0a182b703da0a7c16d82dd05c2) (ReplayFast.packedGroup 6 0x42bc25e81130232390c27a8cb31d3631dc4c6839d1c9a089c9078ddb16a2097c72742f981220be427a86cf097a1b0c37386b509ce1ba42998b051bb60f046cc820318ee046427443c1981a1d6415281d91c5a33647248157236a250217cc2830123024470282f90bba23d217cc0911c0a0f0417c80d318ee195c47888eb15be475c10b80411c9a47942cb85370bc220748768b7911de158c71d42f987820244702865711e210cc7cb84b91c8616d463b91f90ca20be22dac70d0736393460c8e3a8867024470284330b6a31da219c4330caf024470285dd88d6390a1e0c0911c0a30341e080d318ee03ec47888eb15be475c10b8e4d0a6e165c2f0881d03450f060488e05078231dc2ee8f9709161234721846b11e20b5c328c1ef045a033c72680490e1d17760488e050b6b40ec72190e108d638ec47888ef0ac70ccc48343c1981a024470280fb078210cc23691a70bb910ce0d188f0878302447028c0d01f623c405288f70cae0f042198f97097a12e42b1824103d215ec6ad44338122381407d865111ed0f0672787010865024604883c101a631dc38185b506c618342c081d703a239246cc8dbd0066304c3eb87470e1516d638183c10b6a034c63b903b1c8641bc26f8e3b13720d94393c1dd1c911c0e1e080d318ee16d40488c0d0e6a11b4721877901fa393431786331c9e4e2c1bf844b0e061c9a39acc0d0782034c63b85b52076390c26f87348e4f23cc2f888fc8e1b0e7472143c1850a024604889dd138e23d41fc8e428123024427a80d30d9e12f436186e718ee1ad43748533160a376c1018d99054a075c7168cd9181a055c470813f052902460fb8091044e08cc1188c771b320f047cb848b20850f066ed83c11c7640ec3c843c18066023c0cf874d0e4602ec1cd8e42834740ec26f8e4281231c3439381b70ed630346ed8e4d03ee366411f887f0e8a0f040d1808b0122033c659800d0092200c37c47278e1a393411182251b3231dc3cc874f0eee1c9c6068e430ef30e7439a472786c607740e88e491b7a390c30d8c128e1b393438687270ef212e43868d99044a31dc3cc874d0f161dec606865111ee1df607e8e428ef707748378e491c761d0c1b28e428e4f393438687270ef11c36117875918ee38ec386839f13711de63b58c0d1bb639340fb8d99047e21fc3a2874d07821e2c0d1808b0eeb033c0248e3b0e66390a3b5cddb03ae074411f8dbd23f21d4e12b8cb28e4f0a0411182251b3231dc7e187268e83098c71a47278f321d3c3bb85230e4e303432888f7137e019c4a346519c86194439ac0fd11e11c9e0ee81d11c5a39246de85430e2626c44a382bf0abd1c4e30d8e428e1f0e6471d4275920209d4505470d83ae076433844df873a0e6c26f46f3a40e32ca375c0051a951b8e07b8e428daf033c04b829e8d8f09346de46bb9b7a1a8e1328e4e8d2f036c4d54671a36a392232dc4bd22ad195e13a827311d919461fc83f111dd179e2f485e68c130fc449545f7848e376a235c0ff01f2040423545f384be376a2eec98f11d2039c2ee45ef931a262c19989908bdb26544cb855d1315179e4f285eb13ad171e1018c768b6b268c4e388f501a602bc63b4337866e2a2a2b1c8131c760e7c1c68e4c8a3f26cc32a848e89eb177c1e38e4c89bf39343c88e3a88f3280c2d48a0e88d732cc7688c76886717a447e44058bd225221e3c3c7134a27242d789e2878f0f1c35a85ad13990f1e2d58a5c834b069455d86a315550efe4ef9269138d0e368f285371bb647dc1238e4e866f39f453941a5834a29842d48a56862f1a1435c8d04862700e46b24311801612d425b8a7685f7002c50342eb8eea280a170c3850bce0f7c266870d0f3a20849a383c685bb002c48080ad14050b6601c8d448573083c674429d83ee0a52110c067181a00f49d241a58b5616bc554419ba116352a0c4c38725423ed20c3d01719e9054e0a985ab0b5a29da0a9ca8f0b5e29d20a4c00b015602c448d4143848a32ca09ec5e90be229ea093c2eb226901e625b8f3280a31d7417d8fb900a2119c0a9400b80160c240938079057e05540cb8d3c813f06dc14281e280f3027c0a182ff024e050c09e86f30f7a3d3465a907100f21f243c087bf0ace12ac22e81490bd227e452684270db6421a0a1c14305fa01e409e86f30f7e204439d8127095611740a78f171bba0ad44528a4f239e07146718eef1fca061c52a89ff03360e3497a89110e263f720a1c079027a1bcc3e487810f7e159c09384ab08ba050c8158f1713fe2b5c0c386db0cfa030a04fc09f05fe04f40939071034a01e4093813d08ba12ac37987bf0ace088417884270f7a3d3465a85e520f21aec35b8e650d0a18343e487810f821eec0058309053a05242f7886f10da21a443589f313ea062433389f103760ae416c82dd061e158c0058309033223fc0698a5918610b76435886f00f204f437987c90f021efc39d8f631fba23fc0988081249a431456542d988ba11e488886510c9a4aa482d42b98522072c0eb8199119d088617891b90eba109c0a78e65036e0a1436d82c122b2221c4418838834b01e409e86f30f921e043df85670956049c22e814913fa1b6c92f8141147d027e03c813d0de61f243c087bf10221cec00583091cca053c78b88a51146027c4ff82dd04d640ac18b82fd056a473c15c8fbb038a)) (q (ReplayFast.packedGroup 6 0xfd42c088f687831d6471d839b06ce26e2059c1f7045602cc0478dda873b14dc0d384ad0bc106be4cf83dd1341050e702806912fa376c0298237008e41a40a14069981a366403480ed073a0d8c72181af18ee475c379874d242106be6068069073a38140298b1b06c6366401781af0e9a1c6c203439d80d23034721839d23ae31dc0768d99005e0f04379874d035d0f0601683ef13190e760f48e43181a10cc01689b907ea26fc70280530c5a393c58d80530f722672034cc0d1c0a3664016806918ee475c07d88f1073a0d8c72186f307ea1d3447b872b0b0239221cec02d11e223bc1f78e4280d33814029802d00d2390c23588f107ba0fd447988f706ae160483240699c0a3034721846b086623ba029c0690782075c1e08069050e014c7268c771c860e746cc821d133e01a401688f108020a144e443c19c9a014c63b8e43073a01a460687790782392430d829113910f061e081d900d1137e0898d4a8783014c63b87031c9901a60298c771c9a381410b8e43073a137c4cf863f0482076c03441b9849632ca034c05318ee393470282171c860e744cf824109be18fc298806901da303401580bd0e421e2439981b90b020d3471d40699c0a014c63b8e4d1c8611ac1ce88f080a7393401680690782043408b8e431966014c4be8ddb04ae072c6de4053981a366402981f7040a376c04b8ec701aa393c02487711c750f060348e4d005a034c112876b048b034c11781f700a6390a034c069078201a48fc8cb3007a1b5c70240699c0a01a44be80471bb609143e580ce80d330347028e4d1b3200bc108887f0e9a1e2c38d87751c0a01a41b1840795f6101a3bacc0d1c9a38146cc821110fe1d343c580d30476025c3ba47cf848636f23e5c09302851f268ef91a28f83164431e45f38be6393a3dcc22d0bed1ede9838cb28ac7158c37cc3f712051ad6461892c80d338147268e4308661ccc57d8e3b196604a46a58e490c7e042c49340558c1e2d3a029cd990f6e38ec0248523181a00bc43f874d0e9e1c6c3f287770d6a014c29785391c9239440348e2c80a7012460690ab0e0e0d8c233806b00a6015402b8cb31b7a074c79e86f88d6b03b41fb840123c61ad42d947b79b32148c606802f22021cca3dac243039a36f23d4c0b307ee02ea379c02b0e461c6c37980b28efb31dc606853506c61eac3be87a88f57366460681f704060a6c6ed8e4f0b2e481c5828f0919661834724851d0a824c648ba85608f5331dc3288d99005602cc3908ec90e321d6c72481d31dea36f23d2cc1322f21e62381ce431b3208742918c0d005603f41ce80bd0e423b2473f451b9c0a31dc72180ff0a3607dc56f81db23ca392431e865720f60234659451b8f4a146c38147a78f3a376a111c22320f51e9601a80ff0736441c05e456b81e6195a292c03525060cd21cfc363181a03ec1cf8e4d0a6e069c01a83311c860dec1cd80bd0e421e2419a85251ca21e746ed859723ca08ac2f0856b114e3af23cec243039e36f21cfc035042e0e7c3a18ecd01791dee198874783b20dea39ac0fd0736482a387c36506691c2e6cc8529006a39fa381c1db1c911bce0038d368d6b16346ed45638ac60fd4806465786ca0e6c28d920a8ca3023c04686f31bb5177672180fd073a158e49683fb124513d629a90aa88670dac1b38e49025238ea122c245080f32cc17cc10b1a950a1e08d8d4a83e3094c72741a3873a0e6c726939d1c7502463198e48805b264c04881a3215e0be408c810b1c0a32cc14f8091034642bc17c8115181a40ec6ca81f10f6e3364016810b196604647028363012e25f406a8d990092158c71d41f18346024485782f9021607c46eb811502323e5c245848d15fa11b4721903b050e031438388591c760d6427a8eac85f302440d180850122068c7cb848d091607c420382f9023e0b5c04e9186880f31dc606802b0122068c7cb848906c607c4721903b0c1a03b40fb828b050e047c2198e3b0736101c05e871f0f4910ce23688130e0e09045778ebb21ce3c1c79e41a3812210cc60683c1034513d6116898d073239320d1d03b086630348378e3b05f2390c63b81a313720d9472484f5133e076c8eb44f5812207c481d8433181a41bc71d8e4318ee068c4dc83651c9200d417c8e0501da07dc05e87211d9213d46ed823d048e18b472744f583ee13d4115819f1b3113d60ed824088670be4702809103e2390c81d8d95086631dc8708e3b06ce213c42889b912820e6472684f50f6e33640ab8e2c8ac7310438b8afa89eb390c1b380ed03ee03142e4822d046e376c6cc8f2300a6015c77782471b7a393c2a88eac886707c4721903b034626e41b583671c9238ec2bb834885f307c4148809083e302440f8808503e2024417c8c77078304546a542f985f2381472181a309be272472686210c3239242198e4e83e30be47028091078211b47cb90af1fee12e472184f503e2042c0628cb31d3621641ac829f045a3abc7268e4f0c3e0e361e289d283e3390c7028c7709be39342b1838d03e208e22b1c5d926b6309a26fc39d0c3e27221e0cc0d078231dc17c8e052076390c8708e3b06ce26fc31086190c3e39247278e4d086714ac2a392570b2210bc2ec43c1814a0be47028091024a068c0c889c904e626a217cc09105f2046c08b85e3215e390c63b84df13190be604882f91f2e) (q (ReplayFast.packedGroup 6 0x2b4463b803301fe02f43908ec9073e32cc0ea8eb6873f06ac5c38b8b00b23c1c364819f1c760cac0218eef0ec901be01b80691c0a393c037839f18a901be7028e4f0bee393c03783c10c7a00dc7218e050c3208ac4d2406f9c8600dc702802d072636640378e49035f06bc63b83b3095b34c471d406f9c0a393c03786c688d7099465944079966073475b403780d238147268037080e392430e8e430c7e11ac63b80ff039a36f41258cb311ee043c6a5446b9c0a00dc034846b1c9e3814034839f006d11ae0e68dbd0486376c219c2290aa9101e01b83c183b601a20d7c0ff006620343954037835e07846cc8e05035e18fc7268e430c3e084401b839d047626921cec551068316740d8cfa30c0500de7028e491c86187c1088523005a0e4c72791a10d1215043f1836306ca3b243ec8e3b118e157c7168037269a108466c41af9c9a3814721861f1b3201bc6de802d1c0a068e1c982110a4606c410885230e8a1d3c39b87e50b6613cc7738e2680df0754034ce05005a0e4c6068069034601bc0fb8e43020200c463b81fd0b2e06bc724836b011a3c04659408d8056023498c925b016906be606802d1c0a01a40d1806f03ee390c01881fd039e36f40a1c24d1c9e41ec0dc403182020e4c1d98e3b06ce00c47248621079633843c587db0aca38b49a68157054a3362018c031039e36f402b806b0e2a1c5c3a8878709da0cd2037c1a300d23034702802d0726390c080814318ee00ac05e87210e461f6438c8763035e39241b586210aca09fc9bd806e835f01a470287a7034600b40348e0502860d04115907b035d0d067028e4f0bee393c7028c0d1c86040411593071966047c96d83c51225050e6068e43005a0ecc11b8e3b06ce050c1bd899c8287073c6de824d0286393a0d1c069181a381401683931c9a068c63b802b042e03ec05e87210e4a1f643f28e430c3e13bc1a08e490a2e2b0a1a0cc77042e00ac016839301f602f439287e50e421c24721861f09de073c5628dbc861b3e8c30541af9966073c75b41a39c9a01a470281a303ee34542aa802d170e2e2c7278d71035e0ec41d58b2b160106be71d8521181a00b41c981af1c920a1e8da83cb25aa01520d7c1cf0d8d068e7268e051c86187c0d789a50c7618fc03481a31c0906be7028c0d1c860404726861f00d200b4064822911ee376c31f80690f3a38120d1c1cf1b7a050e2aa80918486376a034cc0d1c0a00b41c98d99005e01a40488c7723ae03ec05e80b3959e1c82048ce051b3200bc1c983b31c8638ec294836712d20cd40fb8d790f1a1c7457d87b680d330347028d99005e00b41c98e4d0422231c3a6872300d2370463b4069805a0e4c7028e4d1b32148c1088c0d005e231c3a787e50e9a1e2c5c38b8b1c86187c08087330b663b8471d858d07620eac6ed8b2b0619014e3e78dda805b01a405981d70166014c034814318ee19446cc8e4301220e741e08e49005a080c6ed9207196603cc2b58e3b0a6a0a6c7278e93078a0a1c479402d873a390c04883631b3202cc0298069028631dc328802d035e267c0d1835707ee16d471d88eb0682044414d83d68783390c04883631b3202cc0298069028631dc32886330a56479c5828e3b1bb6080c0d1439d9c8602441b18d9900a601a4059814318ee00cc328802d03ee1ea43908ec9034638ec8f383719c920ce628e9202834714a41cd85248123014c03480b3028631dc016939d034638ec4dc83fb06ca02444e4414384660ce2059c06900a600b47028143073a3924721846b0c4202cc1e083630a3638ec1b88407010a23ac47888f703fa0f7431e900711e5101e0a1806900a6381411583ef8f6a376a1e0c0b318ee390c1ce8e49028601a43ac81a31c760d944dc439f839a1b1a1cec14303b601a20a1ce0500d2014c0168b871716366472180b318ee475c01981431c760cac8f3853518324e740218e4908ce0d8c1b8851d0c421cac8bd874d0e9e393c39187770b221ea46098561011636f429f81a90a261a5491941439b3200cc235839b017a1c84764870a8167381403491f91966014c568829e80d3014c6068069016614dc118829b1c9e050c63b8e431ae20f043bd8e3b1026119c0ec81cb06fe36f41ac8259073a165c6ed42479f22204a0a1c53704620a6c4be80471bb63b8c0e58dbb196502ce0348c0d00a600b46cc8e43028631dc32880b31c92091c1b1877d1c7614a439a40b3981a390c0a18c7701fa01a402986511b320dac32b80b31c7614d43d542478c6614ac0e98b050ac636f46ed82591c9e0a0c7b2414380d2014c11980d3021a32cc0a1824706f6012429a80d50536025c2f942479966390c029802d0c663d947278e93078a27141fa89d28287014c034823301a6390c606802d086626e41fa8291137d02ce01786470eb501a66068053005a3814034814318ee390c1e082471c920dec310832b1026119c79e837f06b202cc1ce81af0b2e07f2059c3c106c603ec0158053005a13540fb80b30de61c843b1871904fe01bc18481551c01091e6068069028631dc0298e0507de047c123839f260e07f21cfce431c0a014c1238f651c9e18646068069028631dc1e085811349091e6068069028631dc72183c11c0a014c29b81a703ee08ac1cf8ddb1c760cac40982471c9e18b42a391f70cd217021f7ce430782381407d802d11e2) (ReplayFast.packedGroup 6 0x32cc6cc839f181a068c8fc439f8a460844003800b00c9029e6de81a1000e002c7268b85171207640ee8d99181a015c0818c77043a1e644f6874d050a0a0c38d80a702e7390c07e8d3707f62472053c7990e8a0874017800b1176150c54686950956117405680fd014e136404687050f7a162c2c481730905040e6de81030c1a101c086839f1bb6089414a439f9b7a0e7c203c6bb1965040e0528dbd03ba303402b8269000e002c72686c71966043420385430d2a091425584ad02064b9c1f592d114f5101e049810d03ba30340ec80070016393414289ed21d642341e08049080d1b1e6de86bb895a1a8a350c097045244fa1e5c3cb1bf915066e991c518dd14fe117913e880f14fc1f784070a820d9c39991ff07011a5647b800b123d0dc607d802b06e2418a032c02f00ca390a344c61f1c8519a61268e4e8caf0404721464783ee03322fbc7691c8517ce3898e488b6b02dc1fa8e428b67015c035456b979e30cc07e8d408a4b445c0b78f0f20f614922b2c46908e61cba2b0c48b0ff1157e24690de8a9f3d1c24d86fa8a872a2400589dc8a833354669820519ad14fe6e68e2b040a362a292c54f07a514861ff86a08a373d149b64407880e38e2277c4ef1c890fbe1f78e3e89e7150c28e855f22f2480a277cd93040a3752203cd8f040a37421f7cdd3040a36421e5c0f7194d06c63ac8edf0e5d03d607a810101f631ba037c06f180a03e45dc40bd8ffa0aea05cd04d08723a3a001c0b9000602f2035c02b00d503d65d680ff182d02d61088e44811b148c765887e81170d8c1a6406f820203d4657406582023b8201bc10b064d00b60d58eaa800f00dc003806503b239240eb8c0d005a0e4c0378c770ca200ac0e58dbd00ae390c07e836b016a496c035406f83ae30341c983b303b238ec72481cb079636f43c28543187101966cc8007006e00b41c98065181a390c0378ddb011631dc019820307de1c847648e7f0a3a1c9a045c1d11b7a1d4c119873e80df001c0378037005a2e1c5c58227240e2b4476b8069196631dc04584c3075e03cc1728e3b0cae3922034c5910c5e089c79f86c30d92284c2ed4065806e01940348dbd011a376c05dc257073e32ca046c00700de00dc0168b87171606ac113920715a23b5c88b8cb318ee008c050808d0a56151c84b82e480d301bc0038591006e18bc2a881b0800f001c01b8407005a00dc0378e4d00d239240008c770a2e00ac05d8dbd1c86186c07e8a9c817700dc0e580079b3200b401b806f1c9a01a4724800118ee00cc10e83930f321d143a687510e4602ec05e80071c8603f460681d1206636f2000c0011b3208bc02381cb1b7a04ac6ed82571dc632ca000c12b1bb616341c9820509da30340e88dbd0256376c102858d0a2e390c30d85b30fbe1f8c3a88ec9118e000481944ed8a2e0e4c3ad874f0fca1c4c2d94069806e01a40ec8d9880d300b401b806f00d236f42568c770a8e18c47268393043a00cc3cc874d0e460fbc05e8ddb1d5e3b7c72183bb01fa47cc60644ad8256376c3a9812b1bb60e7e6a5800504aa38d2095c59d073d01be01b8e4f025601bc6de81af84ca32cc903935880df00dc0e5812b1c9e00dc0168d99035e01bc72484ad1b7a13bc65992071bb6080c63b83b309da390c71d878b0c2a0d943ed8c1289df12b435d44ed8a3a0e4c1d98e431c7600ec38744ad9c9e01bc72485411b3214740d7812b005a0e4c2568ddb040631dc1d98e431c76185401d8365066a1e2c3ed8560895b01bc0958037240e32cc5688c7703a20236724802d07263034077808d06e30dac72141af9b3204ac016839300de392428e81af1bb60dc463b838d87de459c901437187260ecc2568e42835f366403781af02563664724802d07262b4476b8c77011600cc63180ba835f04ac01b802d072607dc119822718ee376c1f787211d924d640e98370825700dc726812b071a06bc6ed820503ae36620d7c1d71c9a366410e81af18ed0e3609581f71c9e00dc1c684ed1bb6072c9ab44ed981a393401b802d0726072c6de84ef1c92145c307828709da31dc28d911709e5146e01584bf0e5e390c1b180fd20c513ce01b81cb1b7a2e1c5c58b2b0e8113be0ec8036871b30346cc838d09de36f2276c4ed08d513be72780571c9a04ac1028ddb043a31dc0fb846b006e0f06276810d012e0f0471644ed80923b8a1e0ce431c9a38ec39983670f1a423438e838119b10e36726812b1b3208146ed821d1c9e00dc01680691c92183c1e08cb31c864b6c31a838c850f30341438e3a878331dc04b810d1f2904ae726803700de39241e0812b080f075c606412b8782393c016839302561f8c3ec84071b7a4c5c7214407839600da1e0ce4f005a0e4c09587e31d9200dc6cc875b181a0f046ed81d126ad0fbe0198ef2878300b41c9812b0fc63b246cc875b181a00dc1e08dbd0f32099463b8cb3044a1cfa1e0cd990eb630340e88036873f089489341af822e00f4759406f9c9e01bc0348dbc80df00dc132826319661bac71a406983a600de70281af00de00dc03483ef045641ec20341af806e31546cc8e05073e39247218037005a0e4c0d7439f9b3200dc0378591005a151c316839f03ee475c6bc82e520f60eb41da81ab0d8618143738e9707a63a34196866e873f381403481d51b7a02440378e43006e01a4702802d0726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ea05dc0a7035e36f2053ccb3014e39243518cb30062014c606800700162e2c5c3800104ae376c113812b00d227b414a8c77023a02c40cb815519c238ec29a83af1609029e65986a3196600c45c58b87000216442a382571bb6089c03482e504aa3c1c0dc8604806338146068657014e381460680070016000472180311c9218840cd80311c863814724862100a6001c0058c0d06d629b41bd83311512000428d81c3017629ec1ee8a7507660cec0fe80c313da2e342eb8a8e8177390c7028e490c42001c005836b14da1bdc74e8d4a8063390c0538e05000e002c000852b006206a42a681cf0176165c98381f71f46035c7278d710c32144c13f86410ec22af471340bb80a6001c005810326a500c6000852b1c86029c7028053181a001c0058dbd049a393c01889ed0486376c11581de814f381465981f11d8a32cc1ce817280a744d4147913504d202ec0008053240e376c0f38e4f014e352a0f3c00101ae08bc7864053981a32cc3718cb3017644d40e98e4905020a340f38e4f04be376c88b87011c860f5430a805283cf02ec0d7c0011f46035a0cdd30704a607dc0cd8d98817700046de80bb03ce18bc0d78e4e817709740f38001240e02ec6ed41e79b7a38141268e4f03ce38140008f0704920c12018ce05000207dc83d90b11af200c40fe425d9b7a32cc762828104ba098412b8e351bb60c0c292425d8d4632ca12ac52b0536151c96b8b50845f1644117425384564c1a06bc59101ad091627b824484a314dc11b85e084971ad449a42458a021782117c5511dd508966508203193d068e0d18bac83cb0f841fb8a7881eb03d442d41c3951a002c4f041b989121b7c1e984391fe506c62698b2a83472fa41018bde833714740178ee081eb002c45a408d8b2e0232047cb3116b6083c572408d8d863cfa032c0f517ea316c07e8dfc80ab199433140018002023c03281cb039e01547d1863f2609015672680650002073c7248517011e072c702861d039a3034003800b1c9e02341938253196601bc9818c7701da085c13f8e430ec20dac3ec8054811b019400081cf1c9239340e586371c0a18740468cb3036e001c00589ed1782085c48f82f918ed023672781cb04a63812032c08f00020194046855103160d02046c08d1c0a01947278251034501966cc808d011e00040cd839d1c9a381410885230c1a019431f419b811a001c0058d991c9a381410889ed0482000472782531966040e0378d4a811b36640478001011a1544081828f0681040e726808f011a00042a881d31c9206c41a0408d8002074c724808f1c9a393c2c3860f02060234140828d0335040e00081d31c923934727860f0b0e0744606808f000e002c0d88a89020631dc10e8b9522f627b41c9836305061772081ce4f0c1e001c00582250206445c0868cb31c860f541e28a7a8363001c0058291050a040c04889ec8337040c048c21d18ed023e0478e4d01221a247024091811e393400081d30be5023e6ed80070016393400080910336072c0e68e051a2a30341938173196601bc63b808f01f600ac13f875f0e3e1c3405b406f821601ba0cdc0911c9a376c2c680011b320814046913480cb001c00581d500ca3032046c00703a20a04146828f181a245404683931ec1029e12e908a8123001c00580010122072c0e781cd1c0a345460689ed02e608f4659863f1c86040417c891e812339346ed858d000e002c0008d99040a27b411f823b03a6074414282831c92303454484ed048901be02f923680cf01bc1e58bf480a724cc2f88938806f00349d140019c9a36f400080671c0a014c01b8c77014e392428b861d049632cc34d8090814f39347028c77042e001c005824b1966029c0ed8c0d0642093407d8e4f0a8e16741818f0f0c1618342c0827f1c8606c43b08e3b0f120d9c3a140a79c0a090405340379b7a38147268689006d050e0fb81f4806f38141258cb3006e36641cf869b181900de01b86a080a7019c0298e0480cf00046de8e4d00ce392405d8ddb0e260a04146810318ee0a3c13481431b3206e41118e4f04c6066a0dcccb304c2068e1808e34828708743d28a61122a0ff472141038a2e15540698eb31c9e0e4c024803d050d02ee6de826904aa066a033c001050236f472681d903ba366460685230176376c0338c77043a17dc659907b1ac2393a033c0570aaa393c1e0846a8003001c0058e4d0002381403384ac81230dc46064067800238146de810300ce0244114873f0371019e033800103c1040e03380011c0a36f40f180910452050a000ce4d00ce39246de80070016000463b810303ae3664716821d13da0a1414187130f321d3c3f2821d0a2e13cc2a186950d3e02b45ca85b70b123c9a081cdbd00ce39247268c0d0386390a000c0671c92001c0058e4d0206045c0eb803d1d6636646ed820513da1dac0009358820736f40f2822f008e3b8c20340679c9a019c7028689020505ce14f8e048207019c7028007001639340d184ac814f41ec3344067814e160c2bf869d1b7a001c0058e4d03b207740818d99181a38b463b821d0f32015c4f6874b0e9a0a0c3b7871b02e6002c34a8a6d00ce0b0a053c0070016029c7028e4d090612b663b821713da06dc1204483814e38147268689034738146de824b1966068c04882f90d4102460488e04834739346de8e050496) (ReplayFast.packedGroup 6 0x94a201c2951f710f3e14a82ce879b0a548a143cb80ba423a1cfc05d0ed90dc614a8adc85570a5415542af852a0aba154c29505510d061d984f4860b0a5482942f7852a1122004c29500110bc614a851485df06ac41c42e9852a0b5a16dc2950ccd060e0c1911e85930c048f542a7852a0a9a163c05708050b161718d4a855b160c28d429585e2060a11ac387204643fc7ff41058be204120c1c18302e6060c1748a0e833704cc0cd41c390ba002c45b418385d20d047d1818305d206e64cd800b1421060e17782e903060a544f6418385b60e7c17481b90d7212a416d8235141a070c79385af030508d617489890d7212a416d823504a6114c5568316846b201c2148a03066208d20dcc1b900160bbc4c382db073d06e625481b900ba0b6c16282ef05d227b40cb894d08be49ac3df8811195216942d7803903560b1c80e8a031aba26242b3873b05d20b6c15680b70d0e16c41828a00858b1ae4254805d05b60bbc17489ed032e0b2449f917d08be1efc18b86911022193465480391e3a0b12164c05d05d2065c0dc894d05de0ba44f68f430f7e42e416d873b0ace12a44088ca90b4a0ab417b8371203a0b2416381ab222e280c17485b1097e1a1c5008b1d14090ab61568a02873f0bfc1cf43c5822618ea156c1330e7a060419882ac87830fac538439f84d61dfa1b8c4a91e8600e41e041b985d206e41a0c05d04f32824005899283730ba417c81b905d207564ca800b141506e613c86b905b606e41a08f790c9a4b940ea8316868306e413c86b905b60ba40ad83711e960b6c1778341091d0dc60dc827905d2056c35c800b06e20b6c1cf897487831e8c65441d5a02a203c21682fd0ca506e613c81b905d228340ea827984f23e8c4f2800b05d22a4213cc4a91f460b6c1e2800b05de269c2d58279078227a40ad89db08a63a0c35387bf05fa204499a86d50c9a3c721e0c00b09522dcc4e1800b0782252422e926b0f7e204436a865511ba276a1e0c45d057e0f021e2c2e91f4628421e0cfd724d50e7e1778341868227b21b8c2ef1e860dc44f641d58d7212a416d82ef03a90e760cb8d4c86e31e8c0a341d583aa27b21a0c4a50b564b7c741431789522ada182c3e314090bee88d91df098d0a8e1f485eb1625079e2d5826f0c49060e501864d030621120eac5ab03874b7c93841b58072359a02ecfa300b9061e81d810681e31ec423f879680bb0ba402e842f01e2002c0c38a10835f207c3c8863e830f017423786910d661abc1518187029e40440ea82ba830f03c4005894d00ba03c4348846f0d5e19340f3831105b6061c0058459026628c4507418780ba056c17d80f180ba10bc4c4805d08de079c17790d5078e177c0ad8691220a34040e192811cbd01ae0788bb480bb0ba402e806b00162832035c2f105d2061c035805d0016079c5158a9520762a1c0d78d9512f506be00582db036a16bc66e418785d201ac16d805d03ce06bc0c38d9520760ada0c3c6b90622002c2098457033619549298317026601e440c85590f66105c1988305031a42bc0c3430585fa002c4b88cf512de11b47dd8376835f017400581af20762a120d7c05d00d60b6c0058d95035e25e2035c2e900d6093202ec99705d240ec035805d1b2a23a202ec3050d9e0b6c02e893f136e06bc247405d80ba030a182c2f102e626d2035c2e900d6283414f806b85e240ec0354149a3f230ea035c06b05de0d040f380ed05de27b40a480d3140627b40f38a0f10860c121a0c1e701da034c4f689a9136a02bc28f83058b5e324464692050dc101ae03582c38016266a035c2f105b601aa14ac00b130d0586348816083cf12ec7e181e7052a45ac0c8893b001625320f3c2f1052a079c747846f22d606445068e8f08de0a7e005899683cf3e8c14f82951d1e11bc8b5819100bb40ec16d805d016e0adc0f389da80bb01744c481e713350a7e14a8e8f08de45ac0c8829f13ce002c549429f852a45ac0c88e8f08de0b6c81d82c31f460a7a181c9d5001629f217cc173141d0b0e15b89d8853f05cc0d78a94852b0ba4143c19322d509fe84f907e80b7016c74a41a9895e06a20f3c00b0cba24ea0dac65503cd02a605481b484bb22bc005885284a7281c0058990849b2404124c00b11d108be500800b131507f60ab8bc883e313e48c2413d827a32da0f3cb471f49070e00581c30372266a0e1c00b132906e616d8960835f283c0cd81331311061e5078a01140e280c35c8187014d06a62598a208337115c32a84af146105ce0058998820712dc11a40c3801624ea05dc80f000e33da05bc2b7091d029e257925280d7002c7a78998806300c41eb405d8caa0c2a018c3d5087212242724007940a17c45084001800203b40298f2c800300c40298c0d000e002c00080a7240e376c02e81d3039639246cc802f0176247c48e829503ee08cc3ad8c770e9a194439185b480bb00c400080a7240e36f49ac8e43181a015c053803100a6001c005800100ba39241b584df123e247414a83f503ee08cc63b8651005602dc92d806a80bb00042c892071bb6001c0058b870a5607642a38f071b3218141e783cd017620c448f882f123a0a5434986c507f60fd40fb86ff12d2017471d40bb800e002c141810d0b8e27b2053c03100a63034003800b1966029c6de81d31c9202ec7278e430c2a0dac1e28a6d1d26)) (q (ReplayFast.packedGroup 6 0x465200ec015035644e200dc393015e16bc2ef80d318e5005600d80150dc644545d340158dae21cc00a8107024e1abc28584fd0bc246ec00e88db10ba23342d780b11919007600d832b00ba341c3634015820e049c357801b002a008c00e80cd0de64df446d885d05c6146a00ecbd10037007400d800b0a1e1b8427e86f70d0214143808863004e16148f08e76804f006c37b801d00161b8438081710a1e13f434080e306562d2c401902722461b140ee8e24803b006c005817103ea21540e180e302e235c42f281f51d76034400d800b0dc200540138023003a218c428885510ce0a041b640d18df2006e37b801b1182049c357817100ba005428584fd01a240b40c88dd71ae212ec834907b0bc230ba068c6f700362304093817100ba038c197850b065a13f413381f520321784068828f0479099e00d86f71182049c0b8850b09fa176c5a988ab01a21bfa00dc171003601743708b171b2a1c0405b8655117e049c3578191058907d6663916b0de633ea00dc17100ba143c37084fd0dee1a04195832f04ce006c6b881f509762d4c2918e511be6173c31786af03f638920fac17100ba143c37084fd0dee1a0428580231162049c35781f50bc239446f982091cf5006e133801b06fa038c285832d0a0a180c826401b8036099c1bec50f0dc213f437b86810a1622c42ec8398803705c437b879f0035099e27e86f70726142c13385d902e2143c370868101c60cac28e88bd06fa16a45a58803224633940ee8e1e8a3b13f437b850b0bb2143c37086810733049c4548e7a86fb1b8445f88b3115a4a2445e4281a1063cc467a426783860e4c28786e109fa1bdc340832b0a16398473783991cf617840938b028387038c0b88d711bae0e4c19584fd1006448c8fc862d04cd05c628e887300161bdc43281710e060df40e1828108ba038c93587bd1e9a129493288d285030a046b844a585fe4162140c17101c617ec37b86e10bca1c0c00581c3094a143c27e868106561c044338e610a960bfc140417183861c0c22e800b06fa35c42f286f910aa218413987c902e11be600586f88e071b8444d46eb85be12a614a8e4c86fb147425480e30dd60cb488c81c30a3a1bdc439800b10ca0df443344a98dc2218c00588be894b1bdc25284a911ad1c0637b86e1002a009c011801d10ca218c32a836c8387070c28ec51d020e217237fc1270d5e142c0118c8d052a393410381f51bdd1be637b88648a3b0a5409386af0dee147446d82e30dc22364405850f09fa1a0472846f7909a002c4398fa3162e1bc45a1401b81c6143c19684fd209a006c74a46f38216375a375cfa316851b8658b86e1106a1b8e36b88728dc31b5c439810711151b5e005884c8dab086c6c446cd852a08f218fc31f05b11b1e285802303ea08fa11eca97047a1aba353c6a71a2a372c1048e208d8b339409386af04da09bc41b46bd845a40f211fc23f165e1aba2d8c1310b611abe4c3800b13da041c4fb898700161abc4c3800b1f5a27b235dc05d03220c9a357d03b262a27b22a6c2690a9a194a353cd1503f608546f746a3a5e61a8c6d382091af51a8e100821b1bdd1a6e539800b138d1a2600589c48cf3130433c46879172002c42f466987da0f9c53646678356451a332c0c107161bea331d31b1c4639d43108e6c8cbb3f446d944ed89da383c70b86111c3113b6276861b0c2a3872276c4ed1c21194e5a286190c3e39c22a6c6170c4239a2290c1270de23e6a218c2071b9d0f6610c82071af50c7e40281fb1a250c66679831903f2345a164c2c9041a086c69142c999ce08546784107a25e041a0cac21f1c41041e7df830109aa0a5415a82c907b2065439c831f0c9a19f40e5810726020a9a1ecc427020e114c252852085930c0414a84d52686194c18083cf056a4c0c7dd829505920b4c1ec854d0a3a041c4f588fb13aa12942184657986230cc1068c2c8ca7194c08384530952148674187bf0ace1482329c127052a0c041e79193203a2c42328c6b90855190604e91170b3e128231bc40b097e031c9374609987e3c2c5c7456399e6359c10e8c3a82ef05dc0f78bca872f159c39d936f072e1cf2160c2c10ac6249430489348c4b1a3c84e460f81b6263a1e5d03b07951816260924a8bef053c5e183cf1cca070401b82ee8be71b0c20142c18df20b0200dc01b11962aba160c2c115420fcc554406ba4c630940354281873234ea093c281024d177630d8dfe8b6f01ec8d845b5879e0ad47dd9303260a0f5a2d8c64d0555163674891708b17127424683b9046e0eda2c4c3d307aa0d747874551939e27942d489ea8a9f33e43e3454da3d20504182882d1621148e1db8ad107710c5e171845f062d0dc614a83011fca44841e78371064212645a082270119029e0bd80a68a430b6c18083cf0db64074345451f852a3ba228ec295020e114c2558301056a3a0c3df856705b6072c190451b852a352a28acbc3030510c606d84308853050433b8429100e410227ac1a7055113ce3f0824089db183c70940fb97b234a407d8c3a819f011c06744df8b9a03242a744d9852a4a62263c6bd16ed12b66448c6b0d3e3242241d34d1c5911fe05582e3030111ae1ef8962827b183409e4449852a2e0a216c29516010b06076852085131b341444037852a0b0200bc017006d00fe08a803e880f0a549064253820e) (ReplayFast.packedGroup 6 0x419c74a84e90612064c06187c9035d1f2e18482ff03711f2600582bf132d06be14581af1c5e002c2f747c79fee1ed421c876d14291ee63dc8e108caf1f1c3e4865717b91f26108821517bd1f1e5fe8be3041a30223dcc21b1b01195e10d8bf485731ee432b821305711ee632b8d1d0432339a3dbc05d187e18249c880492015142e2cb852b0bc1123e285848e8f6b0f5c1ea843922511ec61b883ba85af1ad416b47ab96ca2d9c25046379876359c10b8d28894b151c31b44638dde0afc231800b13320c240dc8685094a3f2441182df0f763e643be47a98e860ef213fc751023d02266a08c35043233b202dc05b04fe022202dc05900b51e9e3d386190c3e39e23d3ce6b0c2639b2168c39b05a11c8e48389190666246a0cfce2f18d600ce07f80330a520e6c0cf8ee10e9a002c39180028ca326dc4da89a9135e19444d547a58f4a24741fc8a428f4b0fdc1fa891e829718341fa83e90d12052a28bc3190016145a0a5c14b07d229c23d1c00b12911e7e2578f1488ff04cc6148e9f08fd161682490af0b091b5e4d5827313a51b1e29b86ae89b3032426c46538d8e1ab22a6caf304262dba1c4c3bb077214dc1c485da8a2f145c4e883e51379145e1fd83e9137513b6276854d0c3a194a285c9b3136a142c4db4345852a4152122c2451d7d0cb694e85e083ab048457f811e802b12fc1a2838721fe47d426885c70a2e00549464107879e07bc36b401b83aa041c00d41f783ee0cb2357c1f71de114160fb850482ef05dc357464183ee190233cc6790d5d1e7674486ae8c0b181435746678cce1aba2fbc5f70d5d18260fb86088b17162c35740cb81961aba3ccceb50d5d13ce27986ae824f049c357424583ee09123cbc1f72149136626c86ae89bf137c357478f83ee3a1212ac1f704a91e260fb8fe28a4b07dc292478783ee3f02046c1f7011901560fb80548f0b07dc7b2477f83ee42321e3c1f7078d0a2614486ae813f027c357405180a21aba01bc0370d5d0bbe17786ae889f113c357477d95ae1aba0a8c1f702a107060e086ae8ef707dc76b4185830a1aba3bcca2d0d5d1dd60fb92c88edf07dc834401183ee0042010c1f70041005e0fb80168edb07dc803476b83ee40623b4c1f715f11d8e0fb913e8ec307dc79f473f83ee1cfa3afd2b30d5d1d6e0fb8f688ea707dc6e347058e0a1aba3a8c1f7260d1d3e68486ae8e9707dc784474583ee42c2172c1f705c90a6e0fb829a826b07dc09a474383ee445a1cfc39f0d5d1d0692f86ae8e7b07dc91a46e18dc21aba39cc1f720f51cde0fb8ec68e6b47bc357472b83ee43aa393c1f7230d1c968b186ae8db707dc780455583ee15522e6c1f70b99167e0fb859e8a3b147435745c38b861aba11bc2370d5d08c611886ae837f06fc35742f385e61aba114c2290d5d08ce11986ae845b08b4357422b84561aba113c2270d5d06de0db86ae8b7b16f4357428b85161aba142c2850d5d173e2e786ae8bbf07dc2ef45e183ee178206ac1f701a9090612086ae8bab175435745d38ba61aba2e4c5c90d5d08e611c86ae8bb707dc2ed428385061aba05fc0bf0d5d031606286ae83df07bc3574287925e03b414345d78db61aba1b8c5d70d5d088699786ae81930324357401b932a006c1b88a4c8037290c836873112161cc402e81270d5e0b8c367801b01562564512902718ee088450c430186020f3a2a1c3710a851c8638486b08e3f2d5c38f81fb03f22cc238fcb5b04022cb238cc215190d1c5e18d82ce8e2b1c5c38a8e168e2f07ec10a8dea8e2b08246e247139c7e36441088dfc85930b246a28ce9042234722b9c5730a2518de2ce8512802b005431b4605802a1812333c0150ccd17de00a85f68e1f005457840cb802a032a11ac015046900b600a802c831300540c440bd802a02f2028c01500a10bbe00a82ee889f005422743a5802a0e922bac0150ae90bd600a82f48e1b00547ff470b802a2a62384c0151eed1c1600a8bd28e0700548c04701802a434a37fc0151d791a2e00a868a8df3005497746f7802a3e1a379c015259d112600a84488dc7005488446e1802a3a6236bc0150ff910b600a842c8d8f00543f846c5802a425a35ac0151ddd1a4e00a910e8bff00542ff4681802a400a337c0151ebd180e00a866e8bf7005434945cd802a1fda2e3c0151d55170600a8eac8a970054745451d802a1702289c0150a2500a600a80288a2f005425f840b2545143e6028615180d142e25791508a0b13fc94744fd89fa368c1008dea89fb086c1048d76877f2b445f743999c7a087c63f40b58732364c05a8dfe87330e64106821b1c2d0e666d182151b050df60fd8bda86db385c6ff821f18c10cde09391d70d5d0cbe226843d06f10cb6763823e8657280c005898c834b06941df812700160cda18cd1b714d629e41f28a88858b2cfc57a820f16e1099e6448da5040637b2125c36b0a2e418a11dc2fd024e08ec35741c3838608042e341c39b32081c625409181223664625821f1b4d02460e180911c99070e10d81c284770c640faccf30402345a0e1c219191905c659a8b370941038e0b880e303860f841f58aa88387092c0b8c78f02e20fa41f6892a82e31e3c49484011549038e55886b507ee2a9a069c0391aad03462e686ae819b345c6798203187502c60d581a724564574357402784762e3c357402389ee))) (q (q (ReplayFast.packedGroup 6 0xe3212ac4f50e4109263e58988848306ac25242398b7a0a220bbc2f302ed07be25c825280a3102c02841ed8c5e09520d9c5e70035067e82a82388337002c4c74181a1aa06020c3c48d09160ba20c0c6ef04923654161903b1b2a1bbc0058309002a017425e881d247624ec1958997109608bc2f781b3057e1a1471d8e5b07b6263c1e6801d0e1637843e5839f0dce07ec2d04105893602ee95a84e280f330fc12040458cb2243200ac0451d8600544868015033e011403c90a911d901e6022801500f207bc05d818102aa04120c0c19b05c6049c12640bb802a067c02283cb2152248200ac1ef04d612ec816819f00f2055476183cb050e02dc4c482f91f4612ec816819f10e20a440c38015140a1ae425b82e3030204c405d84f083030b8c35c84b70976017424288210e7620440c086d9014a16940f64287897640b40cf83cb141e09ac25d902d03de067c03c898903360b8c0c3426b897640b40cf8ec3141907be0228fa312223e8c25d902d037107b61de87430479067e7d18ec3079609ac03c41878b9e136209fc4af0bad01e603c8045033e01e406181ec80f301147d184bb1d860f2c02e8127119204fc0c388e711be2394471865505c601e417e911c83db2534022819fa3fa09320b9d06117b9058e02e82ce808b03b425d8045070e409c14381271d1e40ec21c8e951fd21cac868405b870e12ec02d41059d860adc0c381ec820727040058a6e808b0f2c0228adb01da039c0818fa309760f2c5598f9719760f9c55141038206011425d83cb141e28d4093813f1f2e09b44ae81051439040e1e5804502e501de14281b700ee48b2022c0ed1f4612ec761805d09c6409c2388163008a040c4ad8a1b0cb203b40738a3307ce32bc65182e303f604144f4410381da058c25d84e308e2409c07381031d4e32ec4a983e7129d058e25d84e308e245ac09381928207040c25d84e308e240ec0768ec3016e061432a847f04da03b430780e72295040e25d84e308e245ac07687d481c3018c01440a7814e2cb459c82151661029e053820d04362da2053cb7f04222d6a04fcabf16ae2dfc1028b30808b12ec3a18523008a025c0248646808b1d0c25d83bd0ef63a3c236846502c500ce01984bb030a0e1c0938e8f08721daa019c01d008a029c503801d008a262425c8ebb003a011431182971406027c238803300ba0c440dc82f9049a0b7435c81411e0a19fc212866d0662040c0f7819f0cce20841ae91f50bf21e541c183d7074648fc7f380e0814f029c14bc09f008a00cc00e902f1419029e022862305f2011400e8ebb00ba029c0dc413785fa1452053c6b91312280c09b819f1042159c40880a71f4d067e342905721060bf42f28324826f1ae434284cd1f620e540f7882120ae420c17e85e505a63f6204fc137003a01140c98033013e24020b5c4892569027e142816b013a4c0c91f809e82d72edc8b991ac826f01140c987430ed6032e21c84ea808b00cc02e81270e861dac21c835f09d63fdc271854907aa1674022831b1f5101869c88090808b4e4431f85e10a6e475a019c033024e1d0c81d876b08720d7c2758549031e0f5439b91c10a3100ce01986310f6a061404e8489052d00ce3118ebb00ba00cc0308045013a3fa42798f0705a10116022819f07a50116019805d0c460184065843909d6064c22684f3001e09048b8804502d503861f9822e81973aec78387b480c3142c3db40338c46007475d805d231606dc3a181db0ed60d7c1ab87591a0e15241ea806b1e0e246c49088ed0e4616bc1718e38803b032c04e801d006604dc0708061210a050c7f4805d061e06dc279430f8196027400e803301c201848428143050904de065809d003a00cc0708061210a050c9818309247e089c115813705a30a5c0cfc489030b138c30084e8826f3aec78381e2803b0074065809d09760e1c0c2877b204500ce379828b08c604dc81d80ed0196365437c810f103e00741e1805d033e06dc019419f9c8638541878e30806718340198e0d1c76366c187819e806718340198d8917fe319c01d852906ce0b42019c0331b320c3c6c64033833e00cc1878c768df33aec824904b05851bce06587430ed610e4379811309d51bce065809d0e4d144635a86f288c7032c04e84630e721dec31a44638516118c115863e88c7032c23184eb0516043c0f4446380ba007414587251d7611bc23882c2826f032c00e809d03562d740a18137021e42ba09bc28b16ba11b475d805d1fce200c37c8511009e0904783938a803b032c615801d08da0d5c4018049204e198487c810b0bc500760658c2b0612007425d83870a46012409b86a11d664cac0658387260612ec29185e3264e078a09bc10b01921ce45cd401d8196027477e810b209641246158ebb003a031402287430ed624c4161401d8196027477e810b2096412406f8c2b1d7600741618471026d0b0e005893b04d7002c18484630371032e3e3817301961d0c1ea82c31d761f2c2f286b905be09ac3e642c39d760b0a065c3091d76032c0dc41af82621d02065cebb0f9606bc1ab87c700160c24065879920761ed42f28cb51042159c4cc832b132233d41174799a1aa0a7a065c1af06be10e418481ab09760e1c7bf8799030a064c73280ca8f9306fc12041af87a612240d784e288c7118c4cb41af88e2119423683d30912) (ReplayFast.packedGroup 6 0x2fcc0fd8bfe8d4f10cc27783651c3607ec6f644ef9c1a07ec6f044339c2a07ec6f440a381463e8c480800b09dd065614a819508661a9a372c2951819161e14a8e04882b0a546058c05175a161c20a46d9852a36f235dc2951b3119fe02487968cdb0d9c1cd8f1b263119a600589b88cbf058c00a8cc086fb0a541be91ae83ab1ce40ea45c5852a0a942e291d686fb0a541be820d0426311232ec295081e1c7c0d585970a25171614a82a5163514660048faa826b172c068804701aa025428c80092722069c2e2831d0b023fec04291dd11aa04d41ac868084030a5459e8201170d196e086811700c507f666181fd1a35196614a8da11c8608046f44653852a350a18fc295063d189614a86a6855f0a5415786a285930a540cc82c8855f024404b877f055d188e14a86e485a30a54168461d8aaa18e2305c2950d45180e14a82c88c030a5465f4091852a0242193c3271bde087c62c4327840e0c9a2fec295032917ee1fc83f7148517be3b292c283f3345c67981f91a51176630f8d288a1b37f484a8e0289ff13fc28685d909ad10ee21d90e88023005400845338a66179a2cfc01f0e86167c0ba84a08bcf165c2ed44f78c96144a0cac4f7032917761098c888a8338341098c7c844b1504112821f0412314a02ac5bf00aa19cc32945d784262eca2dec215043e2eaa2d7c1fb17e116862d0861f0bb9168671e861d1bf9152656a8b1504262c62290c81320521cba28cc5cb008914560b78e6c8a170a2c31f450184f20fd419544fd818a1f2227bc4f7042f085c10984a889ef323410a84f1852a31da277c18111f906d60ce81b489b30da473344558f4e388471186111c2903c605684b508aa2e6419980f080db00bc036920889af069c0d58026878f26c44d483df13550c0e0a9800b078d040e18183e50205133638987b9042a08346ce437d86fa317a0d6c66914f60ffc5344041808206b225cc0470f2d07960f2869a894b368410c8c8488ff1a4423786b288d317ec37e4431886212b2231ce33043e31aa21ec21915e510966d48df10406323a1f7c09701a90f6624183cd041237b21ebc2071a2d0f3696c83cb9cf61a7c739408f83ba1aca02ec05d0cb50186030808f042608645964161829e42f415381cd02c10e8e08c829c872b072c60d431d8882110c15d843f086a073c0e6837e85e710fc21a924885db002c4e6429385262b94576821515c10a4e1498d6916b50a4e109821f16d106460ec86b28317084c82e40618526023a029c3f5080223c2022c295024e014c030804520a9038e62b80e318c901160308045063a1c5a071c1fb18e901860718061008a0644093818b11f2165c1798127265217820c5c0e3031612f409384cf00a6063e579808c80c3018405191e48317165c09385e10a6e14cc15780e30b2e049c2f085330a6a2d54022818f23821dea071c597008a014c09380e305da0c742f085370475038e0c580e2866f2cf459f84a085272b841068ad881c70a4c02991e5066e165c09385df1f264c8c299852b23ca1da4029920726520e5447c8f0f01c632121cac483095a08646c68dab0d3e3692149c5970526049c99186f10bc10e0e1c182130c42185c720438386fa185470182191b0d0df66fe82191b010a4e14982ed0a6e014c14683368527014c09385df052614dc15cc12704770a548eb4045852a08ec2cb81270cbe178429b8053057208ec2cb81270cbe1784299852b0bbe014c149862f240e1d0c1ea9329024e4a7c47c804484a308346214045808a307211dc127052a014c82a812700a60a344e58c3a80a7049c0299391022a045c26b4053824e4e4414a823b12fa011c3b7828d0d760df429082510b22014c31e81cf070607ec32e8e22870736bc65282651be10df6093823b0a6e0a543b481270042011c06a809512fa170211dcad1024e0c8c14a81272722046411d4323852a35e20b9c173041a0df45ee423b84760c8a178c50109ee0bc2192cb21161e086c58c412d882204b43b242f188d20952160c2f10119038e0718e9305810c866778c370432350a187cced1aae086c6a040e1888610fc20880e080c710e421e806286130fbc16ec2dd0412086c6ba42dd9bca08046ce42259902081c6f241c3844a0c220acc1c31b9d0186093806102b21aec9c8415980c2049c02e91d680c31cc4051869d024e017403085df0ed23e4c16e92570f0a1d2c9c5859701ce4e440ac830e8613308460f82011845056618480ab81560562184c1b311d2183c65e42dd824e01849c880a300ba0c2491c82dc8613049c8d98325024d0b7609380a300c2177c9c884bd00ba133c24184ad0dce125c093808d06110186093805d00c109163a18b2a847b13f427740a38146017416e41638b2e14dc2f040a382c608f402e83210322005409383830066028c2cb877b014243dc166838d0bc20914295863c871b12f421b8ff68707064400a8127272201740b19054847b064400a81272722017411e80330c763f342ce90f70c15058e18d816303960ad20b1c163032200540939391031e017481d80910ef6470415341638636058a193c20919190c96184830f83863162184c3d9024d0bce25e8127099e2c8c600808c85bb0a3c19341959c0a065463341f583ea352a168cd4b1ace086c679429781da4e42144c01527210a1e8648ff30c4a17f4301426b8406)) (q (ReplayFast.packedGroup 6 0xecc1d88015013e029c350862503b2072c0eb8183007219dc15690dc807314f402481b50d62166421d872f08521cac01c41b58afe09520c1c045053e08841528967036900e6022819d00720c4c64d8cfe814f027c35083b30c4a027c2b283b303b2029c110829e814f027c2b2807b054a192420e884b0305027e1d980490c120ecc0248eb30c1501ee1d983ab00920ec421b84a1087e10442058325013e029c0d58097055e00a486e807b21e5029e25080a7064b102c18e872e814f0ecc05381190649128602283ab0762002425048639d4647ea430c083045d05ce0b9885f86f608ba42ec48909361ba22b9c66f0d5a438c2b9484f9ac635741b28d5280b708bc1ff805a810f021c117429f853e213a42dd029045d213e0228a0c80b703b4117805b25fd210e1c390e7045d20ce36186e88fff0a2c31d471f837e01e2083c107266904fe22c813e8e270fe44b4468f850a18fa345c2ff04e24e1a117c045045d0a76022829c8cd301140ce40f1826603c22bcc6c305ad15363cb871306ce1fda0b9c84310660dac0b986708a671ffc37283670a0d0f06022819d0a35079602281e507ee0f0228bc04510b5106629985790bcd0fd638f8edb25b50e6e0228a6707ea0fec3344319808a0c6428b800b137e274c1f18a42864f171c35a866705d10c0611d8045001214ec1a285fd0bce165c26186dd0ec20a362a687a682ff0e6c0bf8418824f1d0c17440458d1601141468127051f1bcc105418f89860a3c0c787b885731b0c568884f27210116022868b024e182c345812710ba0114347428f90be004a022c68b024e0114193828f0a660aa2147c301051e1a2c15c4045808a130c345801305ee049c180885f811a063c3d3432790be0c0656883008417218410583270d75082e105923090c3161c1058e2090bf1a2c37c812690bb025c3bf82a68d3f06ac37c468f824e1a2c04843d9a72202421e6c6ad0d661a3c33742cf893a0ba2110c483079a0884167869f07b114361038dc882a3128436e8150852b0a542864549852a15222d0c2950b41015614a805489ff0a5427f44fd852a13f242dc2951c01070e14a81c287b30a541ec4855852a4aea1e6c2950799038e14a80e289af0a5426b4173852a05ca030c29500c1029e14a80a687070a541c14853852a46ca0acc29502b1089614a822490a30a548ec4321852a0c82187c295061d022614a8088864b0a54192409f852a027a033c29500cd068e14a81a28caf0a5432b423d852a08f2184c29506110b5e14a82d6909f0a547e74671852a19c2266c295099907de14a81f687330a541cc40b5852a02d21b6c29506d9143e14a850e81630a540584679852a19e2302c2950c09182614a86088e1f0a5438744f3852a13ca241c2950905137e14a84de80cb0a54032456b852a15aa123c295048d0b6614a82d885a70a54169484d852a311a425c2951795210e14a8d54907b0a545a0483b852a35f203cc29500f120e614a8afc906f0a5489b46e3852a1b8a41ac29523a520ce14a91d490630a5459d42d5852a0b52417c2952265067e14a819e905b0a547d445c1852a1702415c295189920a614a8d6e903f0a54599481b852a2b9a406c29518e1202e14a8db8900f0a546364805852a32b23ffc2951c751ff614a8c028ff30a546e847f7852a37ea3fac2951a7d1fce14a8db48dd30a5437447f1852a32ba3f3c2951c811f9614a8e028fc70a5460547e1852a391a3efc29518e91f7614a8e4e8fb70a546a347d9852a2cc23ebc2951b2d1f5614a8d728fa70a546c7423f852a08fa3e8c29517bd009e14a80268f9f0a5466a47cd852a33123e5c29516991f2614a8b7c8f8f0a545bd47b9852a2e2a3dbc29519b11e9e14a8b868f330a5471e4797852a37f23cac2951b6d1e1614a8c6e8e630a546194725852a2f92391c295179d1c8614a8d348e270a545fa470b852a32c237ec295193d1b9e14a8c228dab0a546e94687852a342a335c2951b59196e14a8c508bdb0a546ed45c5852a37622d7c2951771152e14a8c968a0f0a5472144f5852a39221d1c2951c590d8614a8cb2865f0a5471a4327842212a218dc31b0b5e2ff218dc209042a2f9a182c5bd17f90a4e14a8292859f08246f94221852a4b62105c2150da9080614a8327041507d66f482071909057e14a84c30d02057c33586e682bf0a54340854b1f9d051634f8df280270a5400981f50441004e00984c30e163c641108295054e0b3c18d85c4819b0a540fa401382be004a012c1970199004e14a82211af21bf41d186a3044208043438013052a47441d9811702320dec8b580f50cb20fec43a4013852a0804351802500261bf41d182210a0e077427a83050cfa05148e883b302320cbc7cf4201852a1bf41d185bf0d460bdc11084c30d861b9c37f91d104020eb41d98713018e045c08c8ef90cb245ac35a83610bda074c32d801b06f2145a2f6c2950cb246fc1bd8319001617b237ec2950d46088414e8d788c03046430043a3852a1a8c013823f04420e8c14a86fc8d470a5411085cb0d451c7e1c392c48e2f0a546a04713818e470c21f81888e170a5435182208dfb32fc110420184022d5a000c29500011be614a91d08de70a5462a418f852a47443bd80a10e86130c361833704322bd40c746f19bda081c64442c1872a14dc16085e68ddf10cc277c4ef06ce) (q (ReplayFast.packedGroup 6 0x88c082803f00220a440224223802200fc0828015097218d402282230401011631c87390d9900960228024859301141644407808a14621ebc0450a010c0e0228302835b01140d64103808a040a1e3c045078d0f36022869687970114328432b808a0caa13cc04504f10f0602286d6873b01143d2414b808a052a07ac04501e90e46022869a84930114124438f808a0e720dcc04503710be602282f8827b011409e4007808a001a12ec04504b90cde0228694864b01145074275808a09d2189c04508f10c46022831085d70114175430d808a21120a9c04502a505a60228168833301140cc42d5808a21c20cbc045032d0b4e0228a70859f011453a42cd808a29ca15bc04512350ab602289aa854f011453f42a1808a25ca126c0451409092e0228a78848b01144b84229808a25da110c04512f5075602289ae836b01144d4419d808a26da0cac0451311064e0228a08832301145054185808a2532082c03f002218fc022810505160612082c1d7039604140d381bb09c61ed421c80630eda0b5a067c0110c7d00fe00a803f01760e3c0c880a303b60764067806a832300fc05d849d0936005414881db023e25f4174403f8a62069c0088015007e17d4318839109d2060c06f810b0d9a1ce427e85108307138c23884e902eb01140c9403f82ea00fc019417582ea00440ec86cc82eb00fc00a8047233d00fe008803f0c7505ce02380d482d710442cf8228807f044c2744011802218b43da803f01a21b0c7fb875108720b3c1e8403f82d600fc008862d1d760bf400a903b0a5605d484283d10bc2122424d849d09c60ba4238801d008a1d04098829f02e602da0bac045007e00443168ebb02d60bf481d85a50872138c245848d030e20e414f801d003e00cc24787411b2a0adc098817383724a4c17c416ba0ce1224245848d10720ba4008862d07a2112c8fa852b0b2e19bc0b5403f905a00fa0b5c01f0c96199a037ce5306ce395201fc0110c5a138c21c82d307a1004602280110c5e1ed4903803f0226001416a8184807f13ac27484390541004600881e9007e12342438011233618f42fc85910a6e06442e0403f8022466c31e85911fce005481d879109c610d421c816b09f600fc0c89221008a138c21c84e923361b2c0c282e9093a05d41e9870100de0d140df403f8022005431e84e3087210d4274803f099e078c0b98ad105960b345b1811f006505ce0cf806f07a6126c167416b8bf216440b9403f8c7a17e42c8801500223f9c81d8791007e05ac27184391bba05ce38285130eda14dc0b9416b897a1234245803f0c7a17e441c82d50e0a197c0ce40f187e603c201fc0110c7a0f3c20784fb0b2206440f4403182120454018401182d6060c01f81a7046e0a240088703022a032c5654183807a00542e48289022a13ac06a8439159505ae0b58183032a0a14019819e832b06dc0c1c015036a060c0d381d70c7a16442fc85cd032a17820c1c1b5002a07543178591033e01840c141b58a6e06d40eac7b50c7a481c37c41b58a6e067200fc59702861d44007801f0f0505ae0b585370b9206743da81110c79067631786f282d700540b581a703ae18f42c885f90a2606542f081b6832b069c35f84bd0dfe3dd20c8c0150456060e0c185e082d740ec00a91231b2a30642d28ebb00f6043c08d87b51b0a02c40cf85e50b22144c00e840f030617840b5844f08de19bc3554183899e034425e808c82d7011405b829f03720be404fc6850caa12bc047c6b916b2424a03dc84f045d00fe01f8109022a13ac0b584e8807f40ec00a912300f643ec01f82a680f740ec00a912326e900e6022824c801300e42dd83b3005a002424f8493093212343b08344807300b42fe802d0072009c2aa863a807300b40ca863a805b002401c8049012a00b201cc0390abe002201cc0390012127c2498499091a00541d985bb0c661d8403d81d70522023c022829f028a0a944b381970782026e1eb8c3a811f15941e6407b8926126424f848d0ec21be201cc1a7035600e40d381ab0c1500e61d986f8805b0a44323402b89ae0ecc0584009805600b401c8045064a00243b24039805600b401c8182805b00ac2dd8535007200b403d86f303221a7c38485c7054e013404d808f013d064601680390d3e00ac29a802d0b96171c15484071ed501ee319807a805b00ac29a8039002a0644148819d0c7a15b40168344833b011414881d506890646015853500720644397819d068a0b34216418b895a062c241419d834e16040e581d70c5e06742e34145895a120c1038431028a1bc20cec5571ded064601583af0072005419d822f032207640eb81b5224a3f2c022829f033a4a7a0dac045054a259c0da41918922125c0c88344836b06746b18bd906d635720c8c245085900ae0da802b0afe1594850863f032219dc0eb843b0e5d00ae01c81b50c1a17f40e581d903ae088427886d90dca13d42548507005603f41254221808a06d401c85611fd617f40ec8635053e002419284630442080439b87390b3a3fbc25f872f1ed63a5c1864221895a087c1e541b5807202420c1c18315ea2cfc10c87b883070ea4053c091075e1d9419b843d0f4d026e239809a813f15a477b842080f71bcc2b0403980720ecc148807b0a7a14bc30e802680f70ecc01c807b052218fc2b6802d0c4900e603d8491092e) (ReplayFast.packedGroup 6 0x68e00b81a3000207fc3f3836b0fc107fe00d85e302264b6c7d181b38366002c09e41a38346005a0acc00d0a6a1abc0d48065002e05640d1c1a30fc60764287801a82b3019c00685df067608bc1d785350d5e487409481a900ca005c0ff81d902b107fe00b81ff03963dbc00085e300360a7c089855d0fc2202c132870a83ff20c41b582668353019c29a8017001a2c1419d83a90bce097c903840b011a133c269808d0b120c643e44067801a019429a80670e5e0d3c1a4800f009a0ebc1d4877b02b308bc00b88310026068c1b587530d5e099c0f8842503a605640d481ff0cd6080c41541ff84b2196c3e780fd058e149c2e286a91d1e00020d4c7d504b220a20c8c81b0f96080c40f4067801a019c1d780e682530034094414b8052018c4204129853a005a081c43f081e1a4c1bf406780ce003600b86330019024e148803880cb005c1d9834100ca019c31988d480cf177c12f80e680cb0d4420583410766012429a8017088a0d641b7800d0bbe1cf412f86810ee9005e032801700ce01241d983410a6a0d44233802101aa025404c8103012611141ac836f01ee3eac11141038bbe1da434084068127019400b806707664e441a0835108ce4a5a033c06701260002074c14b07220f7c072c24b0016274205acad10025024e033801b02aa024c2b88547045e03942a6409382aa019c00b809308da11bc92b4093802e019c7478ff70bbd019e094801700ca00e403380930ec61bca00bc017007209b42c34017895201940c8827f003606a42d08547016a031c06081ff0a5e4c9c1d880e9095216840d485470b56135c1d28677002e0a04081826f0f2d07fe13f8533045d02d60c8801b04fe08bc2548065016a07fc3ac861f0a9909fe0c8827f09510a063408fd283ff12a43cb84cd03fe25f436a427f8002409c2368ff70605064613f8009025314cc7fd822e816b08bc0328657099a06441b58129016909fe0328263851e25f431241918cae12a40c8854c80cb01942fe415385da054a12fc4bd0001088e3e085e081ef122c2c98681065901961a2827f00c9039e7cb800081cb141c30c87dc80cb019401c400d852205543068285005a0034117875901ca003c02480e70ef6214a073c4a910ee07dc426836b044503963ac90fd209e0aba006c155050a00b401c80f70cfe15ac00691a501cd003612f800d001e0394008872d0cd1097e40992c30e0e14e415740f780721b9428380f706c108ce0028291007213d437286d90a0e03dc07e836b00ae0d84278809320661d543ab871b0eee0e0498b87b709521dfc11942458e4a1f8c13285ae844710543e840058db218c43ee826506c2146c0028263065d084609091ad007106a60d4861f0c221f920d4c7970c261f9a0cdc54b04be1a1a0c8c4cd04220d9c3e94179862606420b9c7170fea0d943294157999a085439087cd02ae1c8a0aac37b0ce208ba097c2ad07ca0f1c1f4822f20520752044c01b045e045c088811b0506077419080250ac602242ae874306320a7c1e985890d1a10e414384188213178c290410586d208ba030c19f058a018404640f380f2486c0cf40cf86ae08ba065c5ab0dd502de236822e81473e5c117409d873a0b3415b8401059d016602c80430e1d023e0cd824c80ff0cdc1f980459392002c167403f9286002c1224033857a00cc07980ff195500ce3528cba8063275c00582a6803b023c25983110369004600a8ebb002200fc0228033014601fc00e809d051601e40848031022a1794824904b053e02dc1e9848902e502de14f85e306ae08bc192832b0372094c186810502f1027601980a3002200fc022807f002a1e1c3a180790ed6046c065407f804e045c11f403380fe08bc0768045007e004400a803308da0d5c330858c80ff03b404e801d00fd027601f8011004e08fc144828480ff0d8c076807f02aa011401f8011002a02dc9ba828500f101fe0768045007e004400a809d016e01fa019c033047d01fe03f828509e502de01f80110512024204ec36301da4dd4122807907e60baa022c333045e027481d8045003a3aec00a812f087211bc238876d053e02dc50a80cf0ab206e40d482f8819f04bc21c83c5019d06a60d486550d0a0a02097c333013a40ec022803f00220054097812b0c62088c1458032844708bc0fb884d10ee003c1b5836506961ff45f08219175d04be022841d09c6122c24680330022011404e803f00f215542fa8a1506be11342fc903b003a06ac75d86e11b2a147c17e812f0ae604c405b822305f1107601f8011078a01e420e84e309d61224376441d806601121e2c09d008a1db41424333813a40ec01f8011002a0d5c236880310b23cac0248078813b011404e803285d721dc142428190022e441998245026606d204ec011013a12241ea83c5013a1224873822f097a128c81d8045003a004475d801520920a7c192832b037207bc175830d19ea1a143d78801102a15645a48734813b0044022803f013a1d0c3ff4223853e4a4c0dc409d87a20f5421c84e50226042c03c4045807e004411f8027002a0114300828a808b4e44142403f807e061c0198223008a004414886cd023e027439381b6844700440ed81d70c7d011600a897d030e00fe0c18045007e004428541738bc63ae4117832b03720be41408252820b3cc48414045820a005411180dd02e6))))) (q (q (q (ReplayFast.packedGroup 6 0x11414e85cb005a160453183bb06f60e2c3c440538dba029a022c81d00a602949c880390066011494a829f01560274084839104ba0fac4e2872d0dc600fc51582bf0d15042601c8033015e0f841fb810901c902ae0229391007200cc00580ab03ca0426268872d16ba19a456a914d0d861d82029c0a5272200e4019881d008a014c00580ab03ca2bcc2788af50e5a0234334809a80a72074052803900a602760da83f703a9014e052881d008a4e4401c803300a602bc5798af5011a2de437c88130315014e94a829f072209741f584dd138a28ac396868b057e00fa022c039013a17ec005839100a60112054c3ed07f204ec00582d2814b00cc7cb80a88067130c25e80a5026a00cc054c291021100ce01984c1098607fc40980a504060824054822f043a0d940f88205042e1fda10ec36d042e1c6440640a9898602940ff84c1102600cc10180a9026a122425e82090c6e043c83a80e9043718fc00d42098066130c05281ff0982204c10180a9026a25f408a831e815300041bd822f041225f40548714840700cc26084c303fe204c05281db040608bc1318209800208141b383050b7a175a102c1f1042e087c705420383fe04d426084c31026029425e8ffb021104d601984c1098607fc40980a5097a00e49c88169045e062c2fe40338982130c0ff8813014a12f409a8039272205a411780330317075c3a3403380720d148f280330b0218f2019c3450e7200ca0b4c3fd07e60e4209ac1ff0a6e1b7c26180a5097a122409a8169068a479494a829f0406076c0c542038a6e00340b4c2910536006c07490e702d104d60ff85370dbe13042618813014a12f4244804712fa1dbc1019295026a0a7c1178291040a076c3538482840b13bc000420380361d141ea80e883ff07fc36f82a883ff029425e84c30912082c1ec8291003603a40b490e720ea42fc08681f682d308bc1cd83f1072102960b480a5098607fc2838213094a07d470a85370396481c14d8dbe83ff05a4052887b10ee075c0b48001043e39aa0b4c4c3190a13040b4822f21c2396c28381ff0cb210cc0ec81d709b2305a0ffcad10a0e39ac41b821b12fa3682069c11901a505a664281ff0986080c3c381688407000464281ff09860a3c4be843283ff130c9c884c10522045c0ff835106f607642958b050cb107fe9c88117023207fc1bd81d9061d07fe9c881170002204c02483ef05b907c662e8c7b042a201a0a2d39b028a0a7a082cc79176231fc1bd810482d310cc2834141828205a20f6cf670d59070e07681988353084c10c8d7e834711d4117419b8b8e0b5a0c8c66f0e1213da0accddd0e1d01be0378c0e82a734a46ae86211ac504ee1fc83ed1389030e0618184825b355c6ac86131a3d04a66ae85d91acd04261eb801a81cf1fc43f382650f29036660a8e5881530dac1b28c1104122faa033d1cb0a350196574821902e1017617c82e30329005e70383691c1d003608f80058ea20d12000c001002e00140ec8154800b005c02e80050256019c318800d05b2046400b80050c620a72006c52b025100160008155002e00340e980050539003600b805d021a074c122800d002e017456881d3021a000403280a9100a09943f940a98952046408687170ee2152a032c01701b20172006c05d002e019400680a9053a036608c87da81530194006801701b20a72017c02f0a520d9c05440d980ba005c08681190335019635d84a9040a17b202ec065025a036437e805d0faa039c12b882881cf00040aa81d3002d0176084859700ca03643ec881f0002039c0aa805d0eb50366000815501b2042400b87430b2e039c000875b1daa1d2a06cc0d90dca04b403281c3040600043fc8529191619b4418412d8212005c90380d901ce019414e8113272d036600b80d90dce039c14e81130e6104a63a280130d5d03663728001100e042400b81550f0a0d9c11780d903a6160c41581ed04ca1f7a084c0e70dca00040328c8b002e12a4084815510ee1ccc1b3878d0e3a04a40e9829d105603b477a412989521ccc3c6871d06ce087407e81d30b6620a2084c807043a1f4a073c065001a0242033c00102a90196000815503b2005a02ec25f01190006033801700ca000404881cb00b9000600b80010539019e000801700ce00b414e406780024e4202ec2330745000600b829100ca005c00d805d0092046400085e30212019c29788570756111a033c4a9107604ac184861b04790176032805d0c460194254801b0b5a16ac0a980e7047e12a443b861b0c222134033852f0a8e07dc757800f217e3b9202ec06501220194254801b0b5616b402e815301cf000481386450e5d017629c805d009e19f48ee80e721b50176032812900ba0002094c065047e006c29284a910ee1844033c7df043a1f5a032c13b0a6a00340949323025a06a403380650036056402683431f0a08bc0f8829f0aba099a0acc00d025204b412f80e721f904ee0968535001a04a439e87690d02091a094c00d025a04a40d4806700ca14d400b833b068e004c2df822f084e076433e801b02b2107c09d8255053e15743cc81911fee065a0c8c1a7023a0424380831882b308bc7c292ab053e065c2ae8652825b04a40d48067001a019429a80170bbe487428286af0bb60cec1a38593045e05640d181d9032220c409681ff20760c620ffc70107a9) (ReplayFast.packedGroup 6 0xf7c1c284b50d720b84235817d0f2501c6348846f015a006c833901b045e3df4359864d0ab201c40f740ad865602b47d1801b0786002c09e816f016b409c73683e5045d02b600a832a8103020401c40958d6e1ae417c800d073d01fe1f0916e80d7036c1f080ad190a25ac65d4061801a285202ad2950035014e747832a80930b8c0004033801a1a04019403d801a1812019c51d219900b60358021823e00e200cc1b30035004e02188510be62de460c400d80a60bdc03f8ad1004200f40068039003200cc02481090b96004c2e883b3075a076c17b802d0c8e025402a8151053e006c13d905c805b076c21f831d16ae2b4c1e9822f005a09dc0fd81ad0f8d00b624c849716be2d841b287aa804300840068033030500860168021001a018405a939080c300840068019059100b6010801900c1008600680d90d4203640108033005a4794419402d80420064019802c81b300641a281a7001a00640de862527220ecc2df815f014a140c117869306f50086010805280f71d449c94049801a4e42010c5cb001a4e4417b807e801b00640198053001a0084058807b0091035602786b50bdd01260108019068a012400c802100a600cc8f2802d86023dea010c05300420d04117802d022a0064069cad1014b1bbc000407b8b7215b42ba404980321bcc0294021801a15c4029800d0a560084084815e80430064029800d0a5601ec02482f7004101ee18e865c8043006405280208093014c006852b00321a040d3828e804300cc3ba400d80a600b4006811500f60d041d98351009214d446a8c69088a0d640108467006603dc3ba408d97da0d941b58bea8113378c6ef836717dd01ee016800d022a000400c801703f60dec117805300f60224046836715a2378a046cad11bbd022608a800103f60efa03dc115000207ec1bd822f00f60d941b58ad117d501ee08a8ad117d9005e1bd822f00f6022400b8bf881130d941b58bf680f70dec046822e80cb01940d4825118b9019640387d3041e1fda006c019001a0186019806100a50036032808500a60064006406580f6133c02980190066138c21a806480f701ec0cb802c80f708bc00c842701021cbc00080890a820da403d408d9c1e2fec1b38e088113386c2ee84f480f72ffc1098bb4805b0064016831f005a022403d801912fa180a03dc02d0032082c03d90cf054a0594061815703f901ee01680190112030426b8703063e006410582f7006605aa016c08900f603043bd807b01120ecc01680190026076c0408085045e45ac353851680f70224016803d0d7a023429b80850032076c900807a811b0064191402d811200b404640a5808e0a3a046c089011a0d04117800100321bba046c089003202341d980490e520352046c089005a0dec00c808d0d821afc19181a70d2502361bd852b011200cc04681a7014a15c40af40a5863a0382050c20d19d5026e677820d1a410266676820d1a3d023600c81f88113006431b801900660bdc9c98549011901fe00c8033051a01960468344808b3b3c397404186f60104117402d812e1dea00cc033008a0a440328019272214fc2e5802d01320eda00cc06503ae000400c81f50d861d0c0328019006601fc86686fb0a760224027867d0e0d02260ec809b03ae00040c58105045e087c06c407f80320114148806503ae305c36181d90b96481c12380a080cb01141488019006601fc36180890dd201942834089808a0a4415c407f8d464e444184045853a0114044801901a60892022c089014a004c0ec8045014a022400981d700320dec1d9807e808b08bc05281090032006c022805524460a7a022c089008a029605281bb01dd040e0cb8d0f040e30d2077c0a50a6e0e54019873d0ed21a0407081d701de091c0c580a481df07640448019045e0d3402040e1808e0bdc3ba40a58112006432c40a18072062c082822f01de2eea04dc3991cc5022604480330d862b4437440898066014c16080330d86014c0448001003201963bd80a10d861d0c019817100ca0864575808c81131d0c3bd80a1086e0a740d5811b03ae021404084e5011101fe0fa8000808300040208105040e2fb2020c79918fe081c6f14019808201fc00c80150539006603f8019045e010401c83e707fe0ff401985430b9600b430380e480ff00641178041007205a400c822f008200e41f383f307fe01fc0088062808301041488019045e006c1f8832a80c71a2416940418082014e0198832808b076400940418d860064019804500a61264249849d00c645ac81d811921a23b54027804080c7042414880190066018c06381890631018e00c8ed5031e19f43974053808a042403184d112ca4b1c1c38411072a1c340298ed480c70a4400c8319024e0e32022c0331ee901060468012803301140528291010a0bdc07080190082004c0ec837b07520ecc29e8395006605440a24041814a021402280e1002607641bd80190766072c000810905ea16dc03181130135006602280e1014a199400c85610abe0ba200cc04501c2004c052808503b201040e58109021a052c00c857881c30114052808505ee042401987430a460cfc09a84350886110421f82f3020611440e985970cca038209ac04500661d0c052829100360bdc084859f011a08d41de81191d72023c1f482788213069c0d5801281570ab41f481d4814b)) (q (ReplayFast.packedGroup 6 0x59e06483ba82cb014c08341638236215c0824125819e0f4a076c0ed02e900e60928038823b047401c4121824200e2091c12300710216042803880eb01d401c416190c200e2064c0c90071031e06380388233046401c410b821600e2086c10d0071044e0898038822f045c01c407d80fa00e20afc283007101ce039803881bf037c01c40bf817e00e2062c0c5007103060608038822b045401c40dd81ba00e2087c10f007104460888038829b05341c4410982121b1204dc09b0ca5026604c8716803f06ac00f405d801a01720adc31b0001055e0b1822a82a300342f3414d801a1ec20a5c00d0d8d051e00686ae828b04c437d4141801a1d6a09ec00d0bc104ee00685da827300342ef4137801a05da09ac00d0f1d04ce00682e4826300341b840d1801a0342093c00d0ba5047e1b1834e82370dfc117410786ee08ba082c379045d03de19d822e81e30cfc11740ef86e608ba070c36f045d03662c0822e810b021411740bd8ae208ba056c33d045d027e2bd822e81070dd4117407580ea08ba035c467045d016e1ad822e80a70d64117405188e608ba005c2a100162512025c7a3044100de008858480672c24822401d85be0002003c03716f2007401b86c300960cac0038481001a1b3c00581930066030c7a187bf0ace1cec22f81970956094c204884926de190c173817f0ee61d9c14c8d2e809700dc006801d0016064c01980c31e861efc2b383711fa6100c3268c2904a5001e01b875d001a007400581930066030c7a187bd1e9a0b54003808f038201440dc804b00aa19cc2f482a90dea06fc07040518bfe1a62025c29f006e007400581930066030c7a187bd1e9a1efc2648fa316f206e41299079072e0bf48964037809600dc0ad825280970be400e800b032600cc0618f430f7a3d340cb829f1f4606e42a790cb0a2e34a42f4805d00930a1400d403785f2007400581930066030c7a187bf0ace0b5420984090c9a0c3434882a90556470402580bd039a012409f40339e2e00cc129814f001600740c982d5000e023c0dc805308ee0a7c3428e830f7a3d347329221239e014417e82f9207e00343ae81770382006c01b8239005207242894053801600740c9803304a6114c2558e830f7e159c029829f02c20b6c1528f7880a7007401982530016064c74187bd1e9a06e40a782d5000e023c3428e6500a20be4006875d0d8617dc0e0803705fa0bbc81f82e9030e006c24c82390ade15d2028c69d0d9e332c8388131026d00ce0a0801d9f4600740dc8007011e004400d800b05aa12f40298039006605d40c28eb900b608bc195805101e2094a019c42f053e1a1400681770eba001c04780110036002c16a84bd029e11c473280370bee109c0e082ef00520bf4129884b207e3a94258845709322084117856f0ace05347f6803280a712f4005805309ce0612029c00b05aa0034003808f0ebe01440dc842f053e1a1402940518d8612f400684cf255619f45aa867900a23cd2029c00d000e023c3af832b096a10bc14f801100361b0c25e825302663dd4326867b08c22e447c4822e803b002c17c805300d6004400d82d51f4606e435c85e9015a06340c2809f003a0e1c06c80830c9a19dc129845902660c2c56082e30b4a1e7206cc00b030a06e400d82f9053e1eb481d8252803b002c008801b1f4602b40c68185037217a416a82f902f2036400e808320760c32041c011003611bc34886b105520aac2ac804b01de051c0838083057607cc05e40ef8bd21ae440788171e9a1fbc37a81e701c30bf4083401d85f21ae425b800b0da6007440786830d0a3d3414f86f508de1ac415482fd039e0ad206cc2f90d7212dc005864d0da6007440c86850f660a7c614867704a5027e17c86b9001612ec27081ef02f2027c22c8133053e403c56040ad837217a417c86b9002212dc005916b09d205e441682fd25ee208440881470da619343be408385620acc27186750022133c24384890916061c2a990e308fe1624333933f039e042c11d405380d63e8c008801b0072014c0ba916b06560fe4005817904ea0be40dc86b90bd2189c3f492190b69014e005801104ea006c01c82f908e23c5c0dc85b50d7217a417e86f5104a1fbc54d805280d7023c003c00700d6066403585a3007101ae7d1808300d6006c1f485eb07861452038c583045d01ae7d181b9010612ac035822f23e21ef47a6879b07c60a441e185f126162db423e80ad10c501ae003827900d60be494a829f03721a141488071095617c41e183dd02ce116c056c24f04b609847098dc3242e36c2038c32b001a137a035c1b900d6094c0388083800e002c0c940718d7217c4005842b05aa0cac09c833b084606143a7864d062d01ae1488007001606e4035857d00e211642298229029e020c0f68ea880e315f423986b90be2001c809864d00e21bd417e800b0326102480a818480e31ae425b8821104e159c40887c51852106c20b879f02620cc4171817b074e136c3a784cb12fd01ae2f88291053e115c32a8685090a027c41185a50f7642cc31f4007815a01ac11783db06aa01c47d180d9053e0e141e1800b0372001c04a8685214d01ae056839307860384035803881c302b47d180d920760e4c74340d98786006c00c816f07be39b2038cfa3085e0be403885eb078618340b780ad07be1f9c5c981b90b52) (ReplayFast.packedGroup 6 0x1c004808510bd001e064800d05f2030400d80850002007442f83b101ee09bc1e4812b021a04640928171000e03a417d80368257217c1d981770e6e1892094c4bb01fd04260b98084820b068c0b08104820f121c24a83b8820302dc08240ff83260fec42180aa81fb06dc11f40fb87ca0fec139824a81f317f40a5823a80cb0df40328365106903d60a8834481df0d7c06f83d2816706dc03c40038166000a04ec63d013903ae042802081b714d42978176801700fc005804b01b60bfc5d040e98bd60932072c67702d5019e03382950c4218643f040e183260f8c12640cd972e2dc430c8ba2817f07140e38326815f024c00d40ad832e00ba046c1a3016e065a044c85f011a022204ec6630035004604c809d07c200441264007800e04ba055c00701550276003809c8143001c1e6409b800e0f2a04bc0070781022e003860e80fb001c2a8407b800e1012001c007000501c600389da80db001c0ce406b800e0652034c5350275019e14a87990c2e1f9a031c0b708ca047a02fc1c31ab9015e062871e80a720e40c840518022006a023c053023500ee29b8151045500e618f85550c6d00d60428038805f00bc01a805100e2400201ac02f2092146c6ae803500360ffc1fd83e507e203941c88387028a0be401b800703aa09cc0af8d28806f0b8c16f81d4806b00d401b80570012213a01bc035005e412494a82f90a3635742e78d670da235b401b809307ce0ff407a80e5070e08e48fa866e806f00bc2bf863e806b00bc8248d5d02d2024c02387790afe01a4427402f806a00bc00d8d5d00ae017c694877901b2019c67980631ace173c01b80691aa614a401d88551dc101a604580c500f9019e6948d5d03b606fc5ec810106ce00e46a980c90115018e02f8035005e006c02b851b10aa001c04b405f805e006c01a828500af011c31981d905a100d6017801b006a017c02b8063008f011c69440638012217c1c981d7019a0b44568806680af015c00d405f805e006c01a884f0012015e2e7868e806b00bc00d8d5d006a34a403d80470b9200dc02b803900fa213c04240579aba34a401b801b00f6011c2e4822d018a02fc68b805704860214681817d10be235402f80cf01d5015e045884e806f040407c80ff17b2052464e4035805e006c04982850a36003414b82f918760b7c17180af036900be6ae802f001a412c01a81531ac6186c6b3813102be10041fc8390806b00bc01a81311aba412c1eb4035805e20bc0068b27164a3574423812910ba20f42a3815f021210041f683f900c600dc1c8402f853e357417c80a1006a01a401788471ace04a42a385ab0b4e057c09681d903ba074c2008cf317b234f46818057000e01b415f81d4805f0be414f803500d204f4306802f23ee4d6c2ca8156805f0be414f803500d204f46ae8393005e34a402386191ad6151c096806b19e625a46a983b3010603ea035cd29008e076c11b80fa805f0e4c04d806b1aa607640ee8cf3005e2f6204dc60d07fe476c09a815e80d70ecc61d808301c203bc07b8bd91df603f4033815e80d32c9c592860d1aba054c6b1861b0c2a15742ad8d671ad601a468b806b0726033405683b3028e30ec118809b19e503366a9885f03ae33cc066896880d718348fb813923da14d40af8cf30e26354a01ac29f05f202843068d5d0256054c6b1861b0c2a15742ad8d671ad600d407484c523ee033c0358535020d00d66b18393076a0ebc61d8d5310be00d419a81d70f16019c679874d067104ae24482f90c1a0a7c6ae812b1ad6211c30c8d2903a6340c0d0854502ae0e4c25f83b5075e30ec6a98329006a059c09a8f6b0462089c6b68cf31a2e149c627864f0b1e45120b3c12d03b2019c4b48cf282af211c14f82f9014218346ae80e9241e0f4409680ce82570be409e829f014218346ae812b23ee359c09485ab034a10040af412b8a8e0be40968393025604cc1da83af1aa625a467981d903b603ee07d803882570be46ae8d67025216ac0ee815f17b203f40c3812b187504f628d852b0a5a05fa096c29f014218346ae83ff07f60fc48ed83910a5614bc0b38d66814335742f184e909d6122425d8439016e15741f283f11ac6018c51083d10caa151c6b6852d006d009e01383b3033d026e003826a8133001c0da40978e924ae203ec039010a01f4045407b82a6086a023c04700f6025c9c98099010a1cfc04d81fb0e2e03e42a5409b9a1e03e46494099a226000204bcad10ea2084203dc0470c6e0c7c04b8737025a05dc06c801a808f01ec04c804703f2180c2cb8139027a15dc04d404780f602640ab86370142011c0de808a82af01ec04c800d02ae14dc9c98047011606140fd8182830b34341b283671a22076c5e34099801a1c5c04c821503f6355c0ab8d0e80f701ec38b821503f6084c6ab8d0f15a230d203dc17b00f618dc18f80970142002400d8737025902860508215030705cc0ed80008143357c6a881db06ce2f5203dc0a100f60842050c17b076602840b981fb03062b44686418386ca2b4468840a183b62f641b38d52813714d404d817306ca0282096c12d1e92349430f8d6482ff359c3688d6c82fb2edc091417b8de6180a0bcc007049105de2768639003505d629a81468027041c009811a824b0e1c0924171816e13920b3c5a50b56059a0a2c00d019205120b5c539023d))) (q (q (ReplayFast.packedGroup 6 0xc0f690c0803b01ac13c801d004b3e8c0dc4001804a12ec7e180250976000407684e8804b000400dc1c3005d0046008801a8047025400d40218c1a03ca00fc60d09fd00760c0801a803301dc00d40178c1a04e200ac0d10035003e030801a8013183403e40078c1a4902002c60d2399000e2bf801a8003002400280030126006c0008007001e03a412683e502be04d45a88c830fce081c10c8de70076367a007c0050006024c00d8001001e0f94047400f801204c417c80050006024c0af8135003a0b7c5a8811103a2039a004c0010006001400480070776024c00d815f001a0be42d584a905be03a412683e51cc639a443b82250aba3abc011804f053e047c07282f080130014001809300360004003815f03b20774006887705f20f9400e824c800b000c00281dd000a000c000800700120eec76f852f023e013c048815e801300141c3814505f2000c049801b000e0764295815f003a04cc0a892db1062044c5cd80fe800b0e1c0a282f90006024c00d82690002001c002800907760ee425f800f02be055400e803707920fec02082fb0bca007a007c005010202b2004c0030012057c00181d702224b6c02180930002001c00781751dbd003e0b582a880130e1c07780030126003c00a85350012069c0db8135002d00260018007023a481c0498009000e0014001904d087211340af816d00490056003800f023a037400280011dbe005408f804d009e0064826893101590066003801900050056003811d000613e429e823f0db6057a007c38709a2001c00a85610abe003c29e80a702be000a007c007002a3b7c001811325b6000408f800f009e00660fb815e802b000c08992db012614d4004c14702bd00161c38003097645ac08980ba8007001c7d180050012005425d84e9004e14d4001816f028e035c78383f5036e043c0f140178a6a00ec027819a8007002400380150976009c29a8e8f207602e404e806323e6000a00ac0091f46001c002801b0162000400a845501b6033400b809d075e0ea407a92db01de413405681b7089a10fc1ae819f165601648ed8159009a42f200ac0051f46001c07c80b3036e0082004cfa30002002400a8179071e0204037401580123e8c003800509760ee40bc838702de006472b4009800e041c7d18005003600540cf8009099e12ec595838702de006471180b5012d00260038015033e0eec00485d50b8623447d1800500020b2c010809d002e41341ae805323b5008606b8f0703c1005e00d80191c4603ec7364015800e0eec00288d1007600cc1744009800e0eec0028021000100160038015005600241dd802d002e02040cb8005024100b6003802b00120eec379834503b600b2019c48d029a162a010c3450b2e00ec0a0806900c9005e0108751002d00b63a880208057173c05940278d9a1ea4059400395de0082000c0030d92000c0038001005a02cc01385d50b8602c42344003800206dc0138843000e00b405985cf0726006464780031b51009e0008007005a02cc2e78027097602dc01c8107077212741c380330056059201cc027016e0004003802d0166173c0788039165205bc015804700ea112201cc007000200b405983a901e2009c05b885b0976173c58485d50b8602c409280cf01be043c08d86b50a8e1bda013c001000e00b405985cf0baa02c401c8125070e033c06f804503460584082811b036e009c07883af0a8e103478381b102b101160cb8034807300b400080070056021442f81b70742009a016c00102bd00ae01185090a8e090459480fc8003001c00682f9005609a4049801b010a000400e802d077603dc1e482010e860ef425d80370072179417d80ab0e72049201cc00d05f2210c07f80e905f500b600682f9003a0b5417b8001003600b42c885930b2e210c074842503b20e5442f80f701aa016c08d8045016e02ac081402d828201a442f402b8056001c00483bb068a1d44075402b801a0be4003801b04de00ac016803900ce210c16f80e918ca386410383830076372201cc007005600b409a8b2902961644092819f01ba050a016c0070d9a05dc39c80ea8057006c137800d05f216ac01583bb0abe1b3443d829309522dac041802d0e72190416f81288057006c137800d05f214ac09981511086067c0ed8001003a03a428680e2800f032400682f9000e01cc06c8039022a00aa01cc07300ba001c064800d05f2006c2d5826f007238440998843011100e6064805d00e6216c00d80a5000e03fc0998038814b003417c808500390226137800d05f21e5c70982df01d101ce0398d5d00e6017400380c9001a0be4060811502160074044801b0012034c31d8737106d022600682f90b5609bc708813325b603a4709407380ba001c064800d05f20304039811502160074044801b07ca093496d873702661892044c00d05f2007400a800901c24b6c39b80a480e7017400380c900e6048c0ed817a80e7032400682f90e7e00aa02ec05d019100ae0158000800f0324003805d822e000400682f90057007402e40078192042400d826f001a0be42d580070182031c0868089076200ac1d980271c2e384429e855d06d6047c14f815b00e60e92044c0c901820224086cad10e6e05da084c0c901260024060810d0113005c08a80070d4e042200bc001002e07ec044410d95a21cdc31c40078192) (ReplayFast.packedGroup 5 0x122005cec100d5002682d8048800f129c024400580d6001400b801302bd00160038001000a02dc7fb82f8800b00040028017000e033c17c8085001a03140568427001500160038001002e0014004807905f2049c05880cf002a011401a808d001e02f4082803d00764042004c00105f212f405180078092009c00d8e14800b01ac00981b6800301ac000806b0012006470a804900d600ac3678029000a009c004801f0022001c04281df013e008406280be805701ac00881b6805301240358009005600647104009801201aa010c0210a5607a200dc01900d5005e000806a801f068c043811a8017068c0274009800200440af4007800200440af8001010a07a2000c0010036001c7e282f8800f0124003802f005a003a003c1b91e2e000600b82f90036000c00b82f91f46001c0048559003600940058000802f001c7d1804b005200bc021800f806e3f7c02040079f4606e400782f9001215640038049096600ac35c801b08de005c369864d2025005e4078f4d0081003e003842f0035001e0078006801702dc005400f80360a7c0048025016e03b478f4007800e00cc17c4007853e0afc0178e331bf2001c1e78307058500260078013005e030c02882f900120a7c15f8033002e1fb40d7815c806700ac024400980a2003c0178fa300a6005c019800880a71fac2b387e91e9a3e8c02882f90186004c3be813f0cee01040384051803610bc0618fa3053e014434281b880a30a7c15f802f1d8220243c081790629004e006801105f1002e0678012800710bc14f40018006000400540138002004a027c00102c50086001800100410136001800107ad007e0018001003d0126000832a801300040048002808f0a8c001404380f6000a020c83f000500fe23d80028077000486340398e22000a003c0030002001a002c001000a000a01bca9b000500ce7c18002805f09f4001402d8bd2000a015c5a9000500a6000803e804f0fc400140258aba000a011c5eb000500763148002803309cc00140178c56000a008c0010006005c065400f805e03b4001800107fe0fe420083910152000405b80cf010e40440a781010236166c6718f0510ad000e00c8001001e0044001401980023e8c007806d0132000c00c824d014217c498887bd003a064c04d918f00aa117414f401d8002003c04c8fa300da000c03f87a1104a008c0bc91fa8033000c028805e801f003c00d8002801f003c17c8051000609c404587fb06c232ac16f8048802b05840224003805e009c0578003053e00740128fa302f241c417c801509ae00347328057026e00640144027803a13540cb4003803a13540cb8081015e)) (q (ReplayFast.packedGroup 2 0x94c00485b10019001e13c804d002e068c0b08005011e001c00981b8800f00040038005011e432426385e504a6446c00d87bd008e1e6c0074007800a023c003829f1f3a1ef43e1879b0fde006c011801d001f003c2ac83530235000600082f8802701ac0f580488023012401c806a801f42dc024400d987a) (q (ReplayFast.packedGroup 1 0x94342800b0f7600fc0474003800e000c000400d8002001c00180051f4600440184007800e02b2004c0c3000f001c7e28000800f000413c8007084e) (ReplayFast.packedGroup 0 0x80071fee000c05b800680070014004800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29696 : (runProg 6 (evenMask 217) (s29696,get4 s29696 0) p29696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h23 h27 h64 h78 h79 h84 h87 h90 h91 h93 h104 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u91 (R u90 (R u84 Z1441 84) 90) 91)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1100,(R (R Z5268 u15 15) u79 79),Z1100,Z1100⟩,⟨Z2069,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2069,Z2069⟩,⟨Z2834,Z7656,Z2834,Z2834⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4229 u15 15) u79 79),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1238 84),Z5775,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2311 45),(R Z7023 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2993⟩,⟨⟨Z372,(R (R Z4774 u15 15) u79 79),Z372,Z372⟩,⟨(R u93 (R u91 Z1599 91) 93),(R Z6132 u92 92),(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R u113 Z2511 113),(R Z7318 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z692 u16 16),Z5051,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1889 u104 104),Z6588,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u84 Z2673 84),(R Z7428 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,(R (R Z5286 u15 15) u79 79),Z1116,Z1116⟩,⟨Z2201,Z6888,Z2201,Z2201⟩,⟨Z2859,(R (R Z7684 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4249 u15 15) u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1351 90),Z5807,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2328 109),Z7098,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3072⟩,⟨⟨(R Z403 u104 104),Z4866,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z6278 u16 16),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2528 49),(R Z7338 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5095 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1964,(R (R Z6700 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1147,(R (R Z5302 u15 15) u79 79),Z1147,Z1147⟩,⟨(R u107 Z2233 107),Z6937,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,(R Z7784 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z277,Z4584,Z277,Z277⟩,⟨(R (R (R Z1437 u20 20) u26 26) u27 27),Z5960,(R (R (R Z1437 u20 20) u26 26) u27 27),(R (R (R Z1437 u20 20) u26 26) u27 27)⟩,⟨(R u109 Z2361 109),(R Z7175 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u90 Z501 90),(R Z4912 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1771,Z6352,Z1771,Z1771⟩,⟨(R u49 Z2576 49),(R (R Z7364 u16 16) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3456⟩,⟨⟨(R u90 Z927 90),(R Z5163 u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1995 u104 104),Z6761,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2769,Z7569,Z2769,Z2769⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4176 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1165 23),Z5499,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2250 43),Z6977,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2971 u26 26),(R (R Z7832 u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4743,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1535,Z6054,Z1535,Z1535⟩,⟨Z2474,(R (R Z7291 u64 64) u128 128),Z2474,Z2474⟩,Z3202⟩,⟨⟨Z592,Z4957,Z592,Z592⟩,⟨(R u107 Z1830 107),(R Z6470 u104 104),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2651 u20 20),(R Z7390 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3547⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z5187 u78 78),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z2053,Z6786,Z2053,Z2053⟩,⟨Z2785,(R (R Z7617 u64 64) u128 128),Z2785,Z2785⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1104,(R (R Z5272 u15 15) u79 79),Z1104,Z1104⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6852,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2838 u87 87),Z7668,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z189,(R (R Z4234 u15 15) u79 79),Z189,Z189⟩,⟨Z1242,Z5779,Z1242,Z1242⟩,⟨(R u109 Z2315 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u43 Z3016 43)⟩,⟨⟨Z380,(R (R Z4779 u15 15) u79 79),Z380,Z380⟩,⟨Z1625,Z6184,Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3322⟩,⟨⟨(R Z697 u16 16),(R (R (R Z5063 u15 15) u78 78) u79 79),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u109 Z1924 109),(R (R Z6599 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2686 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R (R Z5290 u15 15) u79 79),Z1127,Z1127⟩,⟨Z2205,(R Z6901 u16 16),Z2205,Z2205⟩,⟨(R Z2865 u64 64),(R Z7734 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z258,Z4356,Z258,Z258⟩,⟨(R (R u90 (R Z1355 u89 89) 90) u92 92),Z5828,(R (R u90 (R Z1355 u89 89) 90) u92 92),(R (R u90 (R Z1355 u89 89) 90) u92 92)⟩,⟨(R u45 Z2332 45),(R Z7112 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3092⟩,⟨⟨(R u1 Z414 1),Z4876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6298,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5149 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1975,(R Z6715 u16 16),Z1975,Z1975⟩,⟨Z2748,(R (R Z7487 u64 64) u128 128),Z2748,Z2748⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4120,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1153 23),(R (R Z5306 u15 15) u79 79),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u107 Z2237 107),Z6942,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2924 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z289,Z4620,Z289,Z289⟩,⟨(R u93 Z1501 93),Z5984,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7182 u16 16) u104 104),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u43 Z521 43),(R Z4920 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1778,(R (R Z6400 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u113 Z2603 113),(R Z7368 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3491⟩,⟨⟨(R u91 Z982 91),(R Z5168 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2020,(R Z6767 u16 16),Z2020,Z2020⟩,⟨Z2773,Z7575,Z2773,Z2773⟩,Z3764⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4193 u15 15) u79 79),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1201,Z5754,Z1201,Z1201⟩,⟨(R u107 Z2271 107),(R (R (R Z6991 u64 64) u89 89) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2978,(R Z7837 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R (R Z4751 u15 15) u78 78) u79 79),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R Z6078 u104 104),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7298 u16 16),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z614 u92 92),Z4962,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1853,Z6478,Z1853,Z1853⟩,⟨Z2659,(R Z7395 u16 16),Z2659,Z2659⟩,Z3561⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R Z5191 u78 78),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z2057,Z6809,Z2057,Z2057⟩,⟨(R u23 Z2796 23),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R (R Z5276 u15 15) u79 79),Z1108,Z1108⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6865,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2843,(R Z7674 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4239 u15 15) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1246 84),Z5785,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u109 Z2320 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 (R u91 Z3035 91) 107)⟩,⟨⟨Z385,(R (R Z4783 u15 15) u79 79),Z385,Z385⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6240 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z7327 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3337⟩,⟨⟨Z823,(R (R (R Z5067 u15 15) u78 78) u79 79),Z823,Z823⟩,⟨Z1939,(R Z6660 u104 104),Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R Z7455 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,(R (R Z5294 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u43 Z2222 43),(R Z6920 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,(R (R (R (R Z7758 u64 64) u92 92) u104 104) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z267,Z4560,Z267,Z267⟩,⟨(R u91 Z1403 91),Z5843,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u45 Z2336 45),Z7140,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3102 u92 92)⟩,⟨⟨Z459,Z4884,Z459,Z459⟩,⟨Z1731,Z6314,Z1731,Z1731⟩,⟨(R u113 Z2552 113),(R (R Z7348 u16 16) u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3420⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z5153 u78 78),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1987,(R Z6725 u104 104),Z1987,Z1987⟩,⟨Z2755,(R Z7506 u104 104),Z2755,Z2755⟩,Z3712⟩⟩,⟨⟨⟨Z87,(R Z4156 u78 78),Z87,Z87⟩,⟨(R u23 Z1157 23),(R (R Z5310 u15 15) u79 79),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2241 107),Z6962,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,(R (R Z7796 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z296,Z4644,Z296,Z296⟩,⟨(R u93 (R Z1514 u89 89) 93),(R (R Z6028 u64 64) u128 128),(R u93 (R Z1514 u89 89) 93),(R u93 (R Z1514 u89 89) 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3176⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4929 u15 15) u79 79),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1782,Z6434,Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R Z7379 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3498⟩,⟨⟨(R u84 Z1021 84),(R Z5173 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2043 u104 104),(R Z6772 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2777,Z7598,Z2777,Z2777⟩,Z3773⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4214 u15 15) u79 79),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u23 Z1209 23),Z5761,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2275 107),Z7004,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2984,Z7843,Z2984,Z2984⟩⟩,⟨⟨Z356,(R Z4760 u78 78),Z356,Z356⟩,⟨(R u93 (R u90 Z1552 90) 93),Z6092,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u49 Z2496 49),(R Z7303 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3232 u64 64)⟩,⟨⟨Z618,Z5013,Z618,Z618⟩,⟨Z1867,(R (R Z6492 u64 64) u128 128),Z1867,Z1867⟩,⟨(R u84 Z2664 84),Z7411,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3587⟩,⟨⟨(R u93 Z1077 93),(R (R Z5214 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2061,Z6814,Z2061,Z2061⟩,⟨(R u23 Z2807 23),(R (R Z7631 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,(R (R Z5281 u15 15) u79 79),Z1112,Z1112⟩,⟨Z2177,(R (R Z6877 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2850,Z7679,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4243 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),Z5792,(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u109 Z2324 109),(R (R Z7062 u16 16) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z393,Z4859,Z393,Z393⟩,⟨Z1653,(R Z6258 u16 16),Z1653,Z1653⟩,⟨(R u49 Z2524 49),(R (R Z7332 u16 16) u89 89),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3353⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R (R (R Z5071 u15 15) u78 78) u79 79),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1955,Z6676,Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4053 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,(R (R Z5298 u15 15) u79 79),Z1142,Z1142⟩,⟨(R u107 Z2228 107),(R Z6928 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2889 u104 104),Z7778,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z271,Z4574,Z271,Z271⟩,⟨(R (R u91 (R Z1409 u89 89) 91) u92 92),Z5862,(R (R u91 (R Z1409 u89 89) 91) u92 92),(R (R u91 (R Z1409 u89 89) 91) u92 92)⟩,⟨(R u109 Z2356 109),(R Z7160 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z489,Z4900,Z489,Z489⟩,⟨Z1756,Z6334,Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3451⟩,⟨⟨(R u84 Z921 84),(R Z5157 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1991 u104 104),Z6739,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2762,Z7534,Z2762,Z2762⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4168 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1161 23),Z5490,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2246 43),(R (R Z6970 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2963,(R Z7819 u104 104),Z2963,Z2963⟩⟩,⟨⟨Z300,Z4700,Z300,Z300⟩,⟨(R u93 (R Z1518 u89 89) 93),Z6042,(R u93 (R Z1518 u89 89) 93),(R u93 (R Z1518 u89 89) 93)⟩,⟨(R Z2457 u16 16),(R (R Z7264 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z4933 u15 15) u79 79),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z6448 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R (R Z7385 u16 16) u104 104),Z2628,Z2628⟩,Z3517⟩,⟨⟨(R u84 Z1028 84),(R Z5181 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2048,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2048,Z2048⟩,⟨Z2781,Z7603,Z2781,Z2781⟩,Z3795⟩⟩,⟨⟨⟨Z176,(R (R Z4222 u15 15) u79 79),Z176,Z176⟩,⟨Z1216,Z5769,Z1216,Z1216⟩,⟨(R u45 Z2300 45),(R Z7016 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,(R (R Z7850 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z363,(R Z4765 u78 78),Z363,Z363⟩,⟨Z1560,Z6116,Z1560,Z1560⟩,⟨(R u113 Z2507 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3252⟩,⟨⟨Z676,Z5019,Z676,Z676⟩,⟨(R Z1885 u104 104),Z6576,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u84 Z2669 84),Z7419,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3614⟩,⟨⟨Z1096,(R (R Z5218 u15 15) u79 79),Z1096,Z1096⟩,⟨Z2065,(R Z6823 u104 104),Z2065,Z2065⟩,⟨Z2819,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2819,Z2819⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,(R (R Z5269 u15 15) u79 79),Z1101,Z1101⟩,⟨Z2072,Z6849,Z2072,Z2072⟩,⟨(R Z2835 u87 87),Z7657,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z185,(R (R Z4230 u15 15) u79 79),Z185,Z185⟩,⟨(R u84 Z1239 84),Z5776,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 Z2312 45),(R Z7024 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2999⟩,⟨⟨(R Z377 u16 16),(R (R Z4775 u15 15) u79 79),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1602 93),Z6136,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z693 u16 16),Z5054,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1890,Z6592,Z1890,Z1890⟩,⟨(R u84 Z2674 84),Z7429,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,(R (R Z5287 u15 15) u79 79),Z1122,Z1122⟩,⟨Z2202,Z6892,Z2202,Z2202⟩,⟨(R Z2861 u64 64),(R (R Z7686 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4250 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1352 90),Z5816,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2329,(R Z7101 u104 104),Z2329,Z2329⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z404 u104 104),Z4868,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z6280 u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2529 49),(R Z7339 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5097 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1965,(R (R Z6708 u64 64) u128 128),Z1965,Z1965⟩,⟨Z2731,Z7479,Z2731,Z2731⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1149 23),(R (R Z5303 u15 15) u79 79),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u107 Z2234 107),Z6939,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2898 49),(R (R (R Z7786 u64 64) u104 104) u128 128),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z283,Z4592,Z283,Z283⟩,⟨(R (R Z1438 u20 20) u27 27),(R Z5968 u16 16),(R (R Z1438 u20 20) u27 27),(R (R Z1438 u20 20) u27 27)⟩,⟨(R u109 Z2363 109),(R Z7176 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u90 Z505 90),(R Z4913 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1772,Z6356,Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R Z7365 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3458⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5164 u78 78),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1996,(R Z6764 u16 16),Z1996,Z1996⟩,⟨Z2770,(R Z7572 u104 104),Z2770,Z2770⟩,Z3761⟩⟩,⟨⟨⟨Z139,(R Z4180 u78 78),Z139,Z139⟩,⟨(R u23 Z1166 23),Z5503,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2252 43),Z6978,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2972 u26 26),(R Z7833 u104 104),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z348 u79 79),Z4748,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1539,Z6056,Z1539,Z1539⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7293 u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R Z3205 u128 128)⟩,⟨⟨Z602,Z4958,Z602,Z602⟩,⟨Z1837,(R Z6472 u104 104),Z1837,Z1837⟩,⟨(R Z2652 u20 20),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3550⟩,⟨⟨(R u84 Z1038 84),(R Z5188 u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2054,Z6789,Z2054,Z2054⟩,⟨Z2786,(R Z7618 u104 104),Z2786,Z2786⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,(R (R Z5273 u15 15) u79 79),Z1105,Z1105⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6853,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2839 u87 87),Z7669,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z194,(R (R Z4236 u15 15) u79 79),Z194,Z194⟩,⟨Z1243,Z5781,Z1243,Z1243⟩,⟨(R u109 Z2316 109),Z7032,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z381,(R (R Z4780 u15 15) u79 79),Z381,Z381⟩,⟨Z1626,Z6188,Z1626,Z1626⟩,⟨(R u113 Z2516 113),(R Z7323 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3326⟩,⟨⟨Z820,(R (R (R Z5064 u15 15) u78 78) u79 79),Z820,Z820⟩,⟨(R u109 Z1925 109),(R (R Z6600 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2687 49),(R Z7444 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3980 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R (R Z5291 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u43 Z2212 43),Z6914,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2866 u64 64),(R Z7737 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z261,Z4364,Z261,Z261⟩,⟨(R (R u90 (R Z1356 u89 89) 90) u92 92),Z5830,(R (R u90 (R Z1356 u89 89) 90) u92 92),(R (R u90 (R Z1356 u89 89) 90) u92 92)⟩,⟨(R u45 Z2333 45),(R (R Z7117 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4878,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6300,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),(R (R (R Z7343 u16 16) u89 89) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3399⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5150 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1976,Z6719,Z1976,Z1976⟩,⟨Z2749,(R (R Z7488 u64 64) u128 128),Z2749,Z2749⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4122 u15 15) u78 78) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1154 23),(R (R Z5307 u15 15) u79 79),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2238 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2942 u89 89),Z7791,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z292,Z4624,Z292,Z292⟩,⟨(R u93 Z1506 93),Z5996,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u107 Z542 107),(R (R Z4922 u15 15) u79 79),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1779,Z6404,Z1779,Z1779⟩,⟨(R u113 Z2604 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3493⟩,⟨⟨(R u84 Z1016 84),(R Z5169 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2021,(R (R Z6768 u16 16) u89 89),Z2021,Z2021⟩,⟨Z2774,(R (R Z7577 u64 64) u128 128),Z2774,Z2774⟩,Z3765⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4194 u15 15) u79 79),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1203 23),Z5756,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u107 Z2272 107),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2979 90),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4753 u78 78),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u93 Z1547 93),(R Z6080 u104 104),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z7300 u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3209⟩,⟨⟨(R Z615 u92 92),Z4963,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1856,Z6480,Z1856,Z1856⟩,⟨Z2660,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2660,Z2660⟩,Z3581⟩,⟨⟨Z1042,(R Z5192 u78 78),Z1042,Z1042⟩,⟨Z2058,Z6811,Z2058,Z2058⟩,⟨(R u23 Z2797 23),Z7623,(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,(R (R Z5277 u15 15) u79 79),Z1109,Z1109⟩,⟨Z2155,(R (R Z6868 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2844,(R Z7675 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4240 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1247,Z5786,Z1247,Z1247⟩,⟨(R u109 Z2321 109),(R Z7055 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z387,Z4806,Z387,Z387⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6244 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7328 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3339⟩,⟨⟨(R (R Z824 u78 78) u79 79),(R (R (R Z5068 u15 15) u78 78) u79 79),(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨Z1943,(R Z6661 u104 104),Z1943,Z1943⟩,⟨(R u113 Z2712 113),Z7456,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1137,(R (R Z5295 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u43 Z2224 43),(R Z6923 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z268,Z4568,Z268,Z268⟩,⟨(R u91 Z1404 91),Z5852,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u45 Z2337 45),(R (R Z7144 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z472,Z4885,Z472,Z472⟩,⟨Z1742,Z6316,Z1742,Z1742⟩,⟨(R u113 Z2553 113),(R (R (R (R Z7352 u16 16) u64 64) u89 89) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩,⟨⟨(R Z906 u20 20),(R Z5154 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1988,Z6727,Z1988,Z1988⟩,⟨Z2757,(R (R Z7511 u64 64) u128 128),Z2757,Z2757⟩,Z3713⟩⟩,⟨⟨⟨Z88,(R Z4158 u78 78),Z88,Z88⟩,⟨(R u23 Z1158 23),(R (R Z5311 u15 15) u79 79),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2243 43),(R Z6965 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2952,(R (R Z7802 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R Z297 u78 78),Z4648,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 (R Z1515 u89 89) 93),Z6032,(R u93 (R Z1515 u89 89) 93),(R u93 (R Z1515 u89 89) 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7193,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4930 u15 15) u79 79),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1784,Z6440,Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3501⟩,⟨⟨(R u84 Z1022 84),(R Z5174 u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2044 u104 104),(R Z6774 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2778,(R Z7599 u104 104),Z2778,Z2778⟩,Z3774⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4216 u15 15) u79 79),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u23 Z1210 23),Z5763,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2276 107),Z7005,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2985 90),(R (R Z7845 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z357,(R Z4761 u78 78),Z357,Z357⟩,⟨(R u93 Z1554 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2499 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 Z625 45),Z5014,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1877,(R (R (R Z6532 u64 64) u89 89) u128 128),Z1877,Z1877⟩,⟨Z2665,Z7414,Z2665,Z2665⟩,Z3601⟩,⟨⟨(R u93 Z1088 93),(R (R Z5215 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2062,(R (R Z6817 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2815,(R (R Z7632 u64 64) u128 128),Z2815,Z2815⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,(R (R Z5282 u15 15) u79 79),Z1113,Z1113⟩,⟨Z2178,(R (R Z6883 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2852,(R (R Z7681 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4244 u15 15) u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1278 u26 26) u27 27),Z5798,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u109 Z2325 109),(R Z7064 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z396,Z4860,Z396,Z396⟩,⟨Z1659,(R Z6260 u16 16),Z1659,Z1659⟩,⟨(R u49 Z2525 49),(R (R Z7333 u16 16) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩,⟨⟨(R Z828 u79 79),(R (R (R Z5072 u15 15) u78 78) u79 79),(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1956,(R (R Z6688 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4055 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,(R (R Z5299 u15 15) u79 79),Z1143,Z1143⟩,⟨(R u107 Z2229 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7781 u64 64) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z272,Z4575,Z272,Z272⟩,⟨(R (R u91 (R Z1410 u89 89) 91) u92 92),Z5864,(R (R u91 (R Z1410 u89 89) 91) u92 92),(R (R u91 (R Z1410 u89 89) 91) u92 92)⟩,⟨(R u109 Z2357 109),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u90 Z495 90),(R (R (R Z4904 u15 15) u78 78) u79 79),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1768,Z6336,Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3452⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z5158 u78 78),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R Z1992 u104 104),(R Z6742 u104 104),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2763,Z7536,Z2763,Z2763⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4170 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1162 23),Z5493,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2247 43),Z6973,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2968 u26 26),(R (R (R Z7822 u64 64) u104 104) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u23 Z310 23),Z4704,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1519,Z6044,Z1519,Z1519⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7277 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R Z4934 u15 15) u79 79),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u107 Z1819 107),Z6458,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2639,(R (R Z7386 u16 16) u104 104),Z2639,Z2639⟩,Z3528⟩,⟨⟨(R u84 Z1031 84),(R Z5182 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2050,Z6780,Z2050,Z2050⟩,⟨Z2782,(R (R Z7604 u64 64) u128 128),Z2782,Z2782⟩,Z3799⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4224 u15 15) u79 79),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1217,Z5770,Z1217,Z1217⟩,⟨(R u45 Z2301 45),Z7018,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2990 90),(R (R Z7851 u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z365,(R Z4766 u78 78),Z365,Z365⟩,⟨(R u90 Z1563 90),Z6120,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2508 113),(R Z7311 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3255⟩,⟨⟨Z677,Z5020,Z677,Z677⟩,⟨(R Z1886 u104 104),(R Z6578 u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u84 Z2670 84),(R (R Z7422 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3615⟩,⟨⟨Z1097,(R (R Z5219 u15 15) u79 79),Z1097,Z1097⟩,⟨Z2066,Z6824,Z2066,Z2066⟩,⟨Z2821,Z7653,Z2821,Z2821⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1102,(R (R Z5270 u15 15) u79 79),Z1102,Z1102⟩,⟨Z2073,(R Z6850 u104 104),Z2073,Z2073⟩,⟨(R Z2836 u87 87),(R (R Z7659 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4231 u15 15) u79 79),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1240 84),Z5777,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2313 109),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z378 u16 16),(R (R Z4776 u15 15) u79 79),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1605 91),Z6160,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u113 Z2513 113),(R Z7320 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3317⟩,⟨⟨(R Z694 u16 16),Z5055,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u45 Z1892 45),(R (R Z6597 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2675,Z7430,Z2675,Z2675⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R (R Z5288 u15 15) u79 79),Z1124,Z1124⟩,⟨Z2203,(R Z6895 u104 104),Z2203,Z2203⟩,⟨(R Z2862 u64 64),(R (R Z7687 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z247,(R (R Z4252 u15 15) u79 79),Z247,Z247⟩,⟨(R u90 Z1353 90),Z5818,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2330 45),(R (R Z7106 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z405 u104 104),Z4871,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1675 u128 128),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2530 49),(R Z7340 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5098 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1967,(R (R Z6712 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2734,(R (R Z7482 u64 64) u128 128),Z2734,Z2734⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1151 23),(R (R Z5304 u15 15) u79 79),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2235 107),(R Z6940 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2902 49),Z7787,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z285,Z4596,Z285,Z285⟩,⟨(R u93 Z1494 93),Z5976,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2381 u78 78),(R Z7179 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z507 u78 78),(R Z4914 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1774,Z6368,Z1774,Z1774⟩,⟨(R u49 Z2588 49),(R Z7366 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3488⟩,⟨⟨(R u91 (R u84 Z970 84) 91),(R Z5165 u78 78),(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨Z2006,(R Z6765 u16 16),Z2006,Z2006⟩,⟨Z2771,Z7573,Z2771,Z2771⟩,Z3762⟩⟩,⟨⟨⟨Z141,(R Z4184 u78 78),Z141,Z141⟩,⟨(R u23 Z1167 23),Z5504,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2269 107),Z6979,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2973,(R Z7834 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R Z349 u87 87),Z4749,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1540 u26 26) u29 29),Z6066,(R (R Z1540 u26 26) u29 29),(R (R Z1540 u26 26) u29 29)⟩,⟨(R Z2483 u104 104),(R Z7294 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z612 u92 92),Z4960,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1849,Z6474,Z1849,Z1849⟩,⟨(R Z2653 u20 20),(R Z7392 u16 16),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3553⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z5189 u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2055,Z6797,Z2055,Z2055⟩,⟨Z2787,(R Z7619 u104 104),Z2787,Z2787⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1106,(R (R Z5274 u15 15) u79 79),Z1106,Z1106⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6855 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,(R (R Z7672 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4237 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1244 84),Z5783,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2317 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3031 107)⟩,⟨⟨Z382,(R (R Z4781 u15 15) u79 79),Z382,Z382⟩,⟨Z1630,Z6220,Z1630,Z1630⟩,⟨(R u113 Z2517 113),(R Z7325 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3327⟩,⟨⟨Z821,(R (R (R Z5065 u15 15) u78 78) u79 79),Z821,Z821⟩,⟨(R u109 Z1930 109),(R (R Z6628 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3984 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1131,(R (R Z5292 u15 15) u79 79),Z1131,Z1131⟩,⟨(R u43 Z2213 43),(R Z6917 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,(R (R (R Z7740 u64 64) u92 92) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z262,Z4556,Z262,Z262⟩,⟨(R (R u90 (R Z1357 u89 89) 90) u92 92),Z5839,(R (R u90 (R Z1357 u89 89) 90) u92 92),(R (R u90 (R Z1357 u89 89) 90) u92 92)⟩,⟨(R u45 Z2334 45),Z7138,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4879,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6302,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7344 u16 16) u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3412⟩,⟨⟨Z883,(R Z5151 u78 78),Z883,Z883⟩,⟨Z1979,Z6722,Z1979,Z1979⟩,⟨Z2750,Z7492,Z2750,Z2750⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4124 u15 15) u78 78) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1155 23),(R (R Z5308 u15 15) u79 79),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2239 107),Z6950,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,(R (R Z7793 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z294 u78 78),Z4632,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1507 93),Z6016,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7184 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u107 Z547 107),(R (R Z4927 u15 15) u79 79),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1780,Z6416,Z1780,Z1780⟩,⟨(R u113 Z2605 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3495⟩,⟨⟨(R u84 Z1018 84),(R Z5170 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2038,(R (R Z6769 u16 16) u92 92),Z2038,Z2038⟩,⟨Z2775,(R Z7588 u92 92),Z2775,Z2775⟩,Z3767⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4195 u15 15) u79 79),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u23 Z1204 23),Z5757,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u107 Z2273 107),Z7002,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2982 90),(R (R (R Z7841 u64 64) u104 104) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z353,(R Z4758 u78 78),Z353,Z353⟩,⟨(R u93 Z1549 93),Z6086,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u49 Z2490 49),(R (R Z7301 u16 16) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z616 u92 92),Z4965,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1858,Z6484,Z1858,Z1858⟩,⟨(R u84 Z2661 84),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3582⟩,⟨⟨(R Z1067 u29 29),(R (R Z5212 u15 15) u79 79),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2059,(R Z6812 u104 104),Z2059,Z2059⟩,⟨(R u23 Z2802 23),(R (R Z7626 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,(R (R Z5279 u15 15) u79 79),Z1110,Z1110⟩,⟨Z2175,(R Z6870 u104 104),Z2175,Z2175⟩,⟨Z2846,(R (R (R Z7677 u64 64) u104 104) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4241 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1251 u87 87),Z5788,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u109 Z2322 109),(R Z7056 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z390,Z4809,Z390,Z390⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6246 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2522,(R Z7330 u16 16),Z2522,Z2522⟩,Z3351⟩,⟨⟨(R (R Z825 u78 78) u79 79),(R (R (R Z5069 u15 15) u78 78) u79 79),(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨Z1949,(R Z6664 u104 104),Z1949,Z1949⟩,⟨(R u113 Z2713 113),Z7457,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4020,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1138,(R (R Z5296 u15 15) u79 79),Z1138,Z1138⟩,⟨(R u107 Z2226 107),(R (R Z6926 u16 16) u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7775 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z269,Z4570,Z269,Z269⟩,⟨(R (R u91 (R Z1407 u89 89) 91) u92 92),Z5858,(R (R u91 (R Z1407 u89 89) 91) u92 92),(R (R u91 (R Z1407 u89 89) 91) u92 92)⟩,⟨(R u45 Z2338 45),(R Z7152 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z483 u26 26),Z4894,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1754,(R Z6326 u104 104),Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R (R Z7353 u16 16) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5155 u78 78),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1989,(R (R Z6730 u64 64) u128 128),Z1989,Z1989⟩,⟨Z2759,Z7532,Z2759,Z2759⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4160 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1159 23),(R (R Z5312 u15 15) u79 79),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2244 43),Z6967,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2958,(R (R (R Z7807 u64 64) u104 104) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z298 u78 78),Z4676,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1516 93),(R Z6038 u16 16),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2435,Z7218,Z2435,Z2435⟩,(R Z3180 u64 64)⟩,⟨⟨Z565,(R (R Z4931 u15 15) u79 79),Z565,Z565⟩,⟨(R u43 Z1789 43),Z6444,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R (R Z7383 u16 16) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3505⟩,⟨⟨(R u84 Z1025 84),(R Z5176 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z2046 u104 104),(R Z6775 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2779,Z7600,Z2779,Z2779⟩,Z3793⟩⟩,⟨⟨⟨Z174,(R (R Z4218 u15 15) u79 79),Z174,Z174⟩,⟨(R u23 Z1211 23),Z5764,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2277 107),Z7006,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2987 90),(R (R Z7847 u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z359,(R Z4763 u78 78),Z359,Z359⟩,⟨(R u90 Z1556 90),(R (R Z6100 u64 64) u128 128),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2505 49),(R Z7307 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5015,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1879,(R Z6560 u92 92),Z1879,Z1879⟩,⟨Z2666,(R Z7417 u104 104),Z2666,Z2666⟩,Z3602⟩,⟨⟨(R Z1091 u87 87),(R (R Z5216 u15 15) u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2063,Z6820,Z2063,Z2063⟩,⟨Z2816,(R (R Z7633 u89 89) u92 92),Z2816,Z2816⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R (R Z5283 u15 15) u79 79),Z1114,Z1114⟩,⟨Z2195,(R Z6885 u16 16),Z2195,Z2195⟩,⟨Z2853,Z7682,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4246 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5803,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3052⟩,⟨⟨(R Z401 u104 104),Z4863,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1665,(R (R Z6270 u16 16) u104 104),Z1665,Z1665⟩,⟨(R u49 Z2526 49),(R Z7334 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩,⟨⟨(R Z829 u78 78),(R Z5093 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1959,Z6692,Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R Z7475 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4056 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1145,(R (R Z5300 u15 15) u79 79),Z1145,Z1145⟩,⟨(R u107 Z2230 107),Z6933,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7782 u104 104),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z273,Z4576,Z273,Z273⟩,⟨(R (R u91 Z1411 91) u92 92),Z5918,(R (R u91 Z1411 91) u92 92),(R (R u91 Z1411 91) u92 92)⟩,⟨(R u109 Z2358 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u90 Z499 90),(R Z4906 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1769,(R (R Z6346 u64 64) u128 128),Z1769,Z1769⟩,⟨(R u113 Z2558 113),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3454⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5160 u78 78),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R Z1993 u104 104),(R (R Z6747 u64 64) u128 128),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2764,(R (R Z7538 u64 64) u128 128),Z2764,Z2764⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4172 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1163 23),Z5494,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2248 43),Z6975,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2969 u26 26),(R (R Z7826 u64 64) u128 128),(R Z2969 u26 26),(R Z2969 u26 26)⟩⟩,⟨⟨Z330,Z4716,Z330,Z330⟩,⟨Z1533,Z6048,Z1533,Z1533⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7282 u64 64) u104 104) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3189⟩,⟨⟨(R Z588 u16 16),(R (R Z4935 u15 15) u79 79),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u107 Z1827 107),Z6460,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2645,Z2645⟩,Z3540⟩,⟨⟨(R u84 Z1034 84),(R Z5183 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2051,Z6781,Z2051,Z2051⟩,⟨Z2783,(R Z7612 u104 104),Z2783,Z2783⟩,Z3800⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4226 u15 15) u79 79),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1221,Z5772,Z1221,Z1221⟩,⟨(R u45 Z2309 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u90 Z2991 90)⟩,⟨⟨Z366,(R Z4767 u78 78),Z366,Z366⟩,⟨Z1572,Z6124,Z1572,Z1572⟩,⟨(R u113 Z2509 113),(R Z7315 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z679,Z5023,Z679,Z679⟩,⟨Z1887,(R Z6580 u104 104),Z1887,Z1887⟩,⟨Z2671,Z7425,Z2671,Z2671⟩,Z3616⟩,⟨⟨Z1098,(R (R Z5220 u15 15) u79 79),Z1098,Z1098⟩,⟨Z2067,Z6825,Z2067,Z2067⟩,⟨Z2827,(R Z7654 u104 104),Z2827,Z2827⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1103,(R (R Z5271 u15 15) u79 79),Z1103,Z1103⟩,⟨Z2075,Z6851,Z2075,Z2075⟩,⟨(R Z2837 u87 87),(R Z7667 u104 104),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4232 u15 15) u79 79),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1241,Z5778,Z1241,Z1241⟩,⟨(R u109 Z2314 109),Z7027,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z379 u16 16),(R (R Z4778 u15 15) u79 79),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 (R u91 Z1611 91) 93),(R (R Z6168 u64 64) u128 128),(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u113 Z2514 113),(R (R Z7321 u16 16) u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3318⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5058 u15 15) u78 78) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u109 Z1918 109),(R (R Z6598 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),Z7431,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R (R Z5289 u15 15) u79 79),Z1125,Z1125⟩,⟨Z2204,(R (R Z6900 u64 64) u128 128),Z2204,Z2204⟩,⟨(R Z2864 u64 64),(R (R (R Z7704 u64 64) u89 89) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z249,Z4340,Z249,Z249⟩,⟨(R (R u90 (R Z1354 u89 89) 90) u92 92),Z5819,(R (R u90 (R Z1354 u89 89) 90) u92 92),(R (R u90 (R Z1354 u89 89) 90) u92 92)⟩,⟨(R u45 Z2331 45),Z7109,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z406,Z4872,Z406,Z406⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2531 49),(R Z7341 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5101 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1968,Z6713,Z1968,Z1968⟩,⟨Z2745,(R (R Z7485 u64 64) u128 128),Z2745,Z2745⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1152 23),(R (R Z5305 u15 15) u79 79),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 Z2236 107),Z6941,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2911 49),Z7788,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z286,Z4600,Z286,Z286⟩,⟨(R u93 Z1500 93),Z5980,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨Z2382,(R Z7181 u16 16),Z2382,Z2382⟩,(R u109 Z3145 109)⟩,⟨⟨(R u43 Z516 43),(R Z4917 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1775,Z6392,Z1775,Z1775⟩,⟨(R u113 Z2602 113),(R Z7367 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3489⟩,⟨⟨(R u91 (R u84 Z971 84) 91),(R Z5167 u78 78),(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨Z2017,(R Z6766 u16 16),Z2017,Z2017⟩,⟨Z2772,Z7574,Z2772,Z2772⟩,Z3763⟩⟩,⟨⟨⟨Z159,(R Z4188 u78 78),Z159,Z159⟩,⟨(R u23 Z1172 23),Z5753,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u107 Z2270 107),(R (R Z6981 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2976 90),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4750,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R (R Z1541 u26 26) u29 29),Z6068,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R Z2484 u128 128),(R Z7295 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3207 u128 128)⟩,⟨⟨Z613,Z4961,Z613,Z613⟩,⟨Z1850,Z6476,Z1850,Z1850⟩,⟨(R Z2654 u20 20),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3557⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R Z5190 u78 78),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z2056,Z6806,Z2056,Z2056⟩,⟨Z2795,(R Z7620 u104 104),Z2795,Z2795⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,(R (R Z5275 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6862 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,(R Z7673 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4238 u15 15) u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1245 84),Z5784,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2319 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z384,(R (R Z4782 u15 15) u79 79),Z384,Z384⟩,⟨Z1636,(R Z6234 u16 16),Z1636,Z1636⟩,⟨(R u113 Z2518 113),(R (R Z7326 u16 16) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩,⟨⟨Z822,(R (R (R Z5066 u15 15) u78 78) u79 79),Z822,Z822⟩,⟨(R u109 Z1931 109),Z6640,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z7454,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R (R Z5293 u15 15) u79 79),Z1133,Z1133⟩,⟨(R u43 Z2214 43),(R Z6919 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z263,Z4558,Z263,Z263⟩,⟨(R (R u90 Z1359 90) u92 92),Z5842,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u45 Z2335 45),(R Z7139 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z455 u89 89),Z4880,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6304,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),(R (R (R Z7347 u16 16) u89 89) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3418⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z5152 u78 78),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1986,Z6724,Z1986,Z1986⟩,⟨Z2754,(R (R Z7500 u64 64) u128 128),Z2754,Z2754⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4154 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1156 23),(R (R Z5309 u15 15) u79 79),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u107 Z2240 107),Z6959,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2947,(R (R Z7795 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R Z295 u78 78),Z4636,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 (R Z1513 u89 89) 93),Z6020,(R u93 (R Z1513 u89 89) 93),(R u93 (R Z1513 u89 89) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7185 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3158⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4928 u15 15) u79 79),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1781,Z6424,Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R (R Z7377 u16 16) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3496⟩,⟨⟨(R u84 Z1019 84),(R Z5171 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2041,(R Z6770 u16 16),Z2041,Z2041⟩,⟨Z2776,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2776,Z2776⟩,Z3771⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4196 u15 15) u79 79),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u23 Z1205 23),Z5759,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u107 Z2274 107),(R Z7003 u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2983,(R (R (R Z7842 u64 64) u104 104) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z354,(R Z4759 u78 78),Z354,Z354⟩,⟨(R u93 (R u90 Z1550 90) 93),Z6088,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u49 Z2495 49),(R Z7302 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3211⟩,⟨⟨(R Z617 u92 92),Z5012,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1866,(R (R Z6490 u64 64) u128 128),Z1866,Z1866⟩,⟨(R u84 Z2663 84),Z7402,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3585⟩,⟨⟨(R u93 Z1076 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2060,Z6813,Z2060,Z2060⟩,⟨(R u23 Z2805 23),(R (R Z7629 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,(R (R Z5280 u15 15) u79 79),Z1111,Z1111⟩,⟨Z2176,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2176,Z2176⟩,⟨Z2847,Z7678,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4242 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z5791,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u109 Z2323 109),(R Z7059 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z391,Z4810,Z391,Z391⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6248 u16 16),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩,⟨⟨(R (R Z826 u78 78) u79 79),(R (R (R Z5070 u15 15) u78 78) u79 79),(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨Z1950,(R (R (R Z6672 u64 64) u104 104) u128 128),Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z7458,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R (R Z5297 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u107 Z2227 107),(R Z6927 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2888 u128 128),(R Z7776 u104 104),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z270,Z4572,Z270,Z270⟩,⟨(R (R u91 (R Z1408 u89 89) 91) u92 92),Z5859,(R (R u91 (R Z1408 u89 89) 91) u92 92),(R (R u91 (R Z1408 u89 89) 91) u92 92)⟩,⟨(R u45 Z2339 45),(R Z7158 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3105⟩,⟨⟨(R u90 Z488 90),Z4898,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1755,(R Z6328 u104 104),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R (R (R Z7356 u16 16) u92 92) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3439⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z5156 u78 78),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R Z1990 u104 104),(R Z6732 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2760,(R Z7533 u104 104),Z2760,Z2760⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4166 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1160 23),Z5483,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2245 43),Z6968,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2960,(R (R Z7816 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R Z299 u78 78),Z4688,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 (R Z1517 u89 89) 93),(R Z6040 u16 16),(R u93 (R Z1517 u89 89) 93),(R u93 (R Z1517 u89 89) 93)⟩,⟨(R Z2456 u64 64),Z7261,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨Z579,(R (R Z4932 u15 15) u79 79),Z579,Z579⟩,⟨(R u107 Z1815 107),(R (R Z6446 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R (R Z7384 u16 16) u104 104),Z2626,Z2626⟩,Z3506⟩,⟨⟨(R u84 Z1027 84),(R Z5177 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z2047 u104 104),(R Z6777 u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2780,Z7601,Z2780,Z2780⟩,Z3794⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4220 u15 15) u79 79),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1215,Z5766,Z1215,Z1215⟩,⟨(R u107 Z2278 107),(R (R Z7008 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2988 90),(R (R Z7848 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z360,(R Z4764 u78 78),Z360,Z360⟩,⟨(R u90 Z1558 90),(R Z6108 u16 16),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2506 113),(R (R Z7309 u16 16) u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5016,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1884 u104 104),(R (R (R Z6568 u64 64) u92 92) u128 128),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u84 Z2667 84),Z7418,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3613⟩,⟨⟨Z1095,(R (R Z5217 u15 15) u79 79),Z1095,Z1095⟩,⟨Z2064,Z6822,Z2064,Z2064⟩,⟨Z2818,(R (R Z7637 u89 89) u104 104),Z2818,Z2818⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,(R (R Z5284 u15 15) u79 79),Z1115,Z1115⟩,⟨Z2196,Z6886,Z2196,Z2196⟩,⟨Z2856,Z7683,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4248 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1350 90),Z5805,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2327 109),Z7073,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3067⟩,⟨⟨(R Z402 u104 104),Z4864,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1672 u92 92),(R (R Z6272 u16 16) u104 104),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2527 49),(R (R Z7337 u16 16) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1962,Z6696,Z1962,Z1962⟩,⟨(R u113 Z2725 113),(R Z7476 u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4062,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,(R (R Z5301 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u107 Z2232 107),Z6934,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7783 u104 104),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z276,Z4580,Z276,Z276⟩,⟨Z1432,Z5956,Z1432,Z1432⟩,⟨(R u109 Z2360 109),(R Z7174 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z500,(R Z4911 u78 78),Z500,Z500⟩,⟨Z1770,(R (R Z6348 u64 64) u128 128),Z1770,Z1770⟩,⟨Z2575,(R Z7363 u16 16),Z2575,Z2575⟩,Z3455⟩,⟨⟨(R u90 Z926 90),(R Z5161 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1994,(R Z6748 u16 16),Z1994,Z1994⟩,⟨Z2768,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2768,Z2768⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4174 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1164 23),Z5495,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2249 43),(R Z6976 u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2970 u26 26),(R (R Z7829 u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z333,(R Z4733 u78 78),Z333,Z333⟩,⟨Z1534,Z6052,Z1534,Z1534⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3201⟩,⟨⟨(R Z591 u16 16),(R (R Z4936 u15 15) u79 79),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1828 107),Z6466,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2650 u20 20),(R Z7388 u16 16),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3546⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R Z5185 u78 78),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z2052,Z6784,Z2052,Z2052⟩,⟨Z2784,Z7613,Z2784,Z2784⟩,Z3810⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4228 u15 15) u79 79),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1227 u20 20),Z5773,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u45 Z2310 45),(R Z7022 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u90 Z2992 90)⟩,⟨⟨Z369,(R (R Z4769 u15 15) u79 79),Z369,Z369⟩,⟨(R u23 Z1581 23),(R Z6128 u89 89),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2510 113),(R Z7316 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z688,Z5031,Z688,Z688⟩,⟨(R Z1888 u104 104),Z6586,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u84 Z2672 84),Z7427,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3618⟩,⟨⟨Z1099,(R (R Z5221 u15 15) u79 79),Z1099,Z1099⟩,⟨Z2068,(R (R Z6828 u64 64) u128 128),Z2068,Z2068⟩,⟨Z2830,Z7655,Z2830,Z2830⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29696 ok29696)
