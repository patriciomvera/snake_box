import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s37835 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293443) (lf 130857453863016) (lf 90117)) (node (lf 11342766217) (lf 136350046027806) (lf 11342766217) (lf 11342766217)) (node (lf 13893181639) (lf 1004406082137194534) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 9003056021156922195982) (lf 15906709733) (lf 15906709733))) (node (node (lf 900799099506311300) (lf 3342661) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174653609) (lf 138554572243056) (lf 16174653609) (lf 16174653609)) (node (lf 1062970472298741900) (lf 8707493781512778776584) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16846266603) (lf 846770199171924010) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992841) (lf 3219847) (lf 88520417992841) (lf 88520417992841)) (node (lf 9002857885867424645268) (lf 9150539922645040398388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 8560226073697495678984) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194321) (lf 101166076067876) (lf 16175194321) (lf 16175194321))) (node (node (lf 8191075032088930599054) (lf 900827139401121836) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1423205656265465908) (lf 14161117196) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1663131) (lf 8707718963693170966540) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 127554758180906) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 7158066364012550996100) (lf 3440913) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 109962706092076) (lf 11611234443) (lf 11611234443)) (node (lf 99135164195684672269221896) (lf 14161362986) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1098966279941685268) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3490133) (lf 13624500363) (lf 13624500363)) (node (lf 11289920812058490978322) (lf 9150395795362336374814) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53331750412361) (lf 747685508200841224) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177963) (lf 1062950677867495480) (lf 16175177963) (lf 16175177963))) (node (node (lf 3422724115) (lf 1135014318145765392) (lf 3422724115) (lf 3422724115)) (node (lf 466985) (lf 9371873836529263165504) (lf 466985) (lf 466985)) (node (lf 1728711) (lf 8559928838321111941132) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 8707908128071660404772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 319523) (lf 1144030866671910996) (lf 319523) (lf 319523)) (node (lf 69823350956063) (lf 14966439950) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 7674512145478718750734) (lf 778271) (lf 778271)) (node (lf 1121530463204868280) (lf 103366441533496) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 139650057355316) (lf 11611234445) (lf 11611234445)) (node (lf 7969930299079227113608) (lf 950367286131720252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 9002857866071852417044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171471) (lf 3260771) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 9150485872852442087464) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085573321) (lf 7231862342004387381256) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574799) (lf 13959954512) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 116560313360530) (lf 13422362659) (lf 116560313360530) (lf 116560313360530)) (node (lf 1116998273120764072) (lf 116009215262728) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 794713) (lf 1071944681640542220) (lf 794713) (lf 794713)) (node (lf 139104933028069) (lf 103365233573926) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99517145063557) (lf 138548129792016) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028280) (lf 122607895838776) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976446263456) (lf 8707601871202370748430) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14020088513050675347548) (lf 8560226102284798001212) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10134610055) (lf 3522871) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 116562057658446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906463885) (lf 15570985064) (lf 15906463885) (lf 15906463885)) (node (lf 128108474212521) (lf 1044925284241702948) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927828394321764490) (lf 3441009) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 99517816152213) (lf 9372062976718496792620) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906933904) (lf 8707628889501600137224) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1144045712696983758) (lf 6789167521225479897124) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671579275) (lf 16644333688) (lf 10671579275) (lf 10671579275)) (node (lf 16845889707) (lf 122606285062156) (lf 16845889707) (lf 16845889707)) (node (lf 1007699) (lf 6936741460621285212172) (lf 1007699) (lf 1007699)) (node (lf 2023543) (lf 7010609518202224869418) (lf 2023543) (lf 2023543))) (node (node (lf 1035920284480454790) (lf 9298023783451228373008) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630403) (lf 1004403882979688484) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 7010591488410552565774) (lf 1925315) (lf 1925315)) (node (lf 2089087) (lf 130854635290686) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 134156391448686) (lf 1204357)) (node (lf 15637749925) (lf 98967321215016) (lf 15637749925) (lf 15637749925)) (node (lf 13893165191) (lf 1071979318001647654) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 9003083042754686468110) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294115631236) (lf 3490121) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12953395345) (lf 139654889193596) (lf 12953395345) (lf 12953395345)) (node (lf 100948774286038799349235726) (lf 6124958618387998687240) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 1062942981286101034) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817679) (lf 3506557) (lf 114909770817679) (lf 114909770817679)) (node (lf 4228276263) (lf 9372062981116543303732) (lf 4228276263) (lf 4228276263)) (node (lf 9002984002601856041108) (lf 8781695088973470040072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 8707709969688055742500) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8191210140077751713934) (lf 1116999922052169780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 950349690858405902) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 8560226075896518934540) (lf 6510321749) (lf 6510321749)) (node (lf 113643491687329514818043960) (lf 134151828045866) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2483101701) (lf 3293461) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 131952938975276) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147973) (lf 14966734898) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 6936714443421567451156) (lf 16040911047) (lf 16040911047))) (node (node (lf 1206973497100812292) (lf 3473751) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1089970077883973778) (lf 8855301933377975222302) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750412305) (lf 846764700003172360) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091621) (lf 936852087324147772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013723795) (lf 11274838056) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 8855446067257749012544) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023647) (lf 81373255860236) (lf 2023647) (lf 2023647)) (node (lf 68727329300533) (lf 9003074047650059616292) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 950362885400789012) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 765699907113009166) (lf 1826975) (lf 1826975)) (node (lf 17114833147) (lf 9002947957855609290808) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 123158187999296) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 1062972120223285308) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751456828358694338600) (lf 114359142055956) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2080497671) (lf 3211625) (lf 2080497671) (lf 2080497671)) (node (lf 64325255864357) (lf 7379508371979579588652) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085573265) (lf 90169080578056) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735787) (lf 15839002732) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546515) (lf 13825761358) (lf 10671546515) (lf 10671546515)) (node (lf 1116998273120764072) (lf 1004396184519131144) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15101272277) (lf 6272631652368769122316) (lf 15101272277) (lf 15101272277)) (node (lf 136905641205941) (lf 8781587019075087368230) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6641602578041397330052) (lf 8264852992934283558928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421857) (lf 116011631378500) (lf 106115691421857) (lf 106115691421857)) (node (lf 942183) (lf 6936723447322287325198) (lf 942183) (lf 942183)) (node (lf 14020088509751603462204) (lf 8707908141265799938108) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228210703) (lf 138552290541646) (lf 4228210703) (lf 4228210703)) (node (lf 15906611409) (lf 15839420524) (lf 15906611409) (lf 15906611409)) (node (lf 136904835670185) (lf 11007164452) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9346855575561) (lf 3195253) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859493557) (lf 9298023803242437673012) (lf 134702859493557) (lf 134702859493557)) (node (lf 1990867) (lf 8707691939896383438856) (lf 1990867) (lf 1990867)) (node (lf 62129856913489) (lf 8707628904894762926116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (node (lf 1126004373065187498) (lf 1004403881369075724) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1007643) (lf 8707628891700623392780) (lf 1007643) (lf 1007643)) (node (lf 991351) (lf 103365502009386) (lf 991351) (lf 991351))) (node (node (lf 22542605918217) (lf 9371873810140984098832) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 950373881590972452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 8707709957593427836942) (lf 1597603) (lf 1597603)) (node (lf 14093884494345342271550) (lf 8707908145663846449220) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 116559507521576) (lf 12416524425) (lf 12416524425)) (node (lf 40136939708425) (lf 1004406082405629994) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 747685509006147604) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3457359) (lf 2885804043) (lf 2885804043)) (node (lf 105564660367504) (lf 8855193846986918133790) (lf 105564660367504) (lf 105564660367504)) (node (lf 131405666967751) (lf 8559928836122088685576) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 846774597218435122) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (node (lf 1396180759832100902) (lf 8265042170506912530496) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 974937) (lf 129751499767816) (lf 974937) (lf 974937)) (node (lf 16577880243) (lf 8707718976887310499876) (lf 16577880243) (lf 16577880243))) (node (node (lf 123708011454609) (lf 954870336271843392) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472885) (lf 1004403881503293454) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843421) (lf 8707908114877520871436) (lf 1843421) (lf 1843421)) (node (lf 136905641238745) (lf 9002857882564526833714) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4630618117) (lf 3473689) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 105565196386356) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 1044957721445335096) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 93468420816916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1206988890464952324) (lf 3375457) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 31339638579221) (lf 9298086841542593069086) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843385361) (lf 1062937482117349384) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091565) (lf 12617777212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801122323) (lf 12080021539) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362543145) (lf 9372062987713613070400) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002143725928598) (lf 801728703997820940) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676543674628493180980) (lf 93469628776486) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29140078370853) (lf 98965710602256) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 14966489108) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 1044923084010487822) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114816755) (lf 129754720993336) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 2617319431) (lf 2617319431)) (node (lf 15906218149) (lf 139650862661696) (lf 15906218149) (lf 15906218149)) (node (lf 1663115) (lf 14161510460) (lf 1663115) (lf 1663115)) (node (lf 132506789404873) (lf 134150351650836) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 87420906365063) (lf 3359083) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325524299797) (lf 9150485875051465343020) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027399313) (lf 8560036922513145774088) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735759) (lf 6789149506826970382372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 153937533632520) (lf 14227767363) (lf 153937533632520) (lf 153937533632520)) (node (lf 12685041835) (lf 1062965519663857672) (lf 12685041835) (lf 12685041835)) (node (lf 16711950553) (lf 7010501415318493364236) (lf 16711950553) (lf 16711950553)) (node (lf 139104664330421) (lf 9003056034351061729318) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8412526040113556504708) (lf 7600815242275805528080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 129757338665068) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 91268994875406) (lf 1990885) (lf 1990885)) (node (lf 139104664395965) (lf 9003074060844199149628) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449600039) (lf 136353669906516) (lf 7449600039) (lf 7449600039)) (node (lf 14832672909) (lf 16376291444) (lf 14832672909) (lf 14832672909)) (node (lf 9150634525732254580904) (lf 846768000148668454) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1224988445433233416) (lf 3375481) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103915996881045) (lf 8855337974269622157364) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 7231970428395444469768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171728) (lf 9002812838871671652388) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10551960982613777399822) (lf 17047249022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004372394033306) (lf 950373879980359692) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1810587) (lf 97865930522636) (lf 1810587) (lf 1810587)) (node (lf 16712130803) (lf 8560172049193664806954) (lf 16712130803) (lf 16712130803))) (node (node (lf 57727112241161) (lf 94568603549726) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495621) (lf 1062972118612672548) (lf 13490495621) (lf 13490495621)) (node (lf 7852597349) (lf 7674728318260832927758) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443547838) (lf 8781695128555888640080) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335435) (lf 3244301) (lf 1335435) (lf 1335435)) (node (lf 8560118005452542083208) (lf 138549740404776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 1044957720505810986) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 846764700808478740) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3342673) (lf 13624254603) (lf 13624254603)) (node (lf 131954281611408) (lf 8855211861385427648542) (lf 131954281611408) (lf 131954281611408)) (node (lf 8781650092566125297806) (lf 720657313366704136) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930605) (lf 11946688562) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14026940553) (lf 13087408144) (lf 14026940553) (lf 14026940553)) (node (lf 8120639541) (lf 7822347334334842257472) (lf 8120639541) (lf 8120639541)) (node (lf 1827033) (lf 6051171644292049518604) (lf 1827033) (lf 1827033)) (node (lf 68727597867123) (lf 8560226089090658467876) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1008911880453079184) (lf 954873085252239432) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362592287) (lf 1044957718626762766) (lf 4362592287) (lf 4362592287)) (node (lf 2072797) (lf 129751768203276) (lf 2072797) (lf 2072797)) (node (lf 1121531563521933496) (lf 7674692312553558081592) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 123157382692916) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 12348710968) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454227529) (lf 97866467393556) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731940485) (lf 3490145) (lf 9731940485) (lf 9731940485)) (node (lf 64325524299827) (lf 7822230227550390878248) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448521) (lf 6272631650169745866760) (lf 14027448521) (lf 14027448521)) (node (lf 16980484269) (lf 1062957274937262148) (lf 16980484269) (lf 16980484269))) (node (node (lf 117110136283283) (lf 12885426211) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184565) (lf 9150593983432754987092) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120901717) (lf 882793497290637324) (lf 8120901717) (lf 8120901717)) (node (lf 136905641320629) (lf 8707691956389057855526) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88255274414891845003001860) (lf 116557896908816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 122606687879206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714764496) (lf 10738581518) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2056427) (lf 104466221613116) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9597689991) (lf 3326259) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 131954818023496) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906513099) (lf 1062965523690389572) (lf 15906513099) (lf 15906513099)) (node (lf 136905372803301) (lf 828752502127525924) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113810124955783) (lf 3342701) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702591025331) (lf 9371873825534146887724) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353737) (lf 6936741458422261956616) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374758) (lf 8707610890496253411364) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 14966390792) (lf 12819259563) (lf 12819259563)) (node (lf 761931) (lf 8560036924712169029644) (lf 761931) (lf 761931)) (node (lf 9298276040563618382004) (lf 130853024677926) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 843815) (lf 9371720687753653223440) (lf 843815) (lf 843815)) (node (lf 869299194305118368) (lf 1728672) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 8781415869095107444750) (lf 1990887) (lf 1990887)) (node (lf 1139548161054572732) (lf 8781587032269226901566) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 110512261111943) (lf 3195205) (lf 110512261111943) (lf 110512261111943)) (node (lf 1360147564766511118) (lf 136354475212896) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 990906280788394124) (lf 6124949611188743929864) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7315742763) (lf 1098969579281874982) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225023080250834952) (lf 3473785) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 6936804533563976614036) (lf 8855364995867386429492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 103363220307976) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 8560118002699601379364) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014166282391) (lf 810737553727979550) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723839311917) (lf 1062972117002059788) (lf 68723839311917) (lf 68723839311917)) (node (lf 1728715) (lf 7010609501709550452748) (lf 1728715) (lf 1728715)) (node (lf 17114783975) (lf 8781587021274110623786) (lf 17114783975) (lf 17114783975))) (node (node (lf 57728185999369) (lf 113260301500446) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369543813) (lf 14966620196) (lf 15369543813) (lf 15369543813)) (node (lf 7315693605) (lf 8781587005880947834894) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 129756331606096) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 134155988795496) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 138549069316126) (lf 15637749927) (lf 15637749927)) (node (lf 15503794375) (lf 1004407181648838694) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 127552879132686) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454313395251101828) (lf 3375433) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12953428113) (lf 139654083887216) (lf 12953428113) (lf 12953428113)) (node (lf 1695823) (lf 8781280757807751200776) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 882798996190953514) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956873) (lf 3375485) (lf 9731956873) (lf 9731956873)) (node (lf 4228325427) (lf 9298167918430513791028) (lf 4228325427) (lf 4228325427)) (node (lf 9003002018649834406084) (lf 8707800026287440527368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177961) (lf 7010609514903689986084) (lf 16175177961) (lf 16175177961))) (node (node (lf 8191210140627843104918) (lf 1144008874291871788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559221) (lf 14966423564) (lf 12953559221) (lf 12953559221)) (node (lf 2056347) (lf 104463000387596) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164312) (lf 8781713122063677227050) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1089541) (lf 3457297) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 113261241024556) (lf 15772000427) (lf 15772000427)) (node (lf 99135754491495030974873608) (lf 14966669354) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257863) (lf 10738630676) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3539285) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 9297969747952281223198) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434569) (lf 765699906710355976) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 1098979474886524984) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 8265096213702441074752) (lf 8120639529) (lf 8120639529)) (node (lf 2023635) (lf 8707502790911056789516) (lf 2023635) (lf 2023635)) (node (lf 68727597867061) (lf 8781695104366632828964) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 352291) (lf 1080987068958376032) (lf 352291) (lf 352291)) (node (lf 516127) (lf 116009215361044) (lf 516127) (lf 516127)) (node (lf 1843423) (lf 81373390077966) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 104465953177656) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 11074117765) (lf 11074117765)) (node (lf 15906218155) (lf 109964048269376) (lf 15906218155) (lf 15906218155)) (node (lf 8560226109437932765320) (lf 950373883201585212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820872) (lf 103364025614356) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 2080514063) (lf 3309923) (lf 2080514063) (lf 2080514063)) (node (lf 33538930286613) (lf 9298059825442386935848) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595529) (lf 8560027915313891016712) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523751535) (lf 1062977066146562152) (lf 8523751535) (lf 8523751535))) (node (node (lf 954862087049461892) (lf 13423108168) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136352328261812) (lf 122606285029384) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120901705) (lf 1098966279404814348) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028053) (lf 104464745218086) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 125906229469349) (lf 139647641436176) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223011896) (lf 116011094507580) (lf 175926223011896) (lf 175926223011896)) (node (lf 843877) (lf 8781388847497343172622) (lf 843877) (lf 843877)) (node (lf 14020088513050675347516) (lf 8707800054874742849596) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208351879) (lf 3244349) (lf 11208351879) (lf 11208351879)) (node (lf 4228210727) (lf 123159127523406) (lf 4228210727) (lf 4228210727)) (node (lf 14832771269) (lf 15571083368) (lf 14832771269) (lf 14832771269)) (node (lf 136905372803273) (lf 1062939682751217700) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927828394321764486) (lf 3457393) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702322573477) (lf 7822284277342989189172) (lf 134702322573477) (lf 134702322573477)) (node (lf 696403) (lf 8781415865796572561416) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 6936741473815424745508) (lf 1974385) (lf 1974385))) (node (node (lf 1302683) (lf 16644595832) (lf 1302683) (lf 1302683)) (node (lf 12013887643) (lf 950349690724188172) (lf 12013887643) (lf 12013887643)) (node (lf 679963) (lf 7010528436916257636364) (lf 679963) (lf 679963)) (node (lf 8121147507) (lf 7674692304856976687146) (lf 8121147507) (lf 8121147507))) (node (node (lf 126455045701766) (lf 9371810759746200797200) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663171) (lf 950362886474530852) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 8781478919489890746382) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902529118) (lf 8707800059272789360708) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 105564391079976) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503777927) (lf 14161330214) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 130851414065166) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3539273) (lf 1138699) (lf 1138699)) (node (lf 16174817449) (lf 7379454321087469649950) (lf 16174817449) (lf 16174817449)) (node (lf 100949364644900102929465358) (lf 6272532570977943535624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1098971778305130538) (lf 16040943787) (lf 16040943787))) (node (node (lf 14026940559) (lf 3359103) (lf 14026940559) (lf 14026940559)) (node (lf 1396149973103820838) (lf 9372080995515052818484) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 9003002017000365523092) (lf 9003056017858387312648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 9002857874867945439268) (lf 7852679219) (lf 7852679219))) (node (node (lf 106113677910161) (lf 1135006073083625524) (lf 106113677910161) (lf 106113677910161)) (node (lf 16980091061) (lf 1004392886386851854) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 8707800028486463782924) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543862660726840) (lf 6936804531906789441586) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 136350985551916) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 950362887816708152) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 9002749779680795328532) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 9298023791147809767454) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 882793497022201864) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177957) (lf 1044938478381236284) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 9298167925027583557696) (lf 3825639465) (lf 3825639465)) (node (lf 2023623) (lf 738678309214519308) (lf 2023623) (lf 2023623)) (node (lf 68727329169461) (lf 129753378816036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1400995) (lf 86871082516496) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 1062965520469164052) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 828750301896310798) (lf 1843297) (lf 1843297)) (node (lf 16980599027) (lf 114361557975096) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 131954281152576) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 1071972722408276028) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 127553281785876) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5301854223) (lf 3228009) (lf 5301854223) (lf 5301854223)) (node (lf 64325255864341) (lf 9150395803058917769260) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595473) (lf 6272640657369000624136) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192090831) (lf 15973220462) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671546503) (lf 13826023502) (lf 10671546503) (lf 10671546503)) (node (lf 12819341491) (lf 1004403881100640264) (lf 12819341491) (lf 12819341491)) (node (lf 14564368585) (lf 6567779557548658819084) (lf 14564368585) (lf 14564368585)) (node (lf 136905641074869) (lf 114360350015526) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8412526040113757855906) (lf 9150296708473952649232) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575609) (lf 127557510103144) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 8560036925811680657422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 8781695117560772362300) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 7449600043) (lf 139651802185806) (lf 7449600043) (lf 7449600043)) (node (lf 14832771213) (lf 15839518828) (lf 14832771213) (lf 14832771213)) (node (lf 9150666052579048063176) (lf 765703206855852070) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44531361898509) (lf 3277173) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973625493) (lf 7600959377255090946100) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 8781478916191355863048) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 93469494558756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1288081172555055118) (lf 16913031292) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1126004373065187482) (lf 1004406080392364044) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1810643) (lf 8781415867995595816972) (lf 1810643) (lf 1810643)) (node (lf 8523800679) (lf 8707718980185845383210) (lf 8523800679) (lf 8523800679))) (node (node (lf 57727112241189) (lf 9150539902853831098384) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940565910645915652) (lf 1004417077119418404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 103363622961166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457101795695841518534718) (lf 129755526299716) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 123156577386536) (lf 15637881001) (lf 15637881001)) (node (lf 44535120453641) (lf 1004407181917274154) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 765699907515662356) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3490127) (lf 9597722763) (lf 9597722763)) (node (lf 131954281644200) (lf 9150341752166807830558) (lf 131954281644200) (lf 131954281644200)) (node (lf 131405666967695) (lf 8707502788712033533960) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 936846589766008882) (lf 1941613) (lf 1941613))) (node (node (lf 114909770817677) (lf 3473791) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515577) (lf 8855337980866691924032) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 130851011411976) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 104464611000356) (lf 16846315699) (lf 16846315699))) (node (node (lf 105563922088080) (lf 1080971125838446656) (lf 105563922088080) (lf 105563922088080)) (node (lf 1135012671898681516) (lf 950362884998135822) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980386013) (lf 8781695091172493295628) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238713) (lf 103366038880306) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 109963242962996) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 1062965522885083192) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 6789203541226405904404) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864371) (lf 9150359772062875484200) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192721) (lf 1098966279136378888) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177901) (lf 1071961175657136190) (lf 16175177901) (lf 16175177901))) (node (node (lf 5704425477) (lf 12080930868) (lf 5704425477) (lf 5704425477)) (node (lf 8120705081) (lf 9372081002112122585152) (lf 8120705081) (lf 8120705081)) (node (lf 1777753) (lf 828750301762093068) (lf 1777753) (lf 1777753)) (node (lf 112434676557187076642734132) (lf 6936804525309719674918) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88253503491431971867082756) (lf 105562780467216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650863194270) (lf 116009483894820) (lf 139650863194270) (lf 139650863194270)) (node (lf 1585320401457315920) (lf 1062937482520002574) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114816747) (lf 130854232637496) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 4764803079) (lf 4764803079)) (node (lf 12684992653) (lf 113263120072776) (lf 12684992653) (lf 12684992653)) (node (lf 15772278987) (lf 14966816828) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915977) (lf 747687708834709540) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113809185431687) (lf 3178861) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 9371846803936382615596) (lf 64324987297813) (lf 64324987297813)) (node (lf 16175079633) (lf 8707610875103090622472) (lf 16175079633) (lf 16175079633)) (node (lf 140203773485263) (lf 6936723459416915230756) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 153937533927444) (lf 14228676692) (lf 153937533927444) (lf 153937533927444)) (node (lf 12685041819) (lf 1062972116733624328) (lf 12685041819) (lf 12685041819)) (node (lf 16711885001) (lf 7674584201973245181964) (lf 16711885001) (lf 16711885001)) (node (lf 134705544077493) (lf 127554489745446) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1368103) (lf 8855193839290336739344) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 130856850292846) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876163) (lf 7674611224670521081870) (lf 1876163) (lf 1876163)) (node (lf 139104127525053) (lf 129754989428796) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4899282953) (lf 3522881) (lf 4899282953) (lf 4899282953)) (node (lf 7449403407) (lf 138552693194836) (lf 7449403407) (lf 7449403407)) (node (lf 15906414733) (lf 16376389748) (lf 15906414733) (lf 15906414733)) (node (lf 9150666052579047833768) (lf 936839992696242214) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10035389073414974177288) (lf 3408249) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702859460773) (lf 9150485879449511854132) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 7674692286165279014920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662138960) (lf 97867541135396) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88521357615255) (lf 756694358199435294) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 1004417075508805644) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 8707691942095406694412) (lf 1827019) (lf 1827019)) (node (lf 17114800375) (lf 107763548586026) (lf 17114800375) (lf 17114800375))) (node (node (lf 31338833158153) (lf 98966650126366) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377215173) (lf 1071972720797663268) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 107761669537806) (lf 7047258181) (lf 7047258181)) (node (lf 1148555359906676926) (lf 9003056057440805912656) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1597579) (lf 3293453) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1062965521945559082) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1044923084413141012) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 3375445) (lf 10403045515) (lf 10403045515)) (node (lf 1080969475229286544) (lf 9150359766565317345310) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 8781650092566125265038) (lf 7674512142180183867400) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148749317144620) (lf 846777895753318456) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14027071633) (lf 810737552788455440) (lf 14027071633) (lf 14027071633)) (node (lf 4362543145) (lf 8265069192104676802624) (lf 4362543145) (lf 4362543145)) (node (lf 1777863) (lf 6124958620587021942796) (lf 1777863) (lf 1777863)) (node (lf 68727329415253) (lf 8707800041680603316260) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1008911880453079184) (lf 1135017070347386952) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8523358271) (lf 1062965520066510862) (lf 8523358271) (lf 8523358271)) (node (lf 794719) (lf 130851279847436) (lf 794719) (lf 794719)) (node (lf 1121531563521802424) (lf 8560136028093227171896) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723149) (lf 131953475846196) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035209) (lf 14161477688) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 6936804515414115024916) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11611021453) (lf 3514795) (lf 11611021453) (lf 11611021453)) (node (lf 29140480991253) (lf 8855247895680004816936) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206735) (lf 6789140484234552836104) (lf 15101206735) (lf 15101206735)) (node (lf 9298240007368016167084) (lf 13154648132) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283269) (lf 12886237248) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614280873) (lf 9298276022413756923988) (lf 136901614280873) (lf 136901614280873)) (node (lf 729173) (lf 936836692819181580) (lf 729173) (lf 729173)) (node (lf 139104664576213) (lf 8781478932684030279718) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274414894044026257412) (lf 123154966773776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 122606956314666) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8302034753247350751392) (lf 6125057700878335901710) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2072701) (lf 7674728343549600366652) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 136352864600136) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027415693) (lf 14161576004) (lf 14027415693) (lf 14027415693)) (node (lf 132506789388489) (lf 846766900637040676) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 711647915559436422) (lf 3285391) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915996995749) (lf 8265096202707324796972) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085524113) (lf 7231889363602151653384) (lf 123709085524113) (lf 123709085524113)) (node (lf 1080995317913796814) (lf 8781397866791225835556) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080595987) (lf 15033983072) (lf 2080595987) (lf 2080595987)) (node (lf 12819259547) (lf 1004380791624548364) (lf 12819259547) (lf 12819259547)) (node (lf 1007709) (lf 8781397853597086302220) (lf 1007709) (lf 1007709)) (node (lf 9150688575524852891828) (lf 6936777505910978658346) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 92370185240710) (lf 7084360451406527102992) (lf 92370185240710) (lf 92370185240710)) (node (lf 565315) (lf 1826976) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 93468018163726) (lf 1892547) (lf 1892547)) (node (lf 1139548160517701820) (lf 114361960628286) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 110512261111941) (lf 3227973) (lf 110512261111941) (lf 110512261111941)) (node (lf 1360147564766478350) (lf 138553498501216) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1062963874826322060) (lf 6272523563778688778248) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7449960491) (lf 11141382182) (lf 7449960491) (lf 7449960491))) (node (node (lf 79724190736521) (lf 3506553) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 9150512901047276126260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 8560145008904202862600) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194349) (lf 8707691955289546227748) (lf 16175194349) (lf 16175194349))) (node (node (lf 105014166282383) (lf 810740302842593320) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810925) (lf 1071972719187050508) (lf 68723570810925) (lf 68723570810925)) (node (lf 2056403) (lf 7674692288364302270476) (lf 2056403) (lf 2056403)) (node (lf 1144050661371822310) (lf 114360618450986) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 11342766245) (lf 116558836432926) (lf 11342766245) (lf 11342766245)) (node (lf 8412670170696942895236) (lf 1004396186532397094) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 114358739402766) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 130855843250256) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 1106053) (lf 3326211) (lf 130857722298476) (lf 1106053)) (node (lf 12416524453) (lf 139648580960286) (lf 12416524453) (lf 12416524453)) (node (lf 13490512007) (lf 1044957720237375526) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 8781713106670514438158) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812293645844612) (lf 3424585) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16174817453) (lf 138555109113976) (lf 16174817453) (lf 16174817453)) (node (lf 61028331806735) (lf 76974940848136) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726059) (lf 936842191719497770) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059465) (lf 3391869) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825623079) (lf 9150666023434607001652) (lf 3825623079) (lf 3825623079)) (node (lf 8117540287063797563540) (lf 114358336749576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177937) (lf 7674692301558441803812) (lf 16175177937) (lf 16175177937))) (node (node (lf 8191210140627843104910) (lf 954862082686615587) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953559213) (lf 116009215311886) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 7674728317161321299980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164280) (lf 129753781469226) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 872488965) (lf 3522833) (lf 872488965) (lf 872488965)) (node (lf 1053936882281627786) (lf 116559775957036) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877768) (lf 1062965522482430002) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 6567779561946705330196) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 7600923336363444011038) (lf 16308936883) (lf 16308936883)) (node (lf 44535523123217) (lf 801728703729385480) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980484331) (lf 12349341752) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (node (lf 991289) (lf 9150539929242110165056) (lf 991289) (lf 991289)) (node (lf 1728663) (lf 8781289767206029213708) (lf 1728663) (lf 1728663)) (node (lf 66528305913909) (lf 9003056033251550101540) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 417827) (lf 1144046259834699888) (lf 417827) (lf 417827)) (node (lf 1040447) (lf 122606285127700) (lf 1040447) (lf 1040447)) (node (lf 1827023) (lf 738678309348737038) (lf 1827023) (lf 1827023)) (node (lf 8523849851) (lf 107764488110136) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 113262583201856) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262138234951729288) (lf 1004417078730031164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820840) (lf 104463537258516) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43432789811215) (lf 3342691) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524332597) (lf 9371954888128416448552) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858284177) (lf 8707601867903835865096) (lf 114912858284177) (lf 114912858284177)) (node (lf 7584211023) (lf 1099005863165591656) (lf 7584211023) (lf 7584211023))) (node (node (lf 954862087049461892) (lf 13422362691) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136351858458792) (lf 1004392885984198664) (lf 136351858458792) (lf 136351858458792)) (node (lf 729161) (lf 10738565132) (lf 729161) (lf 729161)) (node (lf 139104933028021) (lf 107763280150566) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 125906229502117) (lf 6198817656675055681552) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421881) (lf 122608164274236) (lf 106115691421881) (lf 106115691421881)) (node (lf 876645) (lf 90169483231246) (lf 876645) (lf 876645)) (node (lf 14020088513050675216444) (lf 8781587031169715273788) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208417415) (lf 3277117) (lf 11208417415) (lf 11208417415)) (node (lf 2886000655) (lf 131955220676686) (lf 2886000655) (lf 2886000655)) (node (lf 15906513093) (lf 1071986468652433516) (lf 15906513093) (lf 15906513093)) (node (lf 136905372803241) (lf 1071946882005975076) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927828394254614662) (lf 3482023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573461) (lf 8265006135112823734324) (lf 134702322573461) (lf 134702322573461)) (node (lf 1745107) (lf 93467615510536) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 7674611236765148987428) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 16912449571) (lf 1269907) (lf 1269907)) (node (lf 16845791403) (lf 1004392886252634124) (lf 16845791403) (lf 16845791403)) (node (lf 1007691) (lf 7674611223571009454092) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 8560136020396645777450) (lf 8523817079) (lf 8523817079))) (node (node (lf 1384489) (lf 9150512881256066826256) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 1004406082002976804) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 101164599672846) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902398014) (lf 9002947964452679057476) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 109962437656616) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 14966636582) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 134149948997646) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3359055) (lf 1006739467) (lf 1006739467)) (node (lf 16174620817) (lf 7600815249972386922526) (lf 16174620817) (lf 16174620817)) (node (lf 100949364644900102929432590) (lf 7231763262812585050120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 11409817642) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 1396180759832100914) (lf 7600959383852160712768) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 778329) (lf 127552476479496) (lf 778329) (lf 778329)) (node (lf 16846332147) (lf 103365099356196) (lf 16846332147) (lf 16846332147))) (node (node (lf 123705863954577) (lf 1135014320561684532) (lf 123705863954577) (lf 123705863954577)) (node (lf 16980091053) (lf 1004393985898496014) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 8781587004781436207116) (lf 8389369941) (lf 8389369941)) (node (lf 13872496542763149099064) (lf 9002839868166017318962) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 138550008840236) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 1004406083345154104) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 90169885884436) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206988890464952330) (lf 3539287) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 33538930286643) (lf 9371810767442782191646) (lf 33538930286643) (lf 33538930286643)) (node (lf 62128917192777) (lf 936836692550746120) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 1062952876890751036) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 11544059948) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 9372026958916594040896) (lf 66524279119913) (lf 66524279119913)) (node (lf 1630359) (lf 747685508469276684) (lf 1630359) (lf 1630359)) (node (lf 112434676557187077582389300) (lf 130852890460196) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1466531) (lf 92368640737296) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 9932791828) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 846764700405825550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599019) (lf 127555697705016) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1105927) (lf 3162411) (lf 1105927) (lf 1105927)) (node (lf 12684992677) (lf 136352327729216) (lf 12684992677) (lf 12684992677)) (node (lf 1695947) (lf 1071979319478042684) (lf 1695947) (lf 1695947)) (node (lf 108807751488355205353373736) (lf 129752305074196) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 87420906365067) (lf 3309929) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538661720085) (lf 9297969755648862617644) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101206729) (lf 6789149491433807593480) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735783) (lf 16375873652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86871553228934) (lf 14227767331) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819341483) (lf 950362884595482632) (lf 12819341483) (lf 12819341483)) (node (lf 16711885013) (lf 6789140486433576091660) (lf 16711885013) (lf 16711885013)) (node (lf 139104664461525) (lf 8707908129171172032550) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412490009117514285188) (lf 9297870661063897497616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691389089) (lf 127558315409512) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 8707610878401625505806) (lf 1892581) (lf 1892581)) (node (lf 139105067180221) (lf 127555966140476) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2751602697) (lf 3440961) (lf 2751602697) (lf 2751602697)) (node (lf 7449436175) (lf 123159530176596) (lf 7449436175) (lf 7449436175)) (node (lf 15906513037) (lf 15973638254) (lf 15906513037) (lf 15906513037)) (node (lf 9150666052579048063144) (lf 801732003874881574) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44531361898505) (lf 3309941) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025317) (lf 7822320306140008218676) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 9002839845076273135624) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 6789203550022498926628) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1288081174635470874) (lf 17046683683) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 1126004373065121946) (lf 1004407179904008204) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810635) (lf 93467883945996) (lf 1810635) (lf 1810635)) (node (lf 1040503) (lf 104465013653546) (lf 1040503) (lf 1040503))) (node (node (lf 31338833174537) (lf 9298275985030361579536) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295834821) (lf 1044957720103157796) (lf 14295834821) (lf 14295834821)) (node (lf 1876069) (lf 8781505941087655018510) (lf 1876069) (lf 1876069)) (node (lf 140204578824383) (lf 130855037943876) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 15637749897) (lf 131952670539816) (lf 15637749897) (lf 15637749897)) (node (lf 57729259986953) (lf 950373881993625642) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 801728704534691860) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403029131) (lf 3539279) (lf 10403029131) (lf 10403029131)) (node (lf 131952939434128) (lf 9371702681051725103134) (lf 131952939434128) (lf 131952939434128)) (node (lf 8781650092566125297862) (lf 8781289765007005958152) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930667) (lf 1044932980823097394) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14026940557) (lf 3506559) (lf 14026940557) (lf 14026940557)) (node (lf 4362543157) (lf 9298059838636526469184) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856315781190) (lf 134149546344456) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 9224480056519836713138) (lf 7674728330355460833316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123156108132496) (lf 1135014321366990912) (lf 123156108132496) (lf 123156108132496)) (node (lf 1564735) (lf 1004407180038225934) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 127552744914956) (lf 1810645) (lf 1810645)) (node (lf 136904835801273) (lf 114361155321906) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630683653) (lf 3522841) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 113261777895476) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906181) (lf 1062972119954849848) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129454243881) (lf 6936777493816350752788) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9731940491) (lf 3440993) (lf 9731940491) (lf 9731940491)) (node (lf 33538661834789) (lf 7084360464600666636328) (lf 33538661834789) (lf 33538661834789)) (node (lf 12396644407632502259728) (lf 10738532360) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980484325) (lf 12751994942) (lf 16980484325) (lf 16980484325))) (node (node (lf 5704687637) (lf 12080144436) (lf 5704687637) (lf 5704687637)) (node (lf 8120639529) (lf 9298276015816687157320) (lf 8120639529) (lf 8120639529)) (node (lf 6510288981) (lf 846764700271607820) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028083) (lf 7010591501604692099110) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88255274414894044227608610) (lf 109960827043856) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 122606553661476) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 1071944681774759950) (lf 123709890896033) (lf 123709890896033)) (node (lf 2089211) (lf 134152767569976) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 2617368583) (lf 2617368583)) (node (lf 15906349229) (lf 116561655005256) (lf 15906349229) (lf 15906349229)) (node (lf 13893197963) (lf 1071979319612260414) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915945) (lf 765702107344224292) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113810124972175) (lf 3244397) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973740197) (lf 8855364991469339918380) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206673) (lf 8781397851398063046664) (lf 15101206673) (lf 15101206673)) (node (lf 140203773452495) (lf 7674593222366639472676) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261056277933621256) (lf 15033172003) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12684976283) (lf 1071979315988381704) (lf 12684976283) (lf 12684976283)) (node (lf 1117015867454554312) (lf 8707601870102859120652) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9298276040563618513108) (lf 8781713119864653971494) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 335911) (lf 9371702673355143708688) (lf 335911) (lf 335911)) (node (lf 12953559201) (lf 134154579869812) (lf 12953559201) (lf 12953559201)) (node (lf 1876131) (lf 8560054940210190172174) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703836) (lf 130854501072956) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600015) (lf 139652204838996) (lf 7449600015) (lf 7449600015)) (node (lf 15906611341) (lf 720652915320127496) (lf 15906611341) (lf 15906611341)) (node (lf 9150666052578913616040) (lf 1044926383753330726) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1225023080250851340) (lf 3424633) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460757) (lf 9298059832039456702516) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974708232082422267924) (lf 8560136001704948105224) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792527921232) (lf 6936804524210208047140) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 88521357615247) (lf 878294296917508126) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977645) (lf 1044957718492545036) (lf 35738221977645) (lf 35738221977645)) (node (lf 2056415) (lf 9002839847275296391180) (lf 2056415) (lf 2056415)) (node (lf 16712130791) (lf 8560226092389193351210) (lf 16712130791) (lf 16712130791))) (node (node (lf 57728185999397) (lf 105563719991326) (lf 57728185999397) (lf 57728185999397)) (node (lf 15369674949) (lf 1071979317867429924) (lf 15369674949) (lf 15369674949)) (node (lf 7047258149) (lf 8560226076996030562318) (lf 7047258149) (lf 7047258149)) (node (lf 1148553160883421374) (lf 127557308317776) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 3020251147) (lf 98967589650476) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874249) (lf 1062972119015325738) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1062937482922655764) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 9371720695450234617886) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 81372987424776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788191944845590572) (lf 936849888300892216) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7674566190327676371080) (lf 878307490117713936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 532537) (lf 8855365002464456196160) (lf 532537) (lf 532537)) (node (lf 2023641) (lf 6272532573176966791180) (lf 2023641) (lf 2023641)) (node (lf 68727329415221) (lf 8781587017975575740452) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 123158188531856) (lf 1117009268907638868) (lf 123158188531856) (lf 123158188531856)) (node (lf 4362592287) (lf 1062972117136277518) (lf 4362592287) (lf 4362592287)) (node (lf 778319) (lf 134149814779916) (lf 778319) (lf 778319)) (node (lf 9187586568371679461560) (lf 8707709980683172020280) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 11074084997) (lf 11074084997)) (node (lf 11611234469) (lf 136351522422836) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906121) (lf 14966784056) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 9002839851673342902292) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11610988677) (lf 3539297) (lf 11610988677) (lf 11610988677)) (node (lf 64324987412517) (lf 9150395800859894513704) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 6936714436824497684488) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 1062963872007028816) (lf 1957999) (lf 1957999))) (node (node (lf 98966046916740) (lf 12885450816) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184553) (lf 1004379691844468744) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288969) (lf 1044923083876270092) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576181) (lf 101166210285606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517413531813) (lf 131951059927056) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 116010423418930) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714764448) (lf 6936714440123032567822) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 68727329366077) (lf 8560172059089269456956) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 138551887888456) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906463941) (lf 1062977070374420584) (lf 15906463941) (lf 15906463941)) (node (lf 132506789388457) (lf 882795697656070180) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7600770206283894702214) (lf 3375473) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915996995733) (lf 9150666019036560490540) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178546321) (lf 7674611221371986198536) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144046262788374734) (lf 91270471270436) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 2080595979) (lf 16107462768) (lf 2080595979) (lf 2080595979)) (node (lf 16845889715) (lf 950340894631034892) (lf 16845889715) (lf 16845889715)) (node (lf 761883) (lf 91268860657676) (lf 761883) (lf 761883)) (node (lf 9298262528114529304756) (lf 97867943788586) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 126455112851618) (lf 9150395787665754980368) (lf 126455112851618) (lf 126455112851618)) (node (lf 581699) (lf 1004393987374891044) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 7674647253467540111374) (lf 1892515) (lf 1892515)) (node (lf 9335178535360133824700) (lf 127556100358206) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 110512261177481) (lf 3260741) (lf 110512261177481) (lf 110512261177481)) (node (lf 12953428137) (lf 139653010145376) (lf 12953428137) (lf 12953428137)) (node (lf 1062970472298791052) (lf 7674476113383164837896) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 109412288176133265261412394) (lf 801734202898137130) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 88520417992845) (lf 3539321) (lf 88520417992845) (lf 88520417992845)) (node (lf 9002857885867424759956) (lf 9298086853637220974644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 8707745983091911983112) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074449) (lf 8781478931584518651940) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87421577519247) (lf 1144006675268616232) (lf 87421577519247) (lf 87421577519247)) (node (lf 1423172670715232300) (lf 1071979316256817164) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1728667) (lf 8707709956493916209164) (lf 1728667) (lf 1728667)) (node (lf 2039929) (lf 8707908131370195288106) (lf 2039929) (lf 2039929))) (node (node (lf 101716168335525) (lf 123155906297886) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 1004403883113906214) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 8707908115977032499214) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 134154378182736) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 1138821) (lf 3350935) (lf 134156257230956) (lf 1138821)) (node (lf 11342749833) (lf 94569274638376) (lf 11342749833) (lf 11342749833)) (node (lf 15503843527) (lf 1062965521677123622) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 129751902421006) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812294115631238) (lf 3457353) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16174653585) (lf 139654620758136) (lf 16174653585) (lf 16174653585)) (node (lf 100949364644900102929465414) (lf 720654014831771656) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 1044928582776586282) (lf 16846282987) (lf 16846282987))) (node (node (lf 10805715087) (lf 3416479) (lf 10805715087) (lf 10805715087)) (node (lf 4228325415) (lf 9298276004821570879540) (lf 4228325415) (lf 4228325415)) (node (lf 9003002018649834406036) (lf 8707908112678497615880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145169) (lf 8560136017098110894116) (lf 16175145169) (lf 16175145169))) (node (node (lf 8191210140627843072142) (lf 954870335466537012) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980123837) (lf 122606285078542) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 107761535320076) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466033208) (lf 130853293113386) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 14161428530) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 6789140490831622602772) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887652990688889487364) (lf 3424599) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308920467) (lf 7822284265248361283614) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192783) (lf 828750301493657608) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726061) (lf 882808891795603516) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 11274616867) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 9298113881832055013440) (lf 4362543157) (lf 4362543157)) (node (lf 1827015) (lf 720657313635139596) (lf 1827015) (lf 1827015)) (node (lf 68727329300565) (lf 127554355527716) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 950349691261059092) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 747685508603494414) (lf 2089183) (lf 2089183)) (node (lf 8389615723) (lf 8707800052675719594040) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 116561118134336) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 1062965523153518652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 8707800032884510294036) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5301739535) (lf 3178857) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 9372026945722454507560) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353743) (lf 8781388844198808289288) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735119) (lf 15570567272) (lf 8523735119) (lf 8523735119))) (node (node (lf 116560313360516) (lf 13423370312) (lf 116560313360516) (lf 116560313360516)) (node (lf 136352328261800) (lf 1004393985495842824) (lf 136352328261800) (lf 136352328261800)) (node (lf 991321) (lf 6125057699778824273932) (lf 991321) (lf 991321)) (node (lf 136905641205973) (lf 8560226090190170095654) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 125905692565637) (lf 7084261372214724771856) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575613) (lf 122608298491966) (lf 12953575613) (lf 12953575613)) (node (lf 942181) (lf 6272640660667535507470) (lf 942181) (lf 942181)) (node (lf 14020088513050138345532) (lf 114361826410556) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 7449436199) (lf 136353267253326) (lf 7449436199) (lf 7449436199)) (node (lf 14027366541) (lf 1099008065611399276) (lf 14027366541) (lf 14027366541)) (node (lf 132506789159081) (lf 1098968479770247204) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 9150449850652492824628) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728707) (lf 8560117987306438590472) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 8560054952304818077732) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269899) (lf 16912769148) (lf 1269899) (lf 1269899)) (node (lf 855787295240175770) (lf 1004393985764278284) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 614427) (lf 8560054939110678544396) (lf 614427) (lf 614427)) (node (lf 8121147495) (lf 8707709972986590625834) (lf 8121147495) (lf 8121147495))) (node (node (lf 31338833174565) (lf 9298086833846011674640) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940559313576148996) (lf 1004407181514620964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990819) (lf 7674692289463813898254) (lf 1990819) (lf 1990819)) (node (lf 14093884496544365527102) (lf 114362363281476) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 113260972589096) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 1004403883382341674) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 738678309751390228) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3440975) (lf 2885787659) (lf 2885787659)) (node (lf 16174817425) (lf 8264898036627138740254) (lf 16174817425) (lf 16174817425)) (node (lf 100949364644899552838074382) (lf 7674485120582419595272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 828760198708920370) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 3408255) (lf 114908697043081) (lf 114908697043081)) (node (lf 1396180759429398566) (lf 7822320312737077985344) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 729159) (lf 8781713103371979554824) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 8560145024297365651492) (lf 16443662515) (lf 16443662515))) (node (node (lf 123708011454623) (lf 1144013272338382900) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138605) (lf 1004396184921784334) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101305045) (lf 114358605185036) (lf 15101305045) (lf 15101305045)) (node (lf 136905775456441) (lf 101167015591986) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 139649520484396) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311039013061) (lf 1004407182856798264) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 91269397528596) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206988890263601156) (lf 3318163) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 31339638579237) (lf 9150512888952648220702) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750363153) (lf 1044923083607834632) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980517101) (lf 1098981673909780540) (lf 16980517101) (lf 16980517101))) (node (node (lf 5704425491) (lf 13087637548) (lf 5704425491) (lf 5704425491)) (node (lf 8120639541) (lf 9298276011418640646208) (lf 8120639541) (lf 8120639541)) (node (lf 2023575) (lf 765699906978791436) (lf 2023575) (lf 2023575)) (node (lf 112434528969722038816768052) (lf 134151425392676) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1351717) (lf 94567664025616) (lf 1351717) (lf 1351717)) (node (lf 140200686117023) (lf 14161182740) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 882793497424855054) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072827) (lf 9003074058645175894072) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1006706695) (lf 3244331) (lf 1006706695) (lf 1006706695)) (node (lf 11611185293) (lf 138551351017536) (lf 11611185293) (lf 11611185293)) (node (lf 1925323) (lf 1098994320172548156) (lf 1925323) (lf 1925323)) (node (lf 136905372803303) (lf 130851816718356) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113809185431691) (lf 3342697) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325524299813) (lf 8855337969871575646252) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948553) (lf 6936723444023752441864) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058063) (lf 6272640672762163413028) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3825377289) (lf 14228414548) (lf 3825377289) (lf 3825377289)) (node (lf 12819341467) (lf 1044957718224109576) (lf 12819341467) (lf 12819341467)) (node (lf 15101272265) (lf 6936714439023520940044) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461493) (lf 8781695105466144456742) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412526037914533249156) (lf 9371657637358869921808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575585) (lf 129756533358700) (lf 12953575585) (lf 12953575585)) (node (lf 1925349) (lf 8781397854696597929998) (lf 1925349) (lf 1925349)) (node (lf 139104664527037) (lf 8781713131959281877052) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4899086345) (lf 3473729) (lf 4899086345) (lf 4899086345)) (node (lf 4228177935) (lf 131955623329876) (lf 4228177935) (lf 4228177935)) (node (lf 15906611397) (lf 15973736558) (lf 15906611397) (lf 15906611397)) (node (lf 8855486620552901755048) (lf 828753601639153702) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44531361882121) (lf 3252619) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025301) (lf 8265042163909842763828) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 101164197019656) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 6936777502612443775012) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1288081174635470862) (lf 17046986878) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1126003272882405530) (lf 950367282910494732) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056413) (lf 6936777489418304241676) (lf 2056413) (lf 2056413)) (node (lf 974951) (lf 7674728333653995716650) (lf 974951) (lf 974951))) (node (node (lf 57728185999399) (lf 92369580261406) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369576645) (lf 1062965521542905892) (lf 15369576645) (lf 15369576645)) (node (lf 7315726437) (lf 104463134605326) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443678942) (lf 8707908152260916215888) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204363) (lf 3195149) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 136350717116456) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874309) (lf 1004417077522071594) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 828750302298963988) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3244369) (lf 11476770955) (lf 11476770955)) (node (lf 131954281644176) (lf 7379472335485979164702) (lf 131954281644176) (lf 131954281644176)) (node (lf 8191291231262545068174) (lf 78074452492296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930661) (lf 1098976176351641650) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10805715081) (lf 3539327) (lf 10805715081) (lf 10805715081)) (node (lf 466997) (lf 9371846814931498893376) (lf 466997) (lf 466997)) (node (lf 1777875) (lf 720654015100207116) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 8560172045895129923620) (lf 2007157) (lf 2007157))) (node (node (lf 123158188531870) (lf 1144021520621748288) (lf 123158188531870) (lf 123158188531870)) (node (lf 532543) (lf 1004417075643023374) (lf 532543) (lf 532543)) (node (lf 16980353237) (lf 8781713105571002810380) (lf 16980353237) (lf 16980353237)) (node (lf 1121531563521933528) (lf 134152364916786) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 116560312827956) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 1071979319209607224) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 9002812830075578630164) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11610988683) (lf 3473761) (lf 11610988683) (lf 11610988683)) (node (lf 33538661834773) (lf 7379508369780556333096) (lf 33538661834773) (lf 33538661834773)) (node (lf 12396716465226540187664) (lf 6125057697579801018376) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15906676909) (lf 1044942876427747396) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981059645083369476) (lf 13087703092) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115288703145) (lf 9372081009808703979598) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973385289) (lf 855771899526365196) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320661) (lf 8560118003799113007142) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88255274378863047984037892) (lf 113259361976336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356260921) (lf 116009618112550) (lf 35738356260921) (lf 35738356260921)) (node (lf 123709622460577) (lf 1098966279539032078) (lf 123709622460577) (lf 123709622460577)) (node (lf 2056435) (lf 8707718990081450033212) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4765048839) (lf 3277107) (lf 4765048839) (lf 4765048839)) (node (lf 15906218125) (lf 123158724870216) (lf 15906218125) (lf 15906218125)) (node (lf 14027415749) (lf 14966833214) (lf 14027415749) (lf 14027415749)) (node (lf 128108608430249) (lf 801730904363253796) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955787) (lf 3309933) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973740181) (lf 9150512896649229615148) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948497) (lf 91268592222216) (lf 16174948497) (lf 16174948497)) (node (lf 9372026984762366017742) (lf 8560036937906308562980) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 153937533927432) (lf 15033720928) (lf 153937533927432) (lf 153937533927432)) (node (lf 16845873323) (lf 14161084424) (lf 16845873323) (lf 16845873323)) (node (lf 778333) (lf 90169349013516) (lf 778333) (lf 778333)) (node (lf 9298276040563618513076) (lf 129753513033766) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 319495) (lf 9150359758868735950864) (lf 319495) (lf 319495)) (node (lf 12953526433) (lf 134155385176180) (lf 12953526433) (lf 12953526433)) (node (lf 1925351) (lf 8707628892800135020558) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703804) (lf 134153036005436) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 110510650499207) (lf 3178821) (lf 110510650499207) (lf 110510650499207)) (node (lf 1360147564766511142) (lf 131956428636256) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 1062970472298791108) (lf 6051162634893771505672) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449976939) (lf 1062940782262845478) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023080250851336) (lf 3449251) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 8265069185507607035956) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 8707709954294892953608) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 7674674287159932289060) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88521357582479) (lf 878296495940796446) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311925) (lf 1062965519932293132) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826971) (lf 101164465455116) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 8707800044979138199594) (lf 17114783987) (lf 17114783987))) (node (node (lf 57727112224777) (lf 109961766567966) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295801989) (lf 14161313828) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 8707800029585975410702) (lf 7315693637) (lf 7315693637)) (node (lf 9408965512754617893054) (lf 8781713142954398154832) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597587) (lf 3375377) (lf 1597587) (lf 1597587)) (node (lf 10994736873683535806474) (lf 105564659515436) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877828) (lf 1071979318270083114) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1071944682177413140) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3473749) (lf 11476885643) (lf 11476885643)) (node (lf 7717937171) (lf 7600869293167915466782) (lf 7717937171) (lf 7717937171)) (node (lf 1712209) (lf 738678308946083848) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 1044936279357980728) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 1080971122617221136) (lf 1204243) (lf 1204243)) (node (lf 8120705081) (lf 9298086860234290741312) (lf 8120705081) (lf 8120705081)) (node (lf 1777815) (lf 6936615359831718608908) (lf 1777815) (lf 1777815)) (node (lf 68727597867109) (lf 114360215797796) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 303139) (lf 1135023667417153620) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 1071979316391034894) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 720657313769357326) (lf 1040479) (lf 1040479)) (node (lf 1121531562716496056) (lf 9002857885863061717048) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 13221568645) (lf 13221568645)) (node (lf 12684992683) (lf 138550545711156) (lf 12684992683) (lf 12684992683)) (node (lf 8560262142083443769540) (lf 1004407183125233724) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 101165002326036) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 774698310208405636) (lf 3162467) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412501) (lf 9150449844055423057960) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448465) (lf 7010501413119470108680) (lf 14027448465) (lf 14027448465)) (node (lf 7584211051) (lf 1071971071261786192) (lf 7584211051) (lf 7584211051))) (node (node (lf 116558232961156) (lf 13087801408) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532881064) (lf 1004380791356112904) (lf 105565532881064) (lf 105565532881064)) (node (lf 8120967257) (lf 1062937482385784844) (lf 8120967257) (lf 8120967257)) (node (lf 134706483601589) (lf 8560136018197622521894) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125905692598437) (lf 136349106503696) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028284) (lf 122607493185586) (lf 175926223028284) (lf 175926223028284)) (node (lf 1013431976714698912) (lf 8560027918612425900046) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 68726792364093) (lf 107764756545596) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884109) (lf 139651399532616) (lf 130304812884109) (lf 130304812884109)) (node (lf 13624713357) (lf 1071984269629177960) (lf 13624713357) (lf 13624713357)) (node (lf 136904835899561) (lf 936838893184614436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927820697673220230) (lf 3408241) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702859460787) (lf 9372026947921477763116) (lf 134702859460787) (lf 134702859460787)) (node (lf 132506252353681) (lf 8560054936911655288840) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788341966) (lf 6567806592340562624548) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10671579283) (lf 16107724912) (lf 10671579283) (lf 10671579283)) (node (lf 12819194011) (lf 116009215295500) (lf 12819194011) (lf 12819194011)) (node (lf 680011) (lf 6567806579146423091212) (lf 680011) (lf 680011)) (node (lf 9298276040562678857908) (lf 101166478721066) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1035920284480454790) (lf 9297969740255699828752) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1614019) (lf 950352990869733412) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 8781451897892126474254) (lf 1990891) (lf 1990891)) (node (lf 1139544861982818492) (lf 129755123646526) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 756683911430455428) (lf 3293509) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611218065) (lf 136355548954736) (lf 11611218065) (lf 11611218065)) (node (lf 1062970471896088716) (lf 8559919828922833928200) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040960235) (lf 828755800662409258) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956877) (lf 3187075) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 8855392017465150701620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206549) (lf 107761266884616) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194345) (lf 9002839860469435924516) (lf 16175194345) (lf 16175194345))) (node (node (lf 105014032031887) (lf 900814494413422636) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900736126696718380) (lf 1098994316951322636) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 2056395) (lf 103363488743436) (lf 2056395) (lf 2056395)) (node (lf 66528440295481) (lf 8781695107665167712298) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416524455) (lf 131951999451166) (lf 12416524455) (lf 12416524455)) (node (lf 5302198343) (lf 950362886608748582) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 8781695092272004923406) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 129757942218856) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p37835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x460e486890b223944de89b8868a17f139485f484190ea21028c0ce9b1d5e0b2472d517f8b2213542dd517d863a3a928bdc3a50fc945e61678ef290bb23dc42e5177916a45d647b882ea2e71dd43b885eaa1c343840b65171920e24143e3516f8b2645b63d787d8a2d721a4438890d117620dc45c816d0aba16c28b4c39b2222447286ed0dd1215459e2d383af0306160c3f8513da27a20da8b2c4930db51ece3d987b10bd5458e27487b10e2944be300866e907f20fc89783bea2c3169c3da83b10fed457e06a8496a2bb13942ca8506a2b71394283515987da140a8abc4bf089a11e28aac6010d75454e2728502a2a322ec45c514f8b2a1612815d02b02a5453619f8ea48113052c2028530810f021c0028088a297164c3ec50f18cb243c28a4c31d07811e8630f86010f41451e2d080c302dd451626985b8a2871ce43a485eaa2831dcc2d387350e821ea43f7913f8d921b342f551398b3644e480b510786ee441a89ec90d116144ee3b0879ea27322c489bc90d106e05b244ec327113943fe29d84e321fd218643a8860a26b405c899c3bd226322e4897c8bb10e12276271853b026a054c415882d121a241c41b889d02da157427951058b124412896c5530cc61e7a895c5a30aa24422894c8b1224f243448551258f4a405c458890d1216445a891c7af2243166435787daa23f1e9488ec59f0eda0e6c3f25105826a441288dc1630b5240741b58149055144664589016a22f167c3b683a70fc944561d4816ca2271f94888c90b121a21a41de510f8d861f9a886c76d0736440a87bc5a321ed442e2008446a07b40f43e24909920e2412450c8a1117624243e251098b2216f2883c7c5207a405a882c4e30a6a13cc3269016a207167c3d290d90fca44064828907121d43fe279815321fb2274483882ca1f71ed43b990f98b4e0eb43f850f78aa243a287ac61f0fdd43ce3e285b1207b40f448250f18ee6169c32785eb0f661b243f750ef89ca1d1c34485eaa1db1cd43a085eaa1d722ec41f50e98b2616f2873c52f0f3543963c390e3917222ec47d50e1877a437e41b90dd921a21a286dc5a70ee61fc286cc7a50f89418e2d19062a1af1d2c86ac54d0f3506de01b81b6a1a716541f68504a1a30ccc2a38156a19f025c832462f8c5e18b429850cd8d161b6285dd0bb0e1e007c2f541e1835218bc0f050cb91f620ce45d8832a193183c280875ea18f180433650c581fe02fa861c7030c021894101866ca183189410188d8a0a7146c28e905291b7211c1bf886591b6219285fc58f0a0d42f604e822487d70f6c1f550bb835a0b6438782a890ff22bc43f50b988c211d42c250b78806111a85ac7cf072542ce09390b1808204f2857c4710b0942b61e58298a157101401050a9811e02ba853c3db09de0fa2852c54b0a61428e024850102891e8637b866e83c3019c0f047998f3214743d048cb91de232a850c67f0d75427e0b381650041205e4808816a13b16643ec509b921a23c284cc5df0db11fe63fc8002a12f018c11285d703c51fee3fd8002a12b183435d468d8d1a1612849c8ef11a942461ed85fb09de0faa847c1a7008e0bc40e8508d88de11742c2485591fe215241ac1571017202c41a508b8afe11f2401c731026e200c47647d78fae15bc3ef50898c3e19b2843c87d11d7236c47547ff8e1621f43ff88eb064a1cba842c1a7008609640e448d980c6077a403c80711b1420e04788d3043d42060d3804b0c26073a462c5cb100e231283fc6810d06161283ec1a70c221c3c0e88009055141ee3878756890307ec0d3907b039a17342e78480a0f7001400381df0bae089283cc6850449215e3ff8856a0ef213440a482987be012c30983fa9007200c414484d91fe2132240c1df001e089223dc4810ada11ea83ac45108f941ce057907191ae206e457881aa0df2064836c8ef10f541ae0d3804b0c260732834c8d5108b23bc42250678bf200cc0dd50658d160892469c69b109a23fc46950638b1e15242dd50618f9a095435d40e3921a20da070c0e1001e038a7edc70f05c61d6a4f6cfc7076e3f6a4f5c9dd13d61cac4f6505da0ba400a82fc9dd00de2bca559cab30c7e2b4282ed0070dca402282dc0a10b09416638786030ea9415e1e0905591ea23dc43650538b4616dc3f7857f0929202647d880910660552828c8e5110d19d62d1854f09b616ea339c6750b9a19ca827c5a309ca1524298504d8b4615442de504b8b4612ec2268496a06b169481a5049812e090405f5047886a10a429850458d161b6a821c68d044941061b7903f8f721edc2f5444982c20082221c4490a36110a344c6890d0e1612326c8b30c97241c44e45c38c9a170c325503d920e22ca81dc2051cb940e61028d2a9127202444950338a9e168c26090330ada16e281bc5a50802113425c8496a06b100424d50338802168c2608496a0631ed43f9502f8b4613342c885b8a05b1ebc3ee46df889a11da36ec6df0bae1b72815c837121a20aa814c7e5204f20fc45d891486d31a3c2c2436786d2160c1b350258292057c0c450238c0619aa810c6a5203f1ad42f5501d82c6060a80dc547064a1e1a80cc39902d9155e37486e71f911436271850d0aae13ca80bc59b0a6a16242d85015863a0c5c57350138a8216b2808c09501321612807c5e30b9e011c0e8500d824e0aa2805c19f036d) (ReplayFast.packedGroup 6 0x1f920b8c5a102e105ae2d0816a82df16840b747e78b3e1f9a3f1c59f0fc51fae2cf87ea891f1674247448d8b3a1232243c59d090d122e2ce848a8373067c0dc41b3833e06ca402c8bb1009222645d88888ffb23bc3fe480f91de203a3fdc9010ff522fe48088e890f3240443c482391ca208a453c8f7114d22be47b88f48cfb243433e4851921a2142433c867119d226643388989103219c4404811915e2042456c8ff11591fe647f87f88cfb234433e45cb9182172a456c8bf0b9522a646185ca8a2b22a428a48ab915a1452453c8a70a29201645585148007201400147fd8ffa000a2d6c59b0b594a262a085af8b3616ba943c2d902531c3c09482a8a2b3152c2ca91588fd3167c3f4501b8ed2406a80cc5a120310fce2cb83f2a1eb169c87a517f8b4645fa942c191239943a62d390e8a12300d484850bd835642f246cc1a911b1433e0d590ce9fb718447ed507d85c641f2821c1ab208540c62d3903083a3069c0e841cf834e073a1fdc3df07f51c562748714825713ac09541cb834e072a0e6c1a7039907260d381c883c706a40f145bf8b4616fa2dec5a30b7916ee2d185ba8b73168c2dc41df8352077a0eec1a903b9076e0d481da8a171394285450589ca1412284c4e50a11125e2d284968b83168c2e042258356089224cc5a5093112562d284948937169424d449d8b4a12723fbc5a70fed1fbe2d387ee8fe7169c3f942a9835a0aa2806c1ad2019061e2d48186830316a40c0501d8b5240720c1c5a9030506162d481848fe3169c3f847f58b4e1fd2849c54f21254a0e3d490daa2c71ddc8b150c183524302240c23d090140be2a7902ea04b16a481241898b520622940c4030a6149fe0b58567091149f620084c5088d49ee0088142a02715042cd815722ee404a41ac541106a405a93cc44d08f920d641a88bca4ef198c3cb5275a38e1e1a939c4d1088149c630187550bb219b21f9c4e50e9a0fca87ac77921e91a7e34f91c28fbf1aa43a787dea4df0b2c1698ef4a4db0f94220522d8896029423e50938b46164426685ba90f7424c43d4885a45a2212935c6070cdd49a63cd879f0e7243c2443c8e50a26221c21252678c7a46aa932c0cd01a20082931c4430882180c311866ca28b16448a245b18b3616c245cc59b0b6222e445d88fb24c1241e29f8906a4c31da43c3525f8a8e0cd4039864124bb055c865878aa4b711342c884bb08ed241e48387c4a4b30e948d3416d8b4205b28c5c1a72315495e86e83c0a4ab04b48ad525390d20efa3d6c7ad0f5617aa928c4bf08ed493e47b8884a49b0ee49058156a48f1aa4923482f905e23dc43683bca4970dcc3ec52498b264692923c69f0bd549161cb83c0a487164c8de490b921a167c48587e4a483168c874523fa1c61e2a887c59f221d46962d1818d2349457e2d48401098a457a91ec7690f1548ee05c8020a47348341e152378b4616f42dc84df89be064a8a2c5a3228947562d091d4a06b1af481a52358cfe470a567c63d0c822b3a919c3ff084948c6446881ea45f23d4916c8f711c1141e2a68506a457069c17d521fa43e1e5a914c7730f35487e37b834b0fad47d617d921f05f920de2d091f5106d200600188af1001489e18d83c0a0cb06ac83252258c0217aa911c16708a2161288ac5a1222948860fc8cc8a43f011c0e651ab8ed20c8c3c548758b4246aa412c875104948768ba8820a437342466381eb19a92236486888ca4331ebc1c587450fb1485e01d807ea42b00e405f5079835641e2909c3a523e148463cb916321e1483e42d8868a41b054c905d17510d9141e2728506a4131444188515989ca4562869c4e521a5481e02280bea40b22f4901c8730785238e47288e2a1cf147c87352018b321abc3ea51ff8eea193c3cb45038b321f521f9c3f30a0547f62cc8584a3f70e7c1e045078e86141a8fcc85b116147de2cc87daa3eb24348f9c869078147c60ea831090a7239442951ef861e07c40ab50e18b4243828f6c7650f4a0e7c88949078f0e24164838904a3d7242443550298b3e40a28ecc54723b147a68e58786a227167c88951e78e2e1f6209cc13b027200828f2c63b0849478e2cb87dca3c311342c251df8b0211fa8eec73b0bd5476e3c382d102a5439629f90170e4a43928d3c59b0b161e948d34837906e242c0b685690fc947660a990cb0f0d241e48388f2a327464c3c15029a05205b28dac5a72369475e2b7857106d547560b691d3a1be0f028e8c49301c1473e86e83bea39b168c8d251cb8c9623ca8e4c7250f0d440e3b29102a1e7166c29f858b21e5426e84d830c90b7243442d509ba136216a8e3d12711e147161ff88a5921a229428a51c38eee1de42f551c1a2620f028dfc569222d46f62d184d90a9e16e28ddc2b51cb121ce43a8872a373244c448c8e5112146de38b916ca36b1ea43f851b380de055a8d8c7510b2e1f628d7c397077946b62c9916ca3570e8c0b651a98e461e1a884c5a32211469e3f291290b61469626f85bea34716a41d8901ca343150c8cfc63b0f15467616581508b5b14f425685aca337035481b519989d216128cbc6250cdd2f4e36e8bd2a32b132c24d51938a2610928c8c59922db0e1c8b6517b8b3e1db48bd518f8a3e46128c6c69f0f5a1f528c5c607039546162d49184a31314f425785aea30f14a4297918587564072283c5970a0d)) (q (ReplayFast.packedGroup 6 0x404c5038337143a405c45a917527a304d40a95261a24e038c93091bf145d20d656d8835144d4d7633f85ea906b0f348da87770ef21d8429587a90fe64a0c1e98313106a1c5c9ae8a24a79f438c80d535d8626405c45a88af0f0e28aa41ac7d70cfe24b4512892f0bd61804305935d10692b365668a24a78701b45034acd945a2b6c5668a272786405a9e6c8a910fe0f9a9e4c7b506d54e0619a863d0f194dfe062938109152b365668a26a67719a43cf4acd85564f242c68a1f15b62b342069017096622cc45a88b70c9622bc8ba88e3254628ac9bf84f1279e0f94517933b0ee60c843cf8669140d4dfe1c1937ea677055c809806b2676281a9bfc7170f3219a49bf8a070f7a01b47e3843b19f149fe3d2927ea79703140b553c9943e2b6c5668a27202e22d445793c927964f3450f53cf8f4a2424325858d09e213cc3e287c1006a0df434b886320da0f9a9e6d261064244945038669272a28ba9e5d2a314554cee334933aa793287c93083cf278f0e8c7d15261935e062c4f84adb8a76150456d4acd944a4f145139017116a22bc9e392610e421c9456653c7866e499c50353c5944a28b45138a2b202e0ce49e1c8b3143a192c9b1501380da404a9e0c88110954efe50e872b14594ef636a86d30bd54eee40288faa773164c90c53b78bb21d5a9dac45108fd4ece42088fca76345442d853af8e1a1d5a9d6c093017d4eae4578786a75314ac22353a78802125294cd299274b22bc927929ca7474544944469f8d521a7a9d0c58108f94e7e022939d8c1e0fea9cdc3fb0c1611f28d5c64123554e663578599272f1ebc1c587dc8dbf12f436f5261862649829cac7730f3d49a63b99268a7271ea49c8c7730fdd4e3e3b692c6a71b1da43c1538b8cbe17aa974d24f115e4ba23afc3ff0ebd4e263b490e4a70f0be482c8300a70b224445b53838d264dfa9c0c56702d54dfe31986f4a6fb449c44687a50d821f8c289848ca6f7134c2df50ef8a9243ba9bcc3e50e2e454a9bbc06f25dd4dd61978786a6e747a4279534d8b3e1db49a6531fa63e244a9b8c48723721f8a9b7c0c502a24db68ba9308a6d714bc0c153698cca0cec3cc536787fe03149848425a49e109287ec13521fa4d8a9b2c42709de05429b1c58d026a1cac27953018a8a1c5c28583e52602109a9b0c57f08fd4d7e01f8080a6bb01ac222535b8f5e1f529acc05901014d5e31d9312a6ab1e9499cc76526714d4e1d89348a6a302049a7c01102794d363f1934b914e24429a4c7b50fe14d1e448883ca68b04d487f53438f5a16129a0c7af0b094cfe3d287e2a67b0cbc0a9533ba516111299cc6c10fc54cde01f803908f54cd62bf847d266711dc02283faa40f11dc0499206a663164c2dc532f808202fa996c44f0bd54ca6446912726514cae810844f08ed4ca624393278aca1f8a992c5690fc94c8e0719127237f46fc88a45158a2a4144212532188a61b2c24a531f9122122a98ec7a526371d943f1531986ca161298bc0c3075205bc81387e4a62b445c8e3901aa6274bbc865923ca623005c09e530f807211e2986c5d90ea94c2e04e9064a61320ec4478906a60f4bbc982d0cb203549b629d84e30b421da480d88f111e6229432583fd24da13c2981c3a725c6445a980c78102ad4bfe0968150a5fb1d943f252fb8d8e1fa297cc3e508f5495638b9254a47b0c9491e52f78802125a97ad1ff0f5a1f62979c31702ad4bc62288478a5df0c940ab52ed8eca469a975c3ff09114ba639091938c76464a973c6090d754b962278584a5c72454970d0eb02dd4b7e2a885b8a5bb412c96dc51b0b714b661ca92d782c6062296ac7cd0b0949f603e85530cd249f2969c48d23721f9a968c4870dda224e44988e6a59f0c940a952cd87fe4792965c14900414b263b292c78f4a1f92962c16303014b0e2a082a0a51b154c334928d08894b068e584f0a57f113424a52bd8b2616fa3afc6c509191d663af85d10eb14aee39092b98b1a43fa95bc5510b814ad63b4853b09c61c842c6901b11e223cc452864b082213c2959c5f520154ac62c487210c9b16bc32684f28257052409552af8c56078a956c6890db5200640088a8a5571b0c3f452a98a9e16e287ed0fd02a14a7694e8782a54f163c2a485b8a54b152c8695293915e4a4c94d83e50e2e142a413c7f9104d4a8e390901aa543012c30981d0a53f438c150529d8a26107a94dc63b0f194a6645a82a0a52f038c94ac8b105414a4e92788af0c76107c289878aa523151c150528f8f521fba946c52b0f394a2e295879ea4ff1b0c3f1526f889a125a909c6c3074a1fa28f7c4590b0946562c885b8a31319a4221516b87fe032c4835137804e04bc03a87fb8ff62032883c401087d43be2c785bca0270c8480950bb807600fc282509780be14c2841c3f522a5419e36286f0a0c30c848f7490d8e6e43ba483c59d24fd24062fb908291ff162c48348f78b16441a2cdc59b22d523d62cd91368fff0acc3ff48098a8a2022477c76d242522762d0889c91d306b485d48e585a249ba468c5a52329233e2cd9188836f17fc0db40898b520222461c1ab212d23062fb83ea91771a0483045b3833e419a150c59b0b6506960d282a0843f068c10f43e787b60f9a1f4c3db07d113d627184f4836b067c0da41bb833e06ea244c59d091113ce27184f289e3138c27847e58b3e) (q (ReplayFast.packedGroup 6 0x164ca1e4809866e0cf4a1f937b289a2eb43b48a6f0626512c2c98808975b167c2d08a7522ce27ea404c5470b7e504452a863b0f1223c4404806f1372132453083ff175a2292a26d43f0a2a04d471150ffa822161c87f544b8eb239428b3d36b0b7a147428f9166a7774eec3c5536b8ae215bc1d7936b288f0ebc3f849e98b3e16744f44515a6f614528e2c59d238947a639091e8a6f716449bd4515a88e0cf419b85150eb228fc3908ecc8a2b511c29c84e3066e164c2df9411093e28ec51987690c7613544d8806f0a2a12ec51a45158b3a0ffc28a54498c763b1aa23c337146d51161d687b50fe21474884544389aa16fa9bbc54726ed47a68f484f0a4d304d49345441a1d6217aa1fc337028150f63ac8ecca6df0ffc9b748a1914213caa1dc845103150e633384dd088550de28f85bca86b048c0a6543395b619ac2ec875aa4f7001493d5403808e40ae30881d09137500c0a9440f89c6103c44d88a30c96229440588f302aa10543c44411a05605b2207c4e30a1a13d420881551056202c45288fd081d1046208841b114a23c43c4536f80de4dbaa18c55b0b6150be31186210a6150562a08b3895b7180c56d5179a82a50bc8bc8f92a85f0ae415e8f0ca82b3cbca0a8fd6a85b1db4485c90b0b5d50ae306825d03a150a60a991770b61509e63587bd18e5509639289dea84709f482152758f4a49d43f254218a8e45d40a9541f8a8e5022a0ec36b20860d9aa0dc007044949a62c69268a833131c2df424b849641e2a0bc55d0ab640a2a0ac2b51f2d504e11185ea90c3218448b48c5918a212aa08c54f0b79503e20d8ebaa81b12cc944540b8732166c1de54098b161c8c9e7d3cf0b614cd6921859309a61abc99a9120a80f1abc36f4def8746030c6f7490b921622c2a02c7a92241051e2cc86af08ed05060a380090281500e8ba88b5202d50063908786a7ff154c331843ea4d31cac93452358f520e1c1d6923522d94ff60038080a7f724243e240039102000a9fcc043017d4fde04e80209187027446153c3864a275a84ac7450f312b6e30087d6915b22b443b47eb8d0a42520a8ca1f02a22b6c0c8818f135e27c45148a250a761fac6f08a2b2486288403792ef10564efe07193d29bc315448a247eb93e226bc51687eb14561c842c6853b13e20c9487f8135143a378451787a5262937864f889af0f6a0eb43f986d101c20e8c06193d31bc220ec8ba93c28fd728b42c6853b09c61fac9df8a1d026a49a618b90fe8fd71544497892d067249a451787a5074e1db42d093d3107643ac453891507fa1fac35e86c71446131c24a856d0b712b6e0a88a1f15b64fcc51453f5865e43929b2c3910e8a4d943eb53f38f5e0e1c89053f18e1e1d6a9f7c13527db0c5c0a953c386260cdc9e18156a7d3025c11253d9a64622c29e2c30d2707216c4155375897a12629b2c7030f314c5e1f1858495b7287c5168a27144a2b6c9f38a2b21f64f1294dc72326e9103e2078788a4c3438c80b51478752451a8dbc5890b5d233e36884948e83038c45888ce82a3287c0a88191135e289429d92610b261d04515902f144201bc31d83250ed24bbc41988fb236e1e223a0c593031e27c4497892d0aa21d0451785930a7648648b68a1d0e2e4f923a0c7a90ee64a0c3f783cd079248a43cf87db0e821cd430f935ca4c3287c0a88a25031e0644930526d8f4a1d9498b5261945a163429d89f1135e287c9308a2b0e424ac4035806f1442153c266926ca4c328b44f889af21f628bc3d288358eda4c5a0a8ca27143e4a6c41a8adb02a228945108a2b0b1218ec2d890e3247905465128a210b12405c25688b1116a4984927917500de404c9c1815125e6281c0968a1d07221d143cc83010c66083c9b28d148cbf197c3cc529ba536289a958c721260d4a6e41a929b0aaa147c28e8adb143e28945168a21202e22f441288b1095a4984073819525624f1651792598eda4962958c06f075e1fc42c18189018203da94dc83515b628945168a21202e12b445a88af278a1c8495892e9029e4a6a9e2ca2d144a2b6c41a8a21143e4f1451590171166192c9b18a1d1162449c2568589125e24b450f926101ce404c0ca8a0727b228bc8bdc7a522f54f663b99229075e1e7c3f887490caa1eca930d0fb24c14d5e0379356a7a70e8c8a35383867a404c503483595b6287c41a851d27d2289c9e993ed145e28942c485b11162449c07193d9237e4e0c4f853ed875a46d2347c68f04494f4e1e691b527a54fae34780a104494fa651388350aa628945168a2b27cf405c45a88af254520d641a8a26a7b7406c98a88f10ad24f6a9f2c135062e054c87f882b0aba4f6e0719114a7af217c42e90eb159b24448df4835943e2b349eb883515b6289480b88b124c2039c0ca93838966405c45b88e3116a22bc459864b0b1228bc1d587af02c60e1c1b5829d27ca13cc9ed813527061d1450e53e591620e1c3b688b711c6216c38b938314560c949f1c3a506194f8602181d0a7bf1d943c353dd8cae19842f553dba03628aa9c1c79927061f5a9ecca2524c244629ebc83515b6289c9eb8a250b12405c45988b50c9622bc279901b026a28ac50e8745245148d63ed8609236a48d43f953d78f521c5c9148a2514561c9450e8391213920d656d883527a6289a9eac6090eb54f4e51290171162162418992610966) (ReplayFast.packedGroup 6 0x20b676f8d610bc2006c35c82250d721ea41c387d9105a41f41b3482d8d721ea41c38edf1ac246d43ec800d0bc2006c2e98779105a352c47483d89a97044405f48e991d20d9a416c7a9070e44842d38edf1ac20f8c8da85230b0a1f641ef85e10ba620b43bc87f308f23d9c6a588e907b2046ca2c84bb0db5527647188b69ecf3b7c6b091b50f520e1c3ec85e1003e174c3bc8777076a528447482a907b246c40a84f5b881a19aa76fc1ab070e06b41b34abb8c16183c3eb4ab7957618ec55b4d618f520e1c6b08d6f8b321ad43ed4acf995e39d40f48e609567281c5678ab315b9357e01d80849a97352c6b78f5b046a357a6b7c229045635ba6a5cedf1dde08bc6a54ee99dd23bac6b682351ed13ba6771822f0452355a771d49d1e19354e6a98f05045635ea6a9c22f0452354a6becf631aca08d47724d699a8a08d47344d61870e46d43d487f3296a470a6a7cd691afa35841168d4e9afb08cc7714d699afa3c241158f669aab355411782351dd135566b482291aa952de1198fc2a96b19fc34594390fb552cea1c87d8a96318343eb54af81fe045424b54ad800e005c09f54ab800a004409f54a99f9a3e041148f26a94f1bdc8634f6b82ea026c06d482d853a0e1c3d4882d1ec3475c3ed4d639ec2358c7b5822f1b01358e118823b1ac53d867db8f61046635e2416c7a90fe619fc1c3829d105a51baa40c60d29020732a52c60d039920b61c387a9105a0e1c14e91d68c9b14d432654a3904a22f291fc323247d52861c38366a93f12ec2dc549d9afe08ac7b4549b8c22072a771c2391dc5526602181c8a92f05541a25495a7b20d12a49d011265d524615e8e50a91f351476482331d1952361578e68a47f14fc31e923f0b61522e10381c8a913005c0a25487a0224eac05f5485a90a521c77882cb1c49521e16482c71c6d52167c68e3305a63bb2a41c60d03955206005800d23851d3629f85b08d53165c354874d0fa951fe24594618ab216ba9f1c51f22a54f66a3093e302aa0cf419b8313051226c49ec8a3ca8fb157c453547b81b2035c01053d9a7b251e62a084af00de0a848bb92eea8ef011c2855475808e012c28254738bb6178436d54718b9e1b6a9ecd0d314654c163b4853f074e4a7ea0b8827a7b216c21eec3a3026f009c0b6816f0ac605740ad804f114e04dc1ee8826a4ab22bc8ba9254a33f14fc256929f233d434e2a5915921a61c5c0969304a8df0d9c1b58167044951b62af8486a8d7162c2d75469835a06ac1b354678b1e15242828467254d519641e889110761684a32546187ae5182a32c0c507fe229c2af8488a8c7151c0a95461a1de05529abc54726ad49562a392552035517e2b28486a4ab49540a954578a92163ca25870f201a515aa2ec70f28b718243ab543f8a92163c8add153287e456aa2cc1630329515e3ab860f0a09512e8ad9153024e50fe024813ca87315bc2b8836ca857199c22351c78f4a1e1c8e387e2a813115401053e3866e28e29d5c041008a1412932c63b200122e6a2a9265089351540c38185029611221e2c043285505561e28155066e22e451c49378126037a45cc3c5066e22e419e8a3c917322e49f38337126d4e262c592618a8216c245cc8b9078a0cdc51f50f98f6a43e28f3c867109522e61e28155066e22e451c51db8afe11da8dfc3ab02c60daa88ac163030922e61e2833d066e28f419b88b9126f0f1451b48b990121c5c1e28337126e22e280fc40901a6125a45cca4106261da480b88b101c6216c89391bf13e61ebc1c3816307560dac14e88b9061924de1d6893712661ea48da87f30ef21ddc1c3901f0fad22e61d28a409013498480d43c5a8960f1440483132711202e2ef875a882301f4a1c43c59012151ca25943f062610441e283cd0ed20e54a048a730f5e44547588e23056e0c32208c80911721da42a3944b062610444058a750f5e0e1c0b1836b053a4f8c88ac85f10b6454447885b10f0e161c8f3480b901622e2208d44b101222e44a789530ed2151c18989fb0f5e0e1c2088a75246a161c8ed83a31f7110461d393d7061a0a741b58159222a104441d82bf275522e6404854728960c4c53987230b1622e28edc5b1116a22bc8ba91da90130cf44048a70a8a71db48d34809a8960cf44049452a8ab057c0a48182a8a7162429a83132851512e0aa833d289629e2a28d3c107cd04ae0af812aa89f0eac0c2544d82924612a25c15514da0c4c09a8725260b151c982815290170eb41c3880aa03f19fc80f54438b3220b2a19c64700ea204640888cca7ab1ed48c387f090170cf419b859910154b2e154836aa5731c5c8ec50ff826a4ae20aac3d702a92eb60b282a891571ebc416c6b90fb5202e8da87a90eee1f649ea87da901304d453845158e260aa2286c14b2595055619b833d0a2a0c4c5388a3d02aa1c5c39591ad150905560aa8789137d05565388a3d026a14ec2718bad14b601bc0aa882b105a202c446864b0a1a13cc2c385590b7e127c25d8a6707fe22ac244876d018a20225d6ca71147a04d487f4809950e459c50047898b22510a28ac515289a1e2438b8723235a29ca3c4d44d0ed24dec5378337067a14542a3831310122eb42de94110a3e295431d878911e2216ca1e918513f6512c53a94331d99512e4a78953246950ce5378a550c761da41d3830d070e0adca198fcc975b)))) (q (q (ReplayFast.packedGroup 6 0x73213acc5318d627445bc8a9d038a08ec11b827493a32de454e9507038a16942d4809d217a03840728c050b9e0a2400281cd13a109d613a8b8b16b612048678b8d04e22e7a13ac27504de30448678b6698232fd42408c0896f32d9462b4a9d838a0e8c2d385a9074a2a725b5c6850356149c29484810c1a18c42f54b658b4e16a45ed83cf07652ac606180c7156127464e88b6b16ca08dc5bc4c058b4a16a4a734c0198d6314c11b8bf897a32f145e8823717692ff60d681ab06dd092e04b824a97f72fec608822d18912fee114823718392fc61da950697db04341484be18bae08925eec3c121ba1fa25e9c59b07812eee6298c23046231aa5d0cba117762fb40f38c04977707bc0fa8bdc97432ff461881eb17c12e6602194a49723173c0e64b8f8a6a209a5bac60716d3010c0e64b55a40a405a5a9cc2304562e0a5a7c70b03492d2e0078224969308d45fc4b47847231aa5a2c607041e2c8601e81cc93a3274411c823518912ab65a78be1169607dc61849d197ca08ec5f8469d8e060a6a1bfc02f011a029e05381ba838b0e2434e81c51642274411382ab0aee15d42d385a907662d245a9836d048609045ba8b5506fe2ab44318845168a2f8461a8b690bf200bc0dd4b45968e2e2ca7c8f0f168a07b45ee4b4783ca079c0fa81f32a222e34a7c8b4696eb07946168be503ce07d40f9951118012d561db8c3c96a707946178be703ce07d40f99514969315dc2ba823d06d91a760e289d10b4a169c2d4869d0dba1bfc14383b30b52169407081e50aee15d459e94f3155a0dac5cc8b8d05aa07ac5c5469d8d3a0a1ca81469d98de53bc4e881e50532315c13a8ba0838b16942d381c50d3a0a141eb8bd2967b18ac0ee469d838a16942d4828307960f5c0708b8704ea2f1a0e2cbfb2a362c844e881e5055616942d382850dba1a7459e8b49186e2fd40e28c5f03f2544c5aa41c593a2079431281df002a16942d386dd035215d42b981c504a219b434891432a3254025a4d51b17f60aac4e88b210d3a16942d382850dba2d245c7950b2a392d2615589d116422fec34e827504da304c59fc3cf17752cf615589d116421a742d285a7050a1b740d78b3f167a2d245a981f504da30625a4c9d10b4a169c14286dd167a079431281df00ba2d240f98b5384da303a5a4c26d16912cf60f28b3d186d1a762d285a7050a1b740f28227047a090c120869d186e2fd459ec1f503e6317ca878b548d3b2fe459e8c350d3a2da259ec1e503ea07cc59e805d03be18945ba869d18b92cf659e8b530d3b00bc33b85f90376212c403869c967f07945c88b8b03ea07cc5cc950f167d2feea8d89d10b4a169c14286dd17f554765c383cf17292feea8e8bfb173e30241328c1e97f72fec1398267171d2fee5c6826d17f5547611e951d181a09cc5c881e7171554766048c3703ce2fd2a8dc5a50b520a0c07055198aea14a4a75c2a50e2953a631281dca9bb018c0ed4b21964253742d485a529d5537659089d103ca537414c8ba19742041c5ed54dd8b4a16a414194e8964353745908c56a9ef19dc34d4b218b4a169c13a8aad050a53da556c3a50b4e16a4590839715592c862d285a7073a032c5905515aa22300aa6ec5a70b5253741d94b4f969e07e40f98bec969f2d3c0fa8b44a9bb0f2ca6e951513a1545e02e81deaa2b0f3c5e08bb503ca07d40f381f32a222ee2a89c05d03b55376128823d0aee15d4a6e8a8caa232d6402e81df0c4a318aa87c05d284f18940ef4a8da84e314a4e8d5112a1e541c2d285a905060a141e780e113a22a345c349d18b4a169c36e85a901c227544e289d113a61b0c0658b9eaa2309f4a83550faa0e09f42d385a918ae54361d283a315292a362d285a9018e030c546550b84d609a45cf550981ce0652a83cbdb0b4616a40cb5503aa062f6aa82c70b0e59029ea1d80a6aa07168c2d48198aa03077c00a85eaa9ff0804a7ec05d29f718ac0ef54f98b4a16a408180e0a9ef1b746374edf8eca3b7aa6bc0e701c12d9ea6b8b66a9eb16942d386dca9e7168c2d4819b178d53c630b8646a9df169c2d483b2a9db16942d386fb0db953ae14394e981c22e82a73c0ff01c1539642785f9108a06d2a71c6a70bd5538604980dca9af16942d3868b29ad536e94482a10ab2536aa6fc39506d95376171836ea9b7143c24454d98f3e1e6c3279142a36f14d48db54d78c561b82a6ac7bd1431534e2d285a729a31b8c36e54cf8c562362a66c02f03653c3e2d285a9013a018c0724cfb85860b1c7854cbf997e07d40f98cfa997f3c3c0fc8cbea9970bec28082f8a0df00c41f3906f01515326014900aa98f019c0318496a98b1a1412190bca98741a434d51658cfe18ac37c9164a98300bc8054e33a98238cc1668eeca9830adc15a8e26a97f1b1c3f354bd87fe128424454bb894e122aa5cc70f055152d67118e69058e3a92a50ce491e3e0b1c7d5546b80b6357a9d2c54d0b2e1d0c8a946cf8d9e101c24a53438b2a113425e86ab07ea11da994c599268544ce21b8605007e0fea7b3c6010c121e5a79bc53d28d53cd629e82a09dbf14f41ff84a10d8e0a8499488b09daf150c31d93a49ac34e142434d4ba26616c2673c95f0c76251a668c1d5074a3cd2416c387105a1ea48fb482d8b3220b2474c8e91df23b5c0f68cc291d323a40f381f319a123a667381e91e6d) (q (ReplayFast.packedGroup 6 0x55661cc91d9a2ea21b41e0509b873255641de876921360b4415c93c528c5426e3b4901b21364762aadc3330a8e16843b283a10f4a1f9497b8911122a23c441590eb0f0e43440a98721026d4bde071912725ed55663b4854710d221b442d88af22ea0c3480d82bf02a5555e03e8446a76f17349db55559f3e0b3477f4e339c663bd47c582bb1c75554e2e985e50ead55460f184070c5612723bdc5db0bca1dec91f554f8ba6176c3354bf18bb60f842f083e317e155362ea85dd0cd94dce29c9372aa97024caa35549840e547284dc2b72135551e02c80daaa8b2fe45d882bb18511be637c87eeaa8701bc65a521da43a03daaa0c5cf0bae19b2a9fc2eb2a7b011c0e7553b8f0e23c40719127264a05b2a9cc0472a1554de0ed81dd00ca18baa9ac8f12a67449c7ce553187963ad260cc405183154be31d8ff4a93f0eb4a4f85bcaa5b01b431e8faeaa571b8c31e8ab6aa53049c16b82a8aa4f1ef47ff55258b9e177c3ab552380b201fa487c7a5121d546ea8d8ea0aa43173ca8fc5df0ea95476308824f16d1546e70e814f1961243e48792c8aa3314642c2548b8e1e522aa8ac6090c16142aa88c405088d542e30681d0aa0f0c948ec55038c22073a30ec6090ea9172e1868311034a18742e54acd90762b32a80c3250ed222bc42e901b061a1c5c14e82fca9fb0f3475854f98f521f6aa79c3ad206153be1f28410a9db100c31854e78ade0eb43f99439050a433aa6fc3ad07b153367e38f7b04623fe2a53c53f0b6222d48ba933ca94b1e94485549f8a3a4d22a45c6110ead416e2d387b520b60db257fc7210e462bfa405c5cf101551be0d382f8a86f18cc221543586ee0ef4870886b0ad2505648483770e461f12a04c39f24ae4b22a01c3bb23d61f0a9ffc7650d862f761cf8bdca7ab001400380daa717153c260910aa703030c1ce91d3a3a605ba907c3c1241e0c32989c76507424c4c983c0e3224e4c1a9b2c37507854d8e1d090e10ad2444a989c33310d20ef4199854711e220ac3c382d116c120de3b283a1106d4c1e1d092f7a5fa4bbe2b4816ca583151c92ec3330f1524162a3925c8f8324143e04ae9812e0082571cae90e461c845714ae995d21c9459352979bd237041148dd6a47f0f842738530a43714e490d523da906072c30887d4a4673ed471f84ef1f4948a602c80390105472629c91c890af253c4a980208b97215c2e547858f0a14443c6521ba5821e320c3c185030e15c4a1b5213898a4bda8fec7770551471e28d85baa36313242dd851b0a3e125c2c08180a2cf1da491f51638eca471a87fc72b21fd43f629d90fca14b151c9834fd18a8e4e027d7c547262523de39588f69f3b1db4909464d8b12193267dc2cb19f53ca61d893d49e1f151ca0a4f0986724d926bec5472479354e2a392ee981b0e446064b3f8c1e2cfa637c61f294d31962c8949e98bf016ca1a4c5d807a522a62bc5512451315629d9362836f067c0db48c1806223025a1c549168531260c79166988b0bdca014c3f8b264b7a1f9c54b07e530de3d78c35871646c2618c2a522c530be360945f0fcd30b624d84990812502260fc5ad095a22dc47186f4983b1de43bb87b3227e1fca60cc4e52149305e25083ff090d304e18082f90e1e1d52608c1630b521ebc8fe4c0f80de03da606c7450fad26364c68c0d058a0b3c77d4c0d9f3a3f441648f08931b3ebc79482c11fa1261e60689870e422632606c7250e46267a450c72b1141243e48789090f8130262a4858f22a5300e1f185e107c2176c2648c02980b0f7c1f1859109aa11da5e3cbc7243607c40fb8eda98071b6424a4bf5a90a38f41578e2a97e31b6424e4be7840e07325e6c5830fb5269636286c713492f1e6848f4f03d23c8a5ddcd531af92ee6006801b017e2e8626b8146973f06bc6a782371aa92e561af8584971b1ebc3ed4b87897a051e1ef83e3028d2de62658b7896fb0f7c1f185990d5e11fa5bcc3e307c2233a5b6c3df07c24ffa5b5c20923e92d9e1048b7496cb15342824b618666518a442c389037a0bea22ac4a32466221437a40cf819e115424b4b5b8986441a5a1c58f0a092cfe28083fa955b19549c547c98c3e1a1c2f547c38f86156c3e44a9d8d321bc24e8c541018a12a494b816e91b7210448b92fa84eb305c1148c44838b15dc2ba827529be09d455688db13a22a74a7783cf038a30145c341c5838a2d841178bc4838b07142d285a9170e2f04a7c80e116860a2450381f903da2f348608bb8953b16942d48a9c93a3236c2d285a913a22a765ca80e1020e2f1a4e8c3cb29dd236e46d8275038a2a744e8826d155b304c59f94ee953b236c13a94ed1775274660f8c4d04ca08bc114823118122df45fa8c6503f62e6246dc27517e2071450f88db07962744637826d184527462d285a70dba0a2c37f8a07153a27441328c0f03de306254ecba129fa2ab24e8cc0d0b4a169c31589d091b709d446d8c1293a3077c37080051721236e0e28bf1143e16942d3826d04ca315460186dd05162cf213acbf1038a0aac2ba8b652a0e09d4a62868529da51bc11282a5001e001c00d809713a22a745f38c3f172a31545b6823504e6300c0f181db0b9a079414586bb299a1eec46d4b4996fa08d45fa4a9d84ea314c5b28a9d038a53b4342857528de0a9411280070036274404b8b49170527463068b6b0412) (ReplayFast.packedGroup 6 0x134403e838b265629142538cad064a054c0998052a65740dc06083a302dd218e1ee80c91496151c49f893b10c6290c31d93072b1a22d2431c59909a201f48ac83ed0e76110c32b932b27b90e0614695b080a70794754838110c61da440788a500a601d260ecc1d0fe1576e1fb850aabb3162409a94a6abaf113480f55d589422c7255ac32f066a2ad2ae1c22d1d0156c6064877d068e56c475255c1824e011c0a25023a1ea55ac81187d4967f012459f539bab9e0ef244ec7251139158643891511e6903262b080c9066657543b4939b11fb4684ae088fca7371e2453b5307895a0a822b0c31f0ac144de478939b11f515861ee91370192150c2d095c32bae29f41cc8769260e1584478882b0ac615a496090d125fa10549a555d7819257562a19578ab870f743be87a91d4a570c1a154198c823b1a9d8d3b110e140a62cc80bb0d720692449c3ff0946224a2b0c3330a8616843b29307074240a4478882b02da15843c590d1283220eaae9ccb51cd207a473d55cf8a7e573aae8c39902dd573e43488712737449c8a8939aab9b1d9487255cba93a1bca8e6c31f27fd44de2c991cc81931e24064509b8ea242fa4acd0e90a3a46d24aac717217d0326ac580c90666426c51c40c98556562c199854701ce16841ce91d507820574434886d12aa2564071885b22ea05bc0a981570ed247c40649136ab9328e41ba8a26ab8f290409a8a74ab8b0e2c89151e38ea2478aae1d20105d24482ae0c873114556ce3d49200a3571da4ad991aaab7f15bc3f855bd8d8256ee36e8ecaab6723c419195b2ab73169422693430d9e40fc2c295b7a03e427aadac3a902e156ce42d91f0ab630c8c50555af8fde30c489f51f1874647c2ad6c60b0c12454aad4c4a307fe032c82b4895808204fa0b5c895108205aa1eec78907b956364578d7caacf182c35d52a38a8e0c943b493ba87bb0f7402b8a48a4df12fc93743dd80ae293c19285472b2a22d48ba88af1162038c02b89390b42054c0ab941f25461da41ee55658bae1aea3c1c911115e1e0aaacc5e30d7550f61fb847891431634450543189a20fb423c54298b1650a2a00c539280146ae2a191aaa73750c497e4985a73611e202bc31f00ad04be26a906280af04bc4c282ab0b420e744b489650a8e1da49c0955902a643441e091d510d221b42b1815d01c6216c45288af026e0c4402b8d7d03e2559a5c8c043012e091c5c88224819f12fc06751e989ae11ea838d5371607075473d45c7a0e21a6a097c12f16062614a1e82ab0666151c4aa8769073255649c0815321a226ec2e38379050e289a2e3c33321c21574ab241b38896305a0d2c44d097e11f2097c77d076a2c0c4c282ab0b42563429c858d0e423b3419992bb1d4a04cc097834705d20b6417681e51d623a6473483790366210c424885510fe06943b492b10b8e47a495a83e6ab1b0ed43be83331d4a0d1cad4958d0a8e0cccabc8a6cab1b151c19982ab0b421654ad69595116222d4071917528c6055c09692a52b5e2504ac655af895a4a4aad6c3331d4a434c52b863b04263b1aad4c547066655e453b5421825a5082ac6c769073204daac5c53f063e55e61cc8bd2aaeb14e4390956e96074dec58150578d8a224a581d0ef0a8e55d484983330732415c58155758b42424c52c957514dd482e90583c296071da4ab791a10e42295241fc83f02d9131e82986d1098e15b42b7849515ff14ac3f74985ab1a261457f8b0b2af24c145815579ab1a562c4c2d58d2b522614abc891522a228e4ad5c53f2b292616ad4958d21de2614aadc721282926164c2955aab532bfcac68a40ab4f420423d55a58a421612ad1c3ed0a9642ac03b8440ab43150c31d83ff09c64eeaacfc4570b092bfeac68aff063e0e64acf8b030a7e2f4aacfd58d15fe562e849859115ea16fc24f84d50976277cac58afcab3b23d41df51c78b2212ec8e392be95ff563457f8a39287b14fcac0959495ff0e743da958d0b4e50f49bd90930e42567457f8aed063e1da41e09055234156762c8871709ca418c60484570b0a056418f91d4a87b1df4877943cab3712ec2dd5599a13e1612acbc3f518114ebe3ac857f0ade4ebc1fa860908ed56562c585b09ac315941ff84a11ac1564e43688af0f09224e3798893091956461ce91d4ab1f1c941ce889cab1b0ca484d558b818a150c3b4839928ca05baac4c39d2869561e90188fca86b0ddc19494350aba4382ac2d5732b0718ec2a188af0f1a144c8d05581917a21ccabfc31f11470e641e044f389e603d441288a2a53b1bec3f7489f8a86227a3a7c74f0e7a17aa813d02725f923ce1b99362913f13c444f864b20a223cc94e557da0ae1e1aabdd03f0b0955e61d092c8921f1c8448755778c7635f2abad2b5256155ce43683c2a17f152485f553b86664e02855c3e12155506620a88a6a6f3207c07b48178eca4d8a406c81710191e36457924f0f1a4de420f54158666151c3b283a12a7524163198218910f50544794831920a221c41850538da2131ca0c90530b7155c689f87eea197151c037863b02ae432c3c248a1826a2282ab7c7692adb0c7c3c3556b8c0219aa89bd137026d55a618086091825559e20a9136aacb0ccc2a385a1077a4384434886b10da15a40718909026e1f1639087c4aac721ac2b49170aac30ecc1b6555f8ef21fdaaaec3a92591))) (q (ReplayFast.packedGroup 6 0x3c341168f68a2630c9c2a0913107794cd626986af0b261f6c3eb93350afe5842b5ac7af071a1f6a929c3a125de494a355c6ab0bd55ace3a496b18c021e62b57c0b7017a00829e6c3db2799421e8438e191d5e0b2c74d5087a10e385c1628e20a10f0b0c1688ea28bf717ec84356ad8c0a0feab55c41907cd421e27790a7210e1cca397c4ef214e421c39744b78dce121425b56a9811e431e33c821ea0d31acc23d4f918e06431a785d06903753bc612a869c9c6f003c00380829aab3bc46aa8f91059e0ad471b4ef1ad523bc478582bf1ddd3bc615b82d11de15aa67128e29057238aa7c8cd551c6a0af47204d5585a60b3415d8f909a9f003c003807e9a93353c6aa823b04623522b53c6e729ed5a9675883c71d695a8e18e8152ad43032c0b744db89b64aa28d9c54523655a7e0af8180a36313248d8569d8e0619cab4dd69b058e0aec7c7569b9c7e0abc71c56999c460aec74c5697ad2e5a6471682b71de55a6616682b51c715a5e7868e4305763e4ab4accf908363efab49c2e520195a46008801701bd54ae0c68674a947528c07a52d58762058c9a490310a5e4c2c0c451dd8c0e073a578c4eb09ca05123e9c7d325a92adea958ab70c822bc2354c5970d5247743ea42f785ee54f2b47c04f004a03a403a568d8bde186420e86eb0c8d5a2e108807ead1312a4b295687800e037a7cfc1630f6a4584985836c9f1b3e7c7788f9105823e327cfd6871e160abc7cf5687855a0ad477f5685911a449c99350ff864e43faab6c5472ad925560968954ad07075413d56818da24e4ab3fc75d16ca1d5ab3ec2ed2a05389e71382bf1dfd452e3d4914aacf71db418851078972441ab3cc8dd11ce22348a89289054215642878486acef165c3d487d4aceb39447da82c71e5d59ce092813cace31394274875cacdf0e7c9554c0f8962303ab36c4af181d59ae1da8052a92b52541a15327891a122c2899326a36303548d8818d0ada15c424b852d030159163f491b9091d2f763638bdca3f722f4439833323f505ae254937f116259140b55669895251fea3f816eaccf1ed43f75665804a17bcb31c41b07cd5986124950a915322a47ce4e3b9c7638f41678e26acbf165c3a1916cacbb0ddc1d09656acb71a1485e50f38e4243cab2cc12d029e4c02b2ac3a12ca9595e18a83b8ab674504ad9565581c605ba9bfc88d01c64dfaa3fc83d28fe2244287848c82d74a242ac816aaca7162c944549781c62234b0783950fea1af49bf50838e8e15348415487a92e0d0a8d8c18d236148a607d9228a4ab0c9492a440f8a8a103a974c4e5290d14de29b92e8a67b151c99e50d3864a434aa32c4a528c94ac629c92b0a7cb14ec9f2511ba8d2446a480c1a3120159464869158aacf559c23c564f889e1a42b26c74322b1592e17196498e1e1d72945c51b251558d61d486c32c69591e1d086c125dd51862d39460ab4b11343d78bfd0d5e12f4ad294210fba183caf0541789665034a0b82a0ac8b1574944416b818a05ac245564386362f4aa0bc511282d59062578f34ac7f1acc267847cac7b194cb1dc403087d58e60378d04a9df20ac979490789e253bc19f4489916212244468906ac6f0c54a0553fba1c20ef42b493fb10d558d645892ef81c6449c97787e6ac670e842cd56318f4a0ddc18a9168983f18fc60f562f81c6451ab16c7750f3d3136458928896932d24626562b808e0742b14c6090eb9589e1eb8f00ac4b0f8c1ef847eac471e943e3519da33a055ab10c4eb09d20aa2b0fc379077d30be3f48513185d587606595d0ac374544aca52e1a5c252fab0cc541063a502a970c91501964b82b0bc7a50fcd585620384969e8f0c844774171894e032c3628170961b2c347a38b12961b12b4586472780da1c9a875c4b3202505b68a890eb24c215740b6529f8a820e9c3b6929eac2715348ae53a38a8250a2454d3a312291c9e19081568e371c6c39388a8ac23183c23b55a58f721b2cad2560f81c65836062816eab4b169422684bd2b4a4afa898d131054144de29f9136ac17196c32885eaac131144051531789ce4c5ab03c6b308f957ceaf98914988712cc1504c15988608a460a560588fe11ec22684e0ac073bac79582331aad580635784cf08ed57fe274875aa8df06b4a3755fd897e57ee2268498abf31ae43ee55f78d323f4a8d4c329235157d622684bd08f957ce8a882a0a6eb11349ba557b89ca169422684bd0d9e55ea8f0c5a523c157c67d08fb104623d7aa10c5a5089a12f436786df0d561a848cc49e78196279a95cd2a522b204b495c52938a7e4c1c25688b528424a4aaf7cfc70f7a3fe2af6c46d08c21252af5c52b00d157a632395e787ce579643c88c8a32701bc8c955e3889a12e49d35461889a1b548cc4489907a038c44888b128c21222af0c5a50d9e46629dfd3bf11614e163f787f10d7a0e540b8d47f02e215742b385af270a122aabdd3432af546662f5903f233151fe41e80e3112222c4a3f48cf889a12f446755d58996233a7a3c4ad2ba934066808f1903d23d1aaefc63b183d2c362538b0cabbb101c29855d98ed20c8c8f855b18d822912995c00b003a04f281ac32524aa2b32431c4c520690f763d486a918390e0638b93de80a71e240648a490702292cad883dd10c6291caec9017116222d445791752aee038c51884e30a8e1eec07385a11486) (q (ReplayFast.packedGroup 6 0x7ec73548bfacca5cc472a82270096184c45f81d08fff5cc472a82271182328c3ff81fb040a39ac73f8aed1d06184c02581d12cca22fe17088beaccb053c7094aedae6239543ff82091d0e07ec73586191182328c2f782051cfe07943498aed1d0259941f48e8b2a0b0b8c45fc3051cf90fa6155841b0bde1e043de83e90c92384c46482e1117e541473e56658d265cc472a88c10ffe079410282091d0e17bc0fd8e6b0c322bb47408ca3083639fcb938e8b058a1e043cc8af295db328c20d802b1cfe1cccb938e8b0f022b0e32488c910f25d02399c2f105e6384c7458733214d1ffeb988e550d26089c8358e830bee1ffc743860723162dd40e6971d008e0bcc7098e8b0e6642423ffc8c119465cc472a822720d63a0c349841b0ffe011c62281c91d160bc41758e811cfe1ef40fc87d715851ffe4608ca32e623954113906b1d06106c01585f70d26384c398971d1a5e59943ff80090e66526c0e58e8b0ba213bc5769743857e0aa473e4aed95da1654a3b473385e61cca3ffd06b1d060724b8a87339d1613bc3ff4731a0d63a0c2fb80432a3a072474582ab09de429c43e88eb0ffe3a043de87330e621e043858e7f05aa39f23ffc2db05ce39f43ff8e7eae8300aca17573f8ffe4242460d7311caa089c5a28e870bde00f43498c5d17ce081c30886131d163a0cb9a971d1a5e0b6c17882e711815cd60869734ae7b0844148573b80b601fab9cc0812e6f003c05f57359c6e02fa8cbc203232d5cce08a8296969f04845a750c581264312b98c22d1d195cbe72c822d1cfd5c9e113949b188a184481593e1007a5cbcb9382052a3608cc709814f1cfd5cbe6938c75040a053c699571dae3a34d469782311a7d5cb672a8e630462396ab95c4ef1d75570eb9582372b855cae74482291d595ca610883489183384c73e8e7f09de1ffc4605727996208cc6514be7807a2f9ab92c7970ee20aa2778c3d104263bc2b91c5df0eb9579eaf38648ae4308143cc571f9d0e08bc755571dae3a3a241178eacae3b08ec1198e80ae373b34b8ccec70f023a92b8bc40d01015c56179902a9007048438582bf100520c62a383330c7612c4037883123655c4e1999711878221b48ba91b2a5df0e8497753279082245c41e8891018a1b0499353c1a78206daa3bc04b28ed5c3e2868530ae1b0ffc252848ca5a71b1c96952118ee64842a5ec53f09425c34a5e888d112222c448985af0ab64bf2b86c53f0eca15942ac890aae1721749045709863e5c1eae783c08ac315841e057058a7249d6390876524e95c0e2cb84e50e864e9484687d4ae03065c02956ff87622562b7ec77326915bee0c8904cadf3064487756f782c6161298cc36326315bd63a59612adcf164425d8478a60319a4b7352eb894a4baa97fd2ff26015bce2cb8584ade3166435c96b4addf030cada56ed86ce0db40b294b8a947528c9444837866620daad1c5cd0c3e1d743cb4139add616042b884d1254a50c40929673016a568c09c56eb8b0215c426883f1017211e2b74c44d206e100423c80fb08815b9e2a98446adcb124c36e42f78c220bdc1b3943905c61c3c840967eadc7184417b55bf8ee656fc8265663874a286aa17c5f32cc53d260b187b507620db2216c5270a3614b4290942f042a10b43374ed5842619ba680cf7904ca3d220d7c1af1daa07c468041af835e07dc6804df19be237d2b70cd132002106c7f64f6f8eca1fa26f8cc8f083637c266ecf6f0836337278ac41b1e29557e0ee8b3d2abd5b0e36196c311455b7e2ca83ed08ed5b767ea8f692db7099c7a051038b1a1c848815565907a224441d85a107fe032ca3e848ea2df1c5c8b753738e4a0cbc9b9439187221d449538c09284b11943eb516f871645ba8b4c31f22d1415e1ca9348965f06b40d58370964b031c82b4989930e2622573c41b20dd029e11c85f9014d2b8e2e6956493d7548497349a793d650944dc499d95c62cbc592872b15cd26264ce89890e56269aa12c721284944ee36186c715a9411e319831322751a7e1c5869e9f9f573c1df4fcb8c4250bc82383fb0a9a19ca2abcfcb0aae3f043728fc29f973f147e586eb1f9d5b6608880ff03015b5e7d08f0d03ce3d023d8c6ff0f615b560b08180ada716648085527aa4e400aaaac0872ba538ee7eb87811f99239671d88e52aa93bb61678eecada30ae47c64f8b9f160acc1648eee9f173bd415e8f8aa31708248c556cfa98a1f5ab66c3ad10595b2e255937e87d3009c2f8841b09de0fa4af28648ad93093462e5571807608440819522a89f17e411c94c0a63f063ca2747df8d8e031c98f87e28d3f1ea42c9914b0fb61f7c39e869f2ae15b1e2a091a6ab371644acd56c58b324862b5cc203284d5ace2a883390b260e4460687452d665ae2887c7a5221d54cea9988b097a7150418e8bd2a5db0ec494151af86e646ba38fc53f25d91afe9d883be8cfb032c0cc8db88b97151c19985a107321da4abf9591286a55f443488710ac6159c2b4815b0e3e1c64071885b100a172c0b783110d7e1a54132867cad874bbc43451af863e46bab60c51d26a55afe97285eaad7b0c7c92256bb897657ea033c06703bd58ce3b9935287730e5c1dc90df2d4143c63b996668f6343c43d89390a64b21a4b1988f5224e144499256b98fb21e643cd86210f59589eb138e68ad6f0c748b456119fa6) (ReplayFast.packedGroup 6 0xb6a580cb6b05f51eae3d5909c95db3a3c8dd8e9a957700ec9a84ab9802a007c0a6923e891b01bc1ff80c7094a03dc918848c91db0e8cb5048eb89a211f2464c5a7167a54dc2bd9390828700ec0a142f585ea2872463c5410e4d23062ca957a917f4e943a1859715764bd243ed2872d9d21e67a39441228d20868f8944127a51ffe0ee8b3d0c5a1fd2397c1dd29ba076c2ed8005089119c630187550bb219c2396c18f13e11bde062937f26f11a7ea4d94770391190e26992a689bf43bc26f92a68b9328b4514892f125a1a7a26cc4d9254d170e03791b3018e48721f4c737227d0bd609a8a2485e345dcb5142dba0fe1f5214fc6010dee1aea011c67f0df64b9a001d7311cd2000c75d82f100460fa4b98804b044e184c0e882db20d608cc0fd829f05ea119c6998d31060a34b217ace9d1d260c14739429f844e41ac0fd82090c26012c0e882db053e3a5474f83051ce90a7e113906b03f6184c5f3804b03a20b6c15581e52e2a423c11986eb053e21e443e8e111cf239b420e85c3118e21545a7429f83ca0bd4653829f19490bd6b4688c710aa0bd41828e17169e3a8a17ace8f029e3852178c02300060fa41188693044e5c747538e9b0c2641ac5f393e103f632a473883051d220b840a78e188047000c1f4823304625cc4349822700465cb44608ea6804739a40118d39207241aa011c2e727c24214309903a80070fa41199731044e1cbc00180231cd20b9c102918b210a34f2011d731004639a2134c2651ca5008e01180030e5e0fa4119822704d234f474f82f5211e0bc42e8908503f639d480683051d290bd674f814f1c3509a6011872f07d208cc1138607211e0874699814f1a4d08761138b668047000c39783e904665cc41138023117e087463a8b67195d08761138b45007a3a7cb8a96c91d8a0bc416d8e1b043a3a52011c5c91a56327c1e8821117d9000e39783e904665cc41138003081a106c20b82f504d2008c2e4c2e7040a42140e4803d18e9008e6958c9f07a2008cb9e42f585ea34ac64f8023008202fc9d68e371b4a099443c42f585e2011cb648c7500464c4405f42698006106c206872f07d208ccb9882691c1e326470b8d27040e00f4b64810d01060b6c02e8e15060a384214fc30510f109a6b988e690006106c39783e50d2609a4b93829f09de0a7c31996c9194e1e0416582f50f322c0217ac5950a150a7eb648cb284d3000c20d840d0e5e0fa4119822705e609a4659829f1a8509a6001841b081a0fa4119822704d2329c699829f840e00f4b9a426989de1cbc16d8003082e106c20685f707d208cc134973f1a6109a6011821d194a081c043421d89de17dcb9f4023821a0454656400380461cbc1f488bf07ca08cc349822704d2010c842951d039a0aac17882db05ce173400183830521000e10e85f707b6068c08680ff022a0bd4132829f03be01342e48ca71d3a385c747802b2d56048400145c98b9238840a78cb28b931e043218c991c2a1c2c396429f9cde384414f8e7885eb36dc6cf8dab053f1e04321426984d211ec69b83c70522135c149426984c609ac1348d2d1a82533c68b402387d208ccb988227053e008c015887905ea34ac64f810d275a09946d242f590f208cc103826510410a7e14f86190b921cbc1f482332e62089c43c82f5040a07ec7378d2d00865c5473c872d05560b2c15993e11c2239b43fcc5d120190bd6b9883e904661cbc14f87ff0c3221e402780910b9217dc0d18d2b1ca607fcb9783e707b621dc3fc811f029e383c020813d05560bd43968e668fff39a430c822703f634b43ff8da6853f0a7c0f2872f0bee0fa41198227117e21f4af348bfae6239a243ec20503f639bc696878100865c5473c487990f232840fd8c9e90f308041038e52853f07941f482330cf2068cb98821d04ca098c14f8821040e39a2410c227193e31d464387ff8086431214fc29f119221e4a17429f80a217dc1ed86492d1a50bc9e6887711021d8c3fc881300ea0a7c19280f5061a21744104733919a0c94324473190ce191a397c73107d1190e01a85f715da17ec397887f0d32172446686428e6308c4758472d8f0217dc01581f907ce21f443f88eb119a1cb434c85c287d35cc434982271caa1ffc20688bf1d060fa473f87332e3a010c102873103920bac709473387d239fc45f8e830ffe5cc472a8693044e0b9cb9382051d160b9c0e481cb000a0024023803d0b9a17443038e1319463a1c27797430e6607c40ef8e6a8e67456455c43e9917e3a0c2fb87ff081a5cc472a822707d223b439981c9008e00f473ece13029e328a476c6932e6239543ff840d117e3a0c2fb83e9214e3a2c113971d1d02010c5ba82c50f7a07340e48e870b9a1e043988e1305c239f4385872d11da21fc1828e6b07ce00aca8b8ca28e632dd474380350e61429e11397270c221ccc0e680432e390fa6b988e550d2607ec73583e92a0a5c9a1f4d7311caa429c74082091d0e07ec7358619117e3a0c1038ca30ffe079418986931d164a3416283e90f7a1e043eb8b06a14f079445f8e830bee1ffc20697311caa1a4c11387332e4e462cb6481fb1d163a1c6518e6b0f022b0e30c8ac295db00d485347338e660bc401a8e12917f5cc472a82270c2622fc5f38ca2917f2bb445f8e7e95db5cc472a82271183081483548bfae623954113906b117e))))) (q (q (q (ReplayFast.packedGroup 6 0x373e39685ab1296006c00a80dd032a24945c7c0c51b712db62678b6c92ef032cada472d92ee16ac4a5922b2796373c4b883a70eda2e3c3d2872c971f16ac9158b8f23b14f2e9e58924a3770f7c006801f0a9a16548a991bb1b6716545b249778f6a4f2c4a583df0bc2006c2ed80152722078c36d80e520d21bec8f4811112ee032c6dc4977803617841128977000636ca9e5c94b2c660f8c2738c110b5648ac4b58dcf12e21db43d283a50e594f0e1ef83e309aa164423c4db39d1239dc13280ff1b654d4636d9350a6ff058c98f4ded8d8e0e946f6537983221e22993c00d002a40bcaa7894719ce128c7fa84d5264e24629bbc0cb1c154db605d86ba9343268439089a8a6cf1c844cd53518d8a36d29a2c4a9094e247a604c3df001a007c5a18c090ea204f2993c08100de3432924d24924814c6e7958d9904563e1298bc7211a294b1e0c68788984708b4611506989ae02ec83452498a3a51cc947412f831a04ba91bcb43188a302291ac3df001a0f8c00d8591228a40bc2698549130a11dc35980be9c4f2234b864ddf8aa60cf499d4dcf8942129c4a384dd12bd2fd65fa948505660af47134d499bda0f2c6ef8de3060a373a5cfcb9f1a913bb67c692351dda3e2a91acf8d058a3e2a918c2c71d1d48ae4ad91f58b1647d25dcc31521c12df65dc8b7ca3eb16248ec44dd89ba2db28f9d40f1d8d47661ef800d003e006c00a8857274a25aa8ddc74b027945be3b98ab8a29b164c8a3c7af1dfd2ae69a98ab8a277134c0a351198736514a77fc5a902c64c5a5fad48517ea0ac415d8efe913714d409a8317113543a6ae1972c8d1f062c34750238a8249627d7c57b0aea14c25e6c57117993d863d78f609d8b0cbc9a24cd1a0fe4552652c5510f2d2b86308964a95bf05ecaa34add847a2f9a56bc20b2cf92b56b8f8d3c95a759f43cb4ad1800a5a1a565c32524e92b263b69506917f22fc1ef93a4952f565428892c6917f153445f49d98a82514a4ebc2ed296207324c1d22b23e92606a0e82250bbe0aa24bfca07075625fc0c5872f160525fe5038321003206a40d6818b02c63ca41d5941d13060f446684893aa6a499a43ec59923c11a3e0b187af230a0eac1c3818507b20dac43e836c85eb28bc51682f5143e1ebc0b1918507560e1c88a852506da03343478c108e5b150448542f585ea1be67ce89170b9321cc209c31d24890bd65168a2905ea0aac18b828d27e6453217ad5c514390b6e51682db05ea063487b96ff0826384450f839722fe06347088a1f2dfe058c3d790f71cda46c492485930b46145c28f8585258a112c06085c915c22b748a391188b93224c89d91cd15aa0ffcb2242f5945a0b6c0b482f5143e1cb470842f585ea26ba26fc3971b4d104e3b6876915c10bd617a8a2b063e104c5149243194a2884517839b2e21104e37183b5052d0e463d7970285eb43dc0c78551228a0a5a16dca2d0df227c417a83b502a215240c8859305b60e4420989d6872340d4b6689d885b70ed40a885490b260e4426f82db15ba40d4b668ade89bf0ed4321815088270ed4b2f815087230ed40a881910722104c16dc1910722164c91883b502a24e943a182db07a65092209c5490826319426f8ad7062e32bc56844df8a92164c8179357206a26044bf923515a5104e5659357205e2b2217aca2d0df227c450f819305ea137c51284e308262a5c51544138b26136c51086e30b421df48b7863b145e3ebc9518ad907fe104c51184c91fe9137e0c9811b254d0bd65148a1f063a28b42c9923709be154451582f50b9245bc51742f586860bd26d3c06f0a8a0c74617d1d902ad2ace1cd8c2f23e52a5e26a8c3e8df31e2437c48fd8ed20c7c47e46f9945a1be4920851d0b2616fc8778e6d081a43dc9bd8a971b4e27c451690f71cda4c8c4158a2b26ee26ba54bcad9251e3b1c8e88a97156636e40aa80c327863a9237cce6d21ee287c37c937b13e2369c4d79323063a3b126d3cae113b24d5c56f46f9852e43a428e928f0b2616fc4ac87a90df247443ed834d23752b663d4902291272b7c56c863b1b4e224a97ac44708860fc485542f585ea050471f528d87fe128c360945f263548fe8d088fb1a6f20cc8d9439183260e4469b52318b7e4a9c69b516fa39a0e7c1da8a2909be28944f8889d282a45bc50e521d866a33ba4aac54702a625543c34ad1a05e2b428ddc5930b7e3a346dc826d0e023b2a248c4910db9451e25884a313ae46c456b51198d861b8c3f09119228e063414b5147852e46c408591318dba3afa88cc593031e16fc853d6e51d9542762c08476a0a7063c877503b8ed20c3281cd2ef22313b1641591b29d3b04d4392840e9d2b4f5cb3d4e938a820a8489888b1116a216c8ba830d056e5a8a73cc4ab1cf13a062a88c64985f449c44686c1095630ba73cc3a1264e583273ac591097616fa737d1cf0fcd39b68498a209cd71b0c98e4e11a31e49026dbc55122fd369e241913b0d8a2b7a6cfd465114e158c9e54d41864e4f4269bc1931a630ed40a84caf818a12941ff936d236532b6a3a902a953715140379366952f2a6454d863b152d32962c990531446490c51089af094a0ccc2e1436986d20dc264cc599280d2fb6387969296d71dd4327879e85e70bcca4d42db8b2e13949d287430a0e1e6486a83df0c0a012499585290eea1dc4b3985eb0f5a) (ReplayFast.packedGroup 6 0x3b243728ec693430aec15f8f2e933f4424270499b8b5216142928182932b173cb914993a92238b24aac1ab000e006c04e844892a717e4a64494b9b1e3fe411c8f1e92570aec918491d9d963b043738ec88e5b468c29791608aab035488a4411873e443a082c3a925c103967fa8ff90dca3fea06ec5e10ba63012064c10502d2252c00d80150aaa032406e8919032a2e3a064c0c912d615544ad872d2b5622d48ba88af0a7e252c1ef800d003e006c00a80e5093e129c250895f128e104449583352852055c096806b254a110c42b86330e421e12072c0c90aaa256c396810502d2252c00d8015123a251c26880e5019637ea48ec96b2b5622c444680e322d515562aa872d123a257c3be932712951dee252936e8aab24fc396810501921dec4ad894b0ed20e6418f855510765a822aac96b115e45d4a00895512a503264c9855501925bc450f40c9a7e603224c9c0c9044e2df22aac0c92276155248fc5930cfb064c2df4555803604140b48015019203944a58ba1076a05a433e40c9820a1cb44a58555132a266cb66899f1346264c0648b6d123d267e4cd96cd020a05a42aa872d0bc2014c00a801b01ba252c2ed8919018a4d424cdc5550bc2176c36b810502d2252c00d801501ca26946da49958aaa252c2f085db132a155492449878a3a4a3a2aac72d020a261c2aa895b268205644ccc31f2b2115562aa893e930f15543bdc1050e5a562c49f45558bc2176cb6686d712be25c44a586c1020a05a400d801526ee041c06e41058aaa04144ad4555924a058c00d80150aaa261c3bd48098e42458a3bdc77b127d15564a5872d124a155440489978a3e45fa4c3c0df263d1dee4a5872d130e1dea4cac6d7134a3b2a4c8d00926ce3fb24c3c9250aaa24862979352901314bc0bc880926921dee4b8876506662f722aac925003600542aa83b123464b5c0c680de8aab24940b193410b521cb43be877b0a6615242aa8809230a40744ca8991132e0e545654809831e24fa2aac72d0efa24942d4877b0a92153c2aa818d0b6e003400a8081124a058c9a0872d12e217943be85d30eaa252c1ef85e10bb61b843638d1320123fec7f6841913311556396877d124a16a43bd85490a9e14cc0b19341129640741ca8555072a25c418f800d003e006c00a927510ad15562ce899f0ed2266c4d484e30d8e0ffc45389111edd142644789112519041649281051dfd051e3b488a4820b041439685ab0b521df44a5801b002a0eac0a3818b0a12155406f92d71012251c2978edf22de1cb455c89a090132024284d3d1028e062c1d581630e5a1df41ef801b002a037c96b851f0a1216548a985050e2e2b22347c2e105c6142a0a3c3ab0036005488a80df230e1cb43be814712421a3c7d28987129617842ed9353051e1b844d290089f4b0eac88a868f07be0f8c2f0801b0ba60e0c07f8283051e089435d943908fd24862f285d30d1e1d520a3c163230a147c1d583df0bc2006c9e8850907064f3a082c72d028e0eac0c59115230a147c082877d0bb6174c144828f0cd904161ef83e1087e04142224147a7861c5c8ac93c30e5a252c7d2849f09524d144dc81470e4224827d2d3c3001a007c00d801510ae1cb429f8919054222d48ba83df0b120c9480992cf125613bc0aa8fa4a7871cb43be880927a2152c9e18508a79f4f5ca0393cf0a09501e1c182e5050650729ebc38307be178400d9153279f50e41418224a7871cb42a583ab02c614fc1ef93cf15924f0c2824ac9870604b4172836b0f6a2b244b853cf8a9614fc1ef91532787161c9e7450987be003400f813d2aa61422404c95310121cb277fceff12494db645891270eca373a77fc93f1dfe25c49b693c327a3165c8a353c392d61cb41cf871ea6db3bfc396877d129600342f085e5003e006c2ed85d3002a45bc3aa897112d6215c39086e10d8e40229b3c4ef1c9d26669b38998a67f067488a4effa67e1ed477f85870e5a14fc2d888b5115e45bc006801f0036005449f896b2aea215a99fc7b50b2a3bfa8b7c3e309ce3042881c3870fad36de1cf9102923b164494292348e5b1cb448e8924980b30149b693c2923b258c99f85510b4636dc48e93d122de265a9e8c96321f625c448ed33f0b2224729e5c0cb1bf136d60658db4923b258c99f85510b7213549e5894b1b6e247406280150e5a006c06e933f12c637843f0894b0bc2176c4c986d70d82382a9e5c963267e5bec4a58919018a246400a872d003603743f0933f12c6252c00685e10bb6378481786d712be251c04086c100de32529a0c5a307c6139c2c993409b6f252c06583b512c64cfc2f085db1b6e1dccb338de10db536de00a85db00361cb4072894b0bc21b841d98ded12e11cb6396895b12c636dc6f0895e9b6f258c9e58db7129658cc4b8891915670c7455953cb9b6e4cfc49f801b002a037c9bf533f8e5a256a6dbc72d12c636dc0c6895a9b6f36dc4ad52fb8b2206348264c4dad0a31328eccf3525de22c25b6c39d13a11cb64b18b6d0e5a24626e7c39b25f52db64b18b6d129646ec6e78541095216ac91585af11621674006801f0036005442b894709c60ffcb1988a50eda25c25b6c9631b9e154c5b683e309ce30442a0894b095216ac1ef83e1245616bc45888b5224e45d44af896b118e24ac334844500d6055c18e893f21f625c4360876d267d)) (q (ReplayFast.packedGroup 6 0x153c844875509625c6c5604aed861209f450d81871d4a0b141c783d9072a0a1413e876d10822bb41d58a91151e2a2c95591292c812bb613e82c5071e061c1ec8ea510820a141d58a91151e1b0c2598ecb1d8212e436e48418eda0e5406193d31b722104a6e89171cf61fa418282671d320d647464ac79c3a387c3728e1a938b01646a780de92fb058c1b64309850609f44d642c586120f1c0c3827d14120b144be89c5210e0024a5c497d858a40345f685d12a7a25f2162caed1e523a4456382c1058a395cb718e969e530abc15982ad05623abc72d96e31c312bb674d8e8f15da0adc15c8e172dc63a8a733c3ab06112b1e7478e91058638524e2d0872a062712562c5d9213114561b3851506d927164e28e9b1cb60b1c70c49c5938a39641668e16938b0b041618e0e92fb46044be82cf058a39624becea30582399a4b9c5992bf11cbe42089171f390c260c3838507b1061e141828504fa0f441e583092a621cbc4b995bf209a54342b881830296061ca2a856f0aa24adca1c91d722365694a5c97250ba21764260866e92e71cbc8778309290d1cbea98830904fa1cbca8690fb06891cbea9883cb07a20a0c142827d28d23ca488a872f074a2b1c56289d5096639ec7608271214d0c261e5827d12e60c244bad50d1d690c261e5897304fa0f4475a8eb1074a25f43978e7b04c60c247468e9904860b647648ecd0fae53524b9c3cb1d6a09f414282832cf60ce41d18f2912e62a4c4e2897526ae53cc87c8a8b167a147429587791cf6098c1378e8d1b721a2c04e904523a2470caa39341221559ee75a83a3074a2a447948ac6acd30aac9ec8086accb16542a69152a5a7031c9695659874a1c7a60ec7b5183949462269250a283450493b542d873650b2b25c3bf10d221c48939151152d483e1cb920eaa0345d4a80812d22c5591631d84b10de5586e6b88ef304563d72b06c2af05663cbab00d66b13f9472e0a0924905f5472611293eb02ce161227ac7252392472c27a4ab984722ae293bc5530ee649daaf3c3ab07060f62ae1c33d155a1e62ad9d20b02ad464e1d89192ab5f0b8ca8154f78dca53da2fbc5f700620f9aad2c09d01bd2afe18e8325157d55ee306825117ce1194128882920d6082422355758bea07dc80555538a62041c5ec47158e6a1c52aa7c59908f924de07f8936aa971e5c3cf833b2ce154d62a683fa9d13000c69f8e890456398aa91c59523c154662a68530aa1f165493c55078c0e082433755058c0e082433654c98b3211e2847c5530881096e306825b211d3c3e29d8f0ea52712b4b2c9292a9874b9c35d860d1dd94d069a08672a9634eb40028936a69f00149a75491817611f2a42c4bf092950c678082b11de5333ea188ccea623001c98854658a9a51943a38796a8ef098c73d48a18a762282a3ac135148d38f619781350e4a38f2a39c0c714d15196302860322a52f765ee96df22b202ec97354618c0a11da5c7cb8f077d517e0cb8eb0a8a709cc7a05431a8623cfaa20c60d0c122392a18c1f71da5200e0138802a66712ec226933324f150be1bb8a1c9e1717e4785869a8b6717e4a6185b2821305ec0848198a8531f3c9734c599756319c2778c5896a3053c5a8540f8af215ac23f5225860a309a273c1ab09d2139c91254078af213942b58829086211f29ebc1ab09d2139c342860d0bd54896342922483fb07f459e53cf85c60daa9e4c7bd18e14f0e2fe81baa6ef053c5ab536f8af211fa615d07701552d365a68c2a980f0c1460353678202548a8eec20d23b94d762908517088a119c22353518bea07ac30c8646a68b103404353258c3e4c929a0c60508814c9e088819ca64b13a4273860126b94c7e37d93078cfe1b6a087c0390a42145c042807f021e10fa970c2012a1d4b3e0208af09f171f3c7c54c1b8af213942b5898497bf306c5f7823117bd306e11b822918354a6e27284eb11292d365d4814f16993e3628b9518896f03b425b4f8b8c1259c2720c5cd0b9e1b62715c0150036036a67dc3c121ba1f9a472c8e51c5633ec71482c91c813bb67768f8b1f194a3e48f8198a4eb38c4672814f1ebd3bb6b688eec9c57239467d82c1058a38aa887c17b020e0f3c0c945c58b8a087a5cac3611729225e01280ef00e912de887841920da225c25b5249824e04fa918c417159546e612a8296a327058c9e449e78186279a8c3c3a12d8545feb0d8914a2d7106c68145fb87424c9201ac0350bf5029e01780a69f3f0ec47cf4ef98b323be2565c0371595458e2a392ce95bf027456f477b8a8a1dea89dcb872b65443e2fb96aaa213045cb455083818a59a2455c59911550fae2ff83ea8fd709243f54e11831e3842652c77319492d3e15f8b4e853f19fc14f505b81f6552a02bc7bb00ad2fc65f880c89807300c0644ad7807a2b5a5b3c24f16cd2e6612e8b98a02716548414b7996f203225c3cb87019104de2d081368f1b150c3c64fa58da651827b7c54323253bfe3da95ae9df32e1cad248ab870e22aa76fc54725353b460b3905a920319e44804db58b325802602c53d260d2ad61998ab497bb1654a1843eb806e0faa3f1c7e323725c325d0c6f3293a46da5c7c87122a250325bec03927592db6106967c959717fca2881b685d7011c17581c8959317e48054ab9935250eca2749a9805e03ac05549a59df207c476849a39d96) (q (ReplayFast.packedGroup 6 0x41cb7f4eaf9c323a9c2778eaeae4b067439456fbadf64582b91c61f28e24222b8ec3891e915c461d89030ae070354b7fd3532df70ec429792d6adef0ec40b18370ade701c465a5385819612849c2503da07a5652b71c5d92dc51ece3d99390addf18bc46c40f7818e12ac13d80f70de6074c0358904add715c40c05239863a48e2b71c5df0db55b4606a95fcad9f18cc377526f81aa49bab61c63f0de55aae20e9432ad430e5c1df569b8aa25a4e26a9194ac0f1b1460b482f863a20bcb514731937207662a38333072e1da46d383c1241e55f4434886d10b622bc8ba831125825a8c39381d90be21cc45a7547da8fa244242cc4d32c0d1cc63988858a49b0c741cd924cad170e6c6d356878d8a59f6063970caceb22f443996bcac430ec499f558dad9623c29a6c1630b26168c1d891b520621474291877918ca4ab2916c29d26990b1635e82c4932f06344cb91a289171b1425580c70de2122c07a8693245951b62ce8769064a18ec25191a107fe23c4951888d28d953be89384108a1312c4284924f2599527e0b4819300ad4e0eb75909ea59b151c03792cc88a7114c34844258a261092991c6dd200949b6458912722f50dae2bf858106d5486639393831e8d411e3cc87710eb904de09b967d208e38444fd4137acfa04dc9bd9093225605a48238789257a26e424f84bb14de59d45385047acfa04dc9bd909322561644a4f8a6f14e629c453a8a550c76411c98e958d1221411e35e86c1238e298209bc1372c4259f48238de114e259f482384d3232a147487c93f3032226e4539926d14e9411e09b96212d0e59f4823902f2d9a06444dc859114e229d452a92190a8a01bc99194ef146d429603790a4a08f59f40c889b90b2204dcb43962114de29cc53890fb0aa240bc74092df14ea2954530849f0f4a1b040628a9b195e411c3f1455f8a8a0ffc360876d0abd5a1eb3e8191137229bc9ab902f14a95576893955cacfb04dc536567594aa18ecb3a567b879e3ee2592c63b07fe2c92b3ac9fb14aa2a6c530562194da063c4fd476b8a7e1daab06c56f0afe11e289ed3d3227a310aafcc0cb0ebd1d063a096ee8d571a843555339a1c655ba91dc8c916053a4e24e80c8864707541918f3c826f3a4c99c813724751fde3b987f6a47729cc52390618a8256542e4c5c9117935f605a923a826f04dc539430f893a14b496b41378a82565409b89fb116e238c45a9175115e22c442d838324b229d487d919314e20a743b483251afa4184187830d142209c4144828b04fa26e45378a2509662a7209bc8b522ea22c4071894d0a820aac94f8a7521f629c43b4832528c6354c1d18136a6733a4c2a08a3714e60c5c99c8a472c620ddca05941f14ea27ecb198a70a6731504a0f8a7121f6496453a4e938b324ce47498541148e0c741c5919d14ea4864538876908260e5c434859b10b627ec186829d232546761cd831d0a824672abcc29d27631da49a6c39706193a4e99c8a37148e0c5c9a68a6f276229d4abc89fb25da29c43b4919f14aa3a4c25984a71372466c5304e938ed20c5c1cb8e92aaf30c5c2a09578a7630c5c3b6839b12423a4c1ba84b3094e28944dc902914c14d3651b8317276227ecafc934d14e957e64908373224524861cd8541077a2484b5b53b1ac324a7c1b9940514e94d3697683b1290e3e8e1cb8fa2a6734d34b6693b114ea1ebc2cc85ab24323c3c9f99339031626e453794bbaa66310a99cc3ab02c606144cd80c1089611345378a7114c21b0425394bb2d0a224445889130b5e156c99c54bb8d8252ea9dfc4b311514ec69a696cd14ea166490c93b0a69b5b3453a934d070e0eac3d7816306d65884608844f06da1664455916d297242f481253b194e24c144fd534da53e27ea929c38525a9467688e83c11243156c9d848018746261a3b5d1c118851ca649091a28e3b1b0c929415ba77e594a027c3a10f4a597438e8729064e21a4435886d2226438407192ef121245d4288876b02b605740b79623233a054c33b804f004e200288ed11d063a495a666c1eb1999157e9b8855f26992cde36186c5166d56fe2c891e0a7834f041f547138b520aa4b1087132ded551e18b94b91c6554f667c8f0d03ee3f32a98cd7f1fa608cc7b44ab5956a4052a6ac7af268245b27c7d4d51f1e3bcc1648f96aa073b341698e22a9ab583478082bd1f695226a85902b0fad50ce0288619286550de28d851d0c6150c63d7836ea1330f8c84c53418ae20dba986c3e107c6125406452ab87ca50da84ac33921294606a0d81cca1330f8484c80c8a2a70e1c5c651298016007409f946ea2373e348a9510b8b9a173c37050a789ca5bca84cc4cb092d3ca60018ea09d2311343674e678b2e142a656ccad22a5387eb4d94311c59387600b8009017d3286003948895db00ec09e4ac1acea2a5654a82c9059638b254ace3f05a63c02548c61127c12a2e2e6930c93ab0f5476449d385da526a4c3c3ad1d690c2664f81eb19410b164c39240830f061c162838f07b20eb45768283050a09f418489d51082399c54a80c31b720384b7291c6908316442df4309830e3a94162838f07b20a0c142827d0612274c42083ab15210c260c38aed058a0e3c1ec8283050a09f43618ecb0dba3904562830915825b9426083ab1b72021c0618cb500de2a2a560d0ef0b7e170495b8ec10b26) (ReplayFast.packedGroup 6 0x4312461d32f029e390a242cfd304e23c341168f69047235fc2fc82271faa5efc7e6953d0dca230c6f588d708ce3f1cafd87090909235e67c90731f7d09c67ea8fd32f423f34a7b88d520da5f1c1388cf911ae3d04b6e820715ba08f43088613140e3f5c7df81ef21223e841758e4291af081ca894271af8e3f54a7b88d71036235483688cb18a2314cba08fbf2f923d04aba8fc72dba09c422b84630df95f260fd848120d63da41278d7f011e009405757c79faa53dc46b881b11aa2114786948b19f25f1c7b4826d1bd642a46bf92292db542a601790a8a453080402c89372bc648a2be3d4f711aa2114786948b19f25f1c7a081eb289e09cc6bf8deb048203eabe3cf0d291633e4be2c2012a255f0e12093e8915b3e4c848870b115921eeb53803710f60f9abe0c10d00724122bd0cfd52f425efc7a057a184e609c46f597a11f715e4e8609792af7f080ca745231a4623efabdec2731bd55eee07d8dea841f10ec107568f804a0234b47880d01511b6e81b86da83fb07f47d05073ad2a5d04af290728dfb2e547dc40358f760824a83918b2a0a0734835840d05561df43a280471f7e3f5c01a8e42841f1bf410754f18b9a077a839c6e529e12046b4788110c8d00b604786791c861a6c0169072af7318341288be6af6b0234bda57b7847a4c2abdac0eb2f615ece077906ea4d7105c1f3420f8c3e083c93557b1882e5ebe2f9906e95cf17bc57357a5811e0234bd28f68890b121453257ad8eca561a8cbccf91e1a54f40f48601232e3d02bd5c9ad00de2832bd4c2651bd55e9e1388fb8acbb26f40378a58a3d7081c104979aa1b314ec6a0404f809e43648f5965caf4b53146f553638eda4d8abd1c49320895e868878eb08113154c04455b1ab62294214dc22705355e7e7a082731fa95e760638a44af375a547e6578f8d865e3a552c6c71fa9271ebc489c7018e2a92bcccfd51bd609b47b457978186032c4db579593fe280431d89f6af2709b46f5579194fe1b04533578f95061b14535578d845635fabc5d4ff1e815e264d980c514895e1e5268721148d525ea4b8868af0b080c7a057838d86270ab6bcfa11e1a5b5c0f994ff19f1350e6938d3909de350abaac5d10bbe1aea756cead2eaa396abc0c227052d5ce601c9738a2b716548ad577fab5a5d5abbec7a5114159eeb3d8eb0ab6f12fc22695b723c1236e1d488db12ed5deebb78afca9fb3e84a7e8fb8aef31b0c3638b1cadbf1134b6f5055a07e4152bbbd34f242d5dd61eb8eb095f31b0c3638af8a02b0c9480a50c7a4aa244283bd077218d49763b4925caee7066475255658a86559284cc0c901aa42645f852e98b2a4ba2bb5c0072ed5560e258958283af075c1885727ae4e1ca23b5c31f0ed5576e09d85952bb55dc67209332aedf128c946c63b25195db638b957d8ed20c7cabe40f78d8a03dabb5c45113095da62558b24aecb1da418f9764adef1aac23b5587ab0e1e1a97ccc6501914a3636086f311ba2234893928ca0ab504c1b6441fa5f2107a74ac3bd20aa55b2173c2e703910e9e1d38e94985b4c3461646cb816a1b2aa7bc5ef29ed12de01584b6ad1b03f49d64ab9811a2ae24d4c239135155d60f8968ca9d71ed4b7b548b805255d25bec7b729d503ee07d8b7c95bf0b8ca45410182022b7a523c137148d5c2636686c90da203242f55681a7261b243669681019243b297fc10b23a13f2e2a192fe9edf17347e549d789623dba173c2e713ad5ba61cf9708828f151c0a349a9811a26a20d7c06b035d131626296e8a6e704d49b94a9b894a2a6abb3c16708a246621c0c8af07015d961cb957c85b30b641b3567da4aa59de43696bcacdf49544365465866647b29e8d2a1246d2abe06180c7155d0b7e92b966e85bb0b7416f90be8ea71d4cacb4279818209e283ac5492d253136363967c8d97135c83a44538d96088c2294b2f89521b1c62643dd82c61ed41d88b2f27a20f728b8c8bd10e64522749c3e107c63a4a354c7430d5144fe3b991710e6e44fc87852d1a07e0da42f5518da13e404a354c54d23fe165c8c686af0f5e1aa238ad3a507be141c3a185970a9a1dcc94193930f5259dca3287970fb219fc87a834b0e2a4cac2f551138ab6444a1f4c77321e249dc1f491718a9a1d1c32c8796975b1b4487848df86ce2eb41b646ed8dda4b4446f856522e156761ce959ca2fb0cec8be511d87364472812d69120495d8e203904aaec31c047e356bf8da24e42809c4e520261654b28d03f2d7d4b963ba9173207e4b92aeed1e10f7240fc8b995dca41b1654b28502d87161d2c0b184e50b521ebc2cb93a5211a40b2889d113077a1444906575f86620f0abaec04b08855d6e1328f68aeb3125c06443918b52058c1c8563d89a258f2babd07f0d7521662c88858a9b345cca6c5755847234d2ba9c76d1b9d473e1cd876d239e373a5adc66316b55d46414847aa2230e7c7ce8315222143767ce90dd2d41455e2cc915692430c74490532da9c611ec23e83ef26594cce2c89332ae9f12ec95f40678a6218bc0335533aa66405aba6c601232d5d2e1338e8cae931b0c1cf87a51cdd3c2e01b8f0aa9c71adca715747872e489aba2c06f094a3412ba1c19326f557e625195f8ae6b4d4cb9a9710ae7f164425d9278ae7b045c0819114ae6b1de48225731864e4812b97d02505515cb6394819d2e4f)))) (q (q (ReplayFast.packedGroup 6 0x19fc37d824323921ebc3da8e410d7500ce03580331e8201547b4826504e237aa02ac02d0262314462981ab04865314125907927d637ac6bf801b013e067c300861f26520a7a019c06b026200b4315931f089a00cca6381e2806700b4098862b263e1bec2369165097235fc6f5974d033d00b60988fd300aa3f342f780331afe047c0bf81e5036a33e4a7f8f4103de3e840d18fc708f61bac309906b15ba54fc113802d1ed1068e09881b519f253fc7a0811f02fe07940d141b582fe047c09880551f9a07c40fc81fd1e8105fe08f81311fa601547e680330bde05fc67c94ff040e00f47a08619036a3f1c23d86eb0c2641ac56e82271ed219e4132869b1bd6235408180591196020c2068646836b53fc7a082070347046438081a31bd65d6c11e82948347046424989c482ff04c47e980551f9a00cc6bf85ef004a068c7a0817f1f8e1bac07796aa82ff01547e681a31e8204c47e980331afe3144629817f1bd602340748ae71f7e115c231826504de1bf47b4417f82621c047e980551f9a00cc6bf8025023e314462992ff2dca5edc7b487fd103241b4ba082631f7e3ee422b846302fe1fb42c241a38262047c0fd8b3c823f01547e681311e1a047ca9e81eb2f15047e0988fd300aa3f340198d7f005e08e4a278849103642a405780b11ed202346f5804d1f8e03bc67c8eb129fe016499b910f1e8244247dc83071f41013638092ff2f465b943139352806717bc1358f69034619e40198f0d0086093c02681e52a3a07248358fd71f7e0f6c08f8cf929fe3d0430c88ac823f07948358fbf03f25d047d0887705d60b5442a8e43169e3e4a026c0331e1a093c1358f69009a33e4a7f8f4104ca5eea026c0331e1a093c021802b1e8209ac7b48265218a37aa015c06b0c5607eca6781df20d637ac0268fbf2d2a5d040158881102601d407380ed2ec20a52019c26b1ed219e4116811f19f253fc7a081eb29fe3d0430c826b1ed208b433c85ef04ca37ac02c893709263f1c375869b11aa21144658ac9036a19140198e43063255c47d0411f8bde522c424884b10fe201cba0869b1f7e1bac2338fc680ab3f4c09886ff0c3e5efc7a083eb1afe17dc02a9507041e04c40f28607101e3da4119808f004a41dc3fe40558bee079409897bf1e820fac37f8f0d03d233e402a8f6904c209946f5810305290156bdf8f410bee3c340f48cf902620fac6bf802f1fa608e4b6b81e50c3e1bfc822870b1bd640dc02a808d0cde02bc3028819023e3efa385d045089a433408180592f46027414c80db08fa0f5c9b545f782625efc7a083eb1afe187c37f8fd30e163c3430382092a0e203c7b485f7041f33e4107843708f517de02880250bee20643fe480f847a1a2c8c047fd811e08cc05745f7881a41b440785f7112e3efc2188fc68e1704c4bdf8f4107d635fc30f86ff1fa608e4017944f1092206c85480b1015e3da404690451bd6124ca878fc708f603bc8998cf8823f00dc08f43eb84d63da4bd4826b1ed209c6758910f04c63ee2135c68b2f8504c67ea827102623d041398deb298a5b72098d7a11f9a09c409897b919f209440fd8b9920d635fc7df96952f4a17cc83797b301ce3f1c3828294826309c47ea8f0d02625e847e6826b1e821c2c6f594c51ed208ac6bf846d08e60fac7e38fbf10fe1ba420b88cd26a11c2e135979e87d717d423684731f8e3efc01b926a84d73f54bd08fcd0c2e3c342fa813104e209ac7b4822b1afe11b42398fc71f7e1ba401b841707ce21fc466826d0c8e37ac914953c84d75e8413894c51bd6092c6bf97c5033f3f3467c953d01d25a3c20e969508ca3f1a098cf0d04e204c47e685f5033e3da41358f4103d60fac6bf8485a15250eca6043eb88da11cc9188fc684d709c41358cf91faa080413694dd1bd509aea458849103621fc854974107d5067e786813104d609c47ea94c51bd6067ca2943eb9f7e11cc6bf419f9e1a3f342fa824b20f235fc007808b005e02bc40c8845201607940ed413182623da4b6e97931fa904c61388fd5298a37ac24292e128a5047e8368845033e0f6c2ff83eb0ffa06ec276811f02620aac0a18e42890b09c4786826b0e061a148aa8599298a37ac0d586011faa314c67c848503d2465c7a095e30c4a0324bb39078890b281c139978484d709c47ea822704ae090c3598d7f1ed242a440c884504da5b741358deb1f7243047e685f52916530467c81e503ea040c8568fa084e33f547e98271044e12143858f69045a3c341038be70b9a545cb6e470b844e1c2c5f384810b9e3d0485e97bc915b07bc7d082eb05aa22b4721470b9fa63c3411c97c11afd121613882271faa3f4c33b8cf9090a230c7b481a3046635fc0218b671f9a17bc30b90911f7e5a5446b802b279a07940fc951d03923e847eb82d50e163e4a848d06b03f65b6a461ccf91fa612047a088c31f9a17bc37281f111ae42446bf94f727d6539aa7bc02503e2165423188291f8e10340779432a9cf12047a08c5118a62e54bd348c389023d045b3820920d611ec38397bd02160a52242ccf904e2089c7ea8fd31e1a17e411c8d7f090a3d040f488c31f9a235c848d0732f79230e7ea81e91fa609c41168f69047235fc11397bd035603fc85e93eb0bae177c2f090731186084c14a82910e0e5bdc1e594e72cc63ee2461c0ff012e230c7d05073808a) (q (ReplayFast.packedGroup 6 0x1424534473186e64dec8a2851b2306145c0c9904b01b23dacadf87a322d2134c990844d0e624a9c91a8591205e48c44b78a87138629d4a1095e10e4210f43078d14a4630dcc9bd91450a36460c28b8193209603647b595bf0f46482c8b4ca8522d22a228c1c73109a640bc8c1922994be270cba28a6aa30740bc26987312306482e3d283732d6d460e52e89c12e8a29a2398d1450a36134c9538591205e1cc4226904b00b24d64481d35f261d1cc6043873105020e4a398ce3500d61b8c1b98389242a482c09886930e622a1c9588a748e63240c398413188fa4cdc23d844f22660fec09887088e631cc453849038f4a1634b1191831205482e54281d9138147ae02f904aa3cf28dca1a89fa989b2964acd8c4d14c94796a2881b88a6f128c29b51b3a12628ca8d4ca0513f24a344fb519788ee097c23c5165937e2804bc88a67153a03149be88dc9c8f150c8f24d039a06053c723500b9f861b048054d759aea2a12884cd7d08f5440651f8319150936ae1978a349aeb28f4bbe8a86994f329c69980e91b5533b6272977e933b26743ac8ced1f5203bc6ba50dd9c7a28fa85ed30b222942be2ce95a0a153437c0b75097876a527c84b89aaa13b0e6441f5097876a0ccc0c9949f0786424c43689f722ea221a848c7690621422e38b8721217e29ba837c8a321be587241fc6992c3e20fc2ae9562a0db151491c500bad9623727e4d20b2365013e1d0804e9f871b042558a9c809f013c2ae8bb89f7b437453f496d871625b27ddc8e10de93e6e54191cf14c925b651d8a83262627fa443c33323651f1609a8b608f4f114405b88588ecf293c3d287c5120655744fa47638f4a1d9444391a8826725b419992bb02661634390854707863da4ac3886b10da1d9c3b1864b121222bc27887c50f0a17cc20d87a72799205e1998a89102e280a7b7d1010f8b16343e24f698a8e0cccad94ccb84da09cc6654f67950e1b1c5334f6580e6296a7b1ca5f14b629746db8a549e7f3cfc69280ef1bf13cfe07680e91b19347679f8d6501da347279fc0e901de374a799c68504862d2c35d85990f55232e46581e299e7094414a4897912e33ca783c685049218348c04f058a3614ac7b34cf39f8233cc20d8fba9ddf0524b4f4ed387c20f8cbac47ab8d0a1eaa71ac00f27f938a63429180983710dc01f866f183651ac7b747ab8f5e472239ac7350f55386630496b0815300ec0544b4f82822d3a6f4c2391afd32f665e8ca8969717342e78b4b03bd36f600297369b5b089c1124d798b32454a69ac52f2bd5347e04b824727f133de3f7964f238533d612793e099e33d8ca5b8d7a99b31ea4a21495392a6479caba4ccf849e4fe265ecd3501d236b2637c05b212d313e11380be988315c484e4be187ae0a625d4cbe7168a18443cc4b4f9d5e04da59acad30fb523369f586dd219a4c2c4664b23839607242e7941a95cf15342a9882895cb15bc8454ad38ade4d82564c5712741276e0ce8184938b0f2c19c92ca91af117c85748d584d653ca343c6870db123363148496839f184c02581cf05020742465c44d298d204e94593008db71b6c4098f9b03ce3c1a456c063126d225e44b88ac91871ce4b8448ad9f7a10746784897882e106467a478f8f1e3f22440ccbd19ee08b466c487790aa3bbc1588e2890ab0abc1638e349027204c36d469b8d363f0a409c1ef03d63bd2406c1dd03b6173400281cc8c8b18642fa864523ce5302399c733199d1ff66f48d1f047236f23f6c2391af11e860ed81dd001e2f823c7cf07045a3d92399c73303d607c465e47339e0e33d40f48f3e8e171394a8c46fd8a3a54da36dcf3f1da607d4799469b9ec608b47824647aa422a2c37045f783aa286221ec06f14bd10ee0078007010910b6a87882887d71cdc86a42ebaf0e293a14bcb750392073419c87490f3109c62ec95a284df2b4c3cf420f96562b949348b2283fb278493489da836b16a4b87419f8a1a06220bfc1351c3104c62e686e081635d3c28d8c64815b010c025847e800302b400080b081f7148c2bd87ee815349ec03f4051989e31042778ba8806b01bc59a40338bfe00dc1f395e526a100b607380da805704c401686fb0cfe00ccbdc82510c1a33e435d80351f9a00ac0f281f1039a3d0400294fa805704c401686fb00660944306867f0d7600d47e697b919f203ec6bf97a5004a00ac7a0805102fe11947e380ef083a02a4406807482ff04c4016803304a25ee467c86fb0c1a19fc35d80351f9a00ac7a080fb1afe5e946298c510b3201547b48fbf2d2a17cc837826301ce59ec14b40358c3e00d207dd7b919f211cc5b38b991f7e3f340fd820523d617ccba08f411f4221fc30c8732806704c401686fb18a2314c786803303ca5b5c07d8cf929fe3d040f58fcd0c0210b43d08c6f081a10f421d84370f1e3f1c7df8531033e00dc2ff83e71ed2220440e817f1afe068e11590a882ff00e4086973a81f73c3433f86fb00d607a4a9e91971e82187c86086da80673c340168131006633e40bf8fc7033e3da407d8d7f005e08ac8548819108a402c0db85f51f7e3f3410a84370f4103eea7f8f412f52095c07d419f805a04c46288c5304865314125907900aa37ac6bf808b0b3211bc075829f1f7e5ec47e6417f805a04c46288c5308ca11b42348fbf1afe01547b4811f845642a4a1d81b680ab) (ReplayFast.packedGroup 6 0x1e240c8818d14060dcc5278a6907a70ccc1dc43c9902e1d9c599438f95ea13d457e42dd80de1514199842481b31da42ce8e9c818b164406285510b7a0f542c880c50aa216f40c9963301b10b16362848c81b303641c78591018a15442de819318ca40bc1628a51148a290c4d98a310b3e0ffc2a2806f07221db49798a471056138c45242c581b20e3c2c880c50aa216f40c98c65205e0dcc16e8391058a297cae3906c858b0b144da89b11372151409a9238858b5a2c16242dd9bc240bc16e438f818a4ee406c42dd94962964541965d0a8a493206cc0c51bc2154463280d906e60b744d989c32e9226f216ed02f018a1544632859101b216e424f837305ba0e3c528853714bd0e3e1b987a5058a5adc2af8a4485bb03142a88c651bc20dcc7cd8a4a858b290c5598a5281b30dcc5278a69239e2a22062c591205e036406284bb18ca16fc953851d070e0e3c16282dd026e2a1451e8a5b137e01bc87e438f87924d2216ec0c501b2164425d85bf254e02c435e82c5070e1d640a0813707a60dcc71e8a3f14821e947b7931c858b319428d904b0b2212ec2df818f254e1134817838f27aa5a344c24131a28a147487c40c581b240bc0988a5b137e299c2a2806f094a0ffc16e8c49140203143bd9309025a493c21083e5168604dc09a82c485bb04c44df902f01b20b741c38a7f150e26fc52d8a67094a2a1421e813721de063c8b28385145510f61b983831ae90b768178a5b00de45141c38549150a04dc87e82c5870628f2098c0d9070e0b142a380d902620b7428489bd136e18ec2ce83ff087a04dc87783d307920e0c3da89b10fe20cbc3b08c39277510f62ce843c8a1314249ab8a648a13312425284f5164a27fa27ac3ff094a16742a380c5195e2a6c984877f1b3d0b7606c82c50262151c2c8902f22d20b744de89b713d2270c1ff84a30eca1b043d2935528fa4dc216ec2dd09ea29945358765247e0e0c6d544f589ea27fc1c18caf065e28ea27ac63b0a122a6c50242dd831e463c2de41318a8e40bc52c8a5d136a294c16e8a5f189227dc098813721de0f241c187b514661fc43f9832f0e461d8435e958d0f0d0b763b293551222244c45788e31dbe3f0c519838f14410b1606c83d526f504c62c687211d8a0e0c51940d98b2240bc2d180d902620b1405884bb089a31942df92a7251e145c28d851d209605ec0ba91b50fa65dc2162c131205e0b145228a4313662934bb48a4a858b0b740c990ef026203642c8902f058a26f44df89b5136e26e4199863b215e3b1c3b28ad913850b1648f849f032613d452d8a7f14ce28040378e790dee0b1454344f5a48214741b984f512b20e54b89833313ee294ca4b83c289eb0dcc4b6888b106e46a216ec2dd254e127c2a481310b2240bc1b984f5137a26fc4da89b70c760ccc1ff878d2ae513d616e92a7093e04c4817837309ea1f14533831d0b851f1681792a709ea127c2a48591066656142e18a6489eb15242c88a5b066659bc1e142dd826240bc16e89bd137e26d44db89b90c7616741ff843d89c64a8a16ec0d902621f1416e849f205e0dcc21e934d13c510f61c58373269a0ccc2a284f5110610f439297ad11151f16817837314b6295419983c310da45d43e2838b14650b768ca85330a3a04c406c902f06e64d4c1c589e305ba26f44da89b72ede270a16ec141133a0b724f1cfbd150d267627a84a5087a220c09a8e48910729bc2848a7489eb0ccc5328a6b0eca48fa21eca3b0a12290216eca5b14be0ccc52a8a3304bf1c94bd6413181b216448a286af09a64dec28d928f02623264afa904b008a035c12980be82634dec06c84d3251e45142a48591205e097c28e85171366290c52284a500de1abcb5a95c518224d4c0a08a3108a251d4098425fa6f60364269928f228a152428e85170b2240bc12f89bf14b6299c252806f14e21abcb5a95c518224d4c0a08a3d08a204d4098c1311935097e1b980d926f6134c94791450a9214cc28e85170d5e164481796b52b8a30449a987af08a2140c38b813102820ccc12f89c3136a26e44d88765026a392427a84191939097e19981412f5a297cae38a6b087a129464d4131a42a04c20fec4211106031c3628e2681b3097c06c902f148626cc52693571495036606c859105ba12ec63281fd0b7d1cc603784b11a09109625883c3247e18ec212886c85bb40bc1b982dd14b626fc29bc31d1f910b7606c825f205e0dcc29b949f05ba26f44d589b5136e5c4435e946c85bb0dcc8178537212e0ccc2c8902f06e65bfcb8893530a3a1d843bc85b92f4653ac398918305ba515a398c3330a8e1c84ac3453794ba27040378f6884bf03649bd914503fb5b040c940d98b2240bc2d1853713c602c425d844d18ca16fc95385170a36064c523904b01b23dac3988e4126665d5c12f8389232e0d0c0fe901526be26724f1c7310a6e40bc8528b2d13c62cc49ab8b16a14b1cc429b8a4d205e290c4d98a450a12292a398c53709a64a9c8178a43149e26cc5269787214914de81787310a6e02c425d92a71c8246e499945378e6240bc1b98537093e48a4445ca5f150e270c5358a83259a0ccc901888aa45340bc39892308a6f40bc39892a70a6e48c49144537a2d20dcc035923114be2a1c53a8a6b150614dc1999572a463482c8b4518394de48fc52a516995022a145448a5d1382))) (q (ReplayFast.packedGroup 6 0x20025f8c9ef14062c162c5916695e738ac5f84abd85523bb255bcab7157a2c1431f8af299670c047e582fc995332a465987bd19613f2e170915c98631cfc6184fc988ee092c23c4e579cae0ac472c4fc387da45645d084d10e6e4cb2679c54105d130363a29095181a0ce4180820919e53ef673d8db904e63b2a7cdc7b51c752cbe0638b2e8d631ac48fb4f8b835a069c17d4f6f8b5a12b431f95ca9ed30f44bba4ec5a91a3a6274ecea51d320c1473d4e95990a35dc0fc8d949cdf1dd49404e3d875e511c3f986d1204a47f471e48d38cf2234c10f4e3da9d6494c8c94e3b89ca548a64dc54d1935389e2cc926f1b6f14848f049818e2e165c9254515930214526d5c33b0601367e3d48c349aeb45d44634d419b2a35dc3c08d9c995f38ec7d04c9b96d60fac8094c398e5a42f47a4425f81ce097a322c1eb0c890a5e0218296929b148c4a64c13871642d24c1c38b13052f76192909090ab0b0442a44538f72114a5d0c5532c792cce1c591289663013ca6f4b258716532a1f5c77107d52c5e1c591e29603013c99a42ff87160bfa17ec38b05f90c061c5830085f70e2c17d42f987160be21c9c38b07252bf61c58f8a95b30e2c9674ab387165b2254ec04f22952a6e1c5946e93d30e2c84241c5871607124f1c5a52bb9275e29192e4933b0e2ca80496d87162c024acc38b2ac125460f8943286d31ee41b4494d8a2e552a48fc4d117b924261c5956882af055c9c348a582ae304a44ec38729a9222e5be8aad0f39204ea6e81db02964b5a401c66910250e2e1c581568fa7113425c9037240e49e213cc6bd04f10e0e22684bf034a407c6be4157809e055c1c18a7a8abf1b1c24641578abe0e0c0ab8a888abf1e342af4767a8c6354c80b88028abf1d9c1c1c383009e055c2af8a7c8707013c2af8383241629222afc55f0706408c0ab8a508f8f35b411c8eea8f8b15c48ef478d86e62482377d02314a1170e29a9258887b065c75a41578dde055c0278a7a82af170c37781570f1a013c1b9963321e227f4368843d14c51e363e281570dde1e34027837314ee42744fe47c582ae1bbc3c682270b861dcc1da804f06e629dc34c83b122c21af418e839728060eec38b886f0526238cb6787c48cbf0cec3a4865e8ddf055c3e983730dde586450146ef82ae157e2a09595117a21cc2af46bf873a1afa2afc3732d410e260d681ab29d5055e1c1815685d3162c81e41578abe293c2a0804f0fa6065c2e186ef2b2a22d48ba838914160c840ab8ea500e60ba493b8a4287131f4c2a095951166242445880e30b160dcc4fa8a4b0712287c34c87c70ad221d2441d1b7293a2a7240bc54d0f2d1f4eb1985c28f87129c3628ba08ddf0e0c2af8383149e15041c48a1f0b860dcc37787170e721d2449d9595116624243e1869914965c2487846ef8712287c2e193690a82162c1b99595116222cc07189090dde292c34c87c70ad221d44fa46ef8a82565445b88e326d21dcc02783b122c21af43e286330dde292a3e2c33b0f3a147c80e92d7020e0672377c6990ddd1e360278389144d1bdead588bd10e646ba2e1c5c3150a0e0c2e186f72e4e013c29b8a028def1bdc3c685c3138254ec501478d8b861d9e1c18a4e8b871d9c2e183830eff013c1b98a4d14f25864500477b809e065a02bca4900ae27f22e1c5c30ecf5c9c37bc383009e5c922e1c3830b86013c1b9819700ae27f4ad583332409170e2e18383009e14dcb9389f48b87170c1c1804f033a26ccad588b101c64f4c39489f48b870e0c2afc04f149114de0b497008a131c5c39095db026d13d61ea8ecc884b000c764440f896201bc457924f22ea3f2c4eb43d384221e7a1e4d0fb1455031606293d287734a9c09b434f83d6335a12fc06d2f5504ce436936481b3388cb958ecc818b437cb2b404f818a5a4c2a884d5254e0dcc02780d914e20e2cb4985510a661e240c68191147a29345008d4122ea21b41ce965681b3031426a92a70266013cb4985330a3a145c3c4818d0322164481780d9148e28c44fa8a43026a1c9419785a10ed2103a06cc7af06e60ccc12f9349072a0d3c8f080d9079222741dc8a6087930ee451a40d993ee27cc4fd80d913f1097e12f83c9146e4c4c53a43c987921c9441b8a4087935054ac78a4084bf0ccc1b989f313f6097c50241338716013e06296930aa21e240c884d5254e04cc0278a71150a28f487f8a4c809f03143c4819102665a4c2a8851d0a2e063426a92a70b2240bc1b983c9009e1ed49a48395069e478421291e7148d013e1e98a4713f628dc53a894d12a2013a1e9c58d0e423b145208db714610f263ac814114e60d0c86e4133818a0f2409996930aa2147428b8789031a06442c8837307a61ed49a4834f23c229345008a67087b0c741dc43d3ad2615443c48191149a5a4c2a88789031a0dcc5008a870f4a0e840828e6f14ce1af40584133818a5a4c28d878909aa1644099843d02660f2406296930a3a1e240c6819109aa4a9c817837326920e542128a4713f60f4c53044258e4210945228a430b3a4ad4958442586661da474a4133879203143c4818d0322135495383730266291ca328a74826704cc3b38a508267519409943c9818a5a4c2a88a85018a1354953969314e6146c3c4818d032216441b983c9084a10f6058844d098e1b4c82580fd034a0e24ab34425818a) (q (ReplayFast.packedGroup 6 0xebc4f8819927a620ec071885d116257646218a07051628a21d7c98705b62a6469882db144e0ebc51796e9143d0ebe16d8a27130e2a645129017117a21ccb5e83ae930f2cbc51789870e5227c24c3cb2f145e26bc1d1953b130e287a597c2db144e2cbc98289f0965f0b6c51383a52dd2287c207c3ab1d690b6e16d89af165e28ac20781511cea05aa597ce8102d50b6e16d8b2f13e23eec5179633145637bc29c87212ec93eee16d8e6d8f4a4472597c16b165e3a045154b2faa7626ba1e4d1b72ca659049488a25145a2884b268a2a82d7288c0b58a2f0792289c59789af018e0c747dd4b2f935e289c2548541054222c407193d313e21ca41d7ca1f075e054454c96fd14550f260b58a2f144626bc0638b2f01c239b450f8db902a2103c1e44e6d876a064c6dc4b2f9892287c1cb87e32c6628aa3f1c2db0a8e37bc390957c82d7288c4d780c70d8e40d4513816b13e22cbc3b687e31cda063c88e8a1ea06b12a42a0968525292cbe2ad87a505b62cbc513416b8d8e05ac51381050f4a0b6a3efc4a9073e2cbc2ad855925a6144c3ef4fbb935e12a487e9244953326bc5139479153137be5128def143e103cb7c89ae9bdf28942a4858f2cf9103e2078a99a1a62882207cdef081e2a6462489f09533287c2a4858f05b60ccc54c863b09620b7486595830f7a3eea54cc6431451103e5178def081e40d43218a98a06b0b6c8298a1f06665022735d0c7223d103e16d858f081e24447358a2e9bdf37bc2a4858f206a28ba6f7d53b143e0eb4a79854901ce163c2dc816923a237ba87ec86910e222348a894da89130ffc250853d09123cd215cd5c9143a28bc2a082d105720e6c3b693c52d4543aeb0890eb1e5608c477550eb845208dc7c250df8356504a7a9cd0d03d23d4a631c0b508a2553a5accbf918c607dc5ac41af835e34126e0cc851aae07dc6ca43a994a20ea44fa4b5396a62fe25a3cbf9168e2e0a68cd0df1a3208ec6e050df846e08d46914d3fa1be08dc11a8d3ea1bf34ac11d8e629cfb39f473f50dd845e3d7a85ec235045e3baa55bca090ce62adc19150b585923b32857c7210e5628f2852c09d27d6410c2c2509d89ca165405c9598a12f0d8c9f58f8c995b4a84656509580ca0a52848c6992bbd08e67348ec904723512842c7a519e541b650c8a03150a46ac52e504796124a7c5504fc3a53e27ca79ed30513fd39be05d85951f852e861f68ba09c4b1d2cb324ded8b2211f2141c44d29090196141806490ab38cc42a82c3055a38926bac0c3018e27e2580c64316010a161d2828499af01b490e4c9d89725b7a62dc39507b10196b7880648e5f1cbc9e94c0fa2ea4cf25f8cf3d19ae07cc76e4b05864a28f2549c6552c59273e823879e90f331c462d84ef175d21861b58fc906cd208603c95108f0714e43c142858746273a13eca41104e27ca0c3c301024e0bea032c27d050a01940c38a1890030c949e34187830e20040c78065142a27bc4d680c327a620f44118c0f205e2832400c065142a284c4108a1721f62002410c9ad0966594c45a917527ce0c943b48d53026e4ae4bd547278aa639ba032c0651042061c0c78c9d0e4e218443c8a028e4f28140ea832107464f4c41d917510ba4824393482180ca23bc4108861152520862a088209527270c67f8a8886473c9c7d681f31a1901960c380651526312419183cf2df90c8e1d687b52abe0c8c5008321278d2a4e87d828515262fc46f68d75137626f458289bea09f0cd41958a3c912707547ce83a511265c2c4884187830e01941908ea495272a4c53c48019432162c4004de58f6a427c1b64dc59bca37440f38dc48f071d943908783259140f67a38a7a9bdb2a04a9689c09aeb56ac6ba88b499ff150446391772b2932764e0886113852a4e542858b20d9272640d80009157125c24c8407219920264e48a12900326b450d8a15277e284a032c8ab00c918b629c880880cb0a0c03243859a2a33fc2778c9c80cb0f5c400912b00c90b5e4d589c3136e5e5c6f640658796200413e83851526061c81e862d05ae01948eb94112aa940f616a823d06cd18b640090ef026e09f431681db000a43bc0ee8a8b0b9a40bc1fd80d88c5b18b4ae981868c5b2004549902f2cd107868e1934880cb07740ed81e10c5a52ac032904e9f9740f45404e2b8ba20aa2388c7112a51217e6cc87bd1b39200642f880104fa23be53e8a7b10c2284a42fc27d062638ac8118a1911de217c41988c705062702715ce2b100209f450d81d50756204c7e5506d94fe43ac4df4edf8eca3b7a7e5c3d71cf51f063b287a50f813d1e544929f14051f0639087c1280138ae715880104fa0c4c50989fd14f62a3c53e4e2b900209f41c283131c560ce44e48f47140a21845014f479e8e4a7c5444f47951e29040ea83a3274653f40b682b710be0c2a715c80104fa38ac50d8a17260a27ba715c8011f9638aa430cf47074a21849c74fcb9f962804502903d9e8e0e9442e891125913f2e2c5929f150e49848fc95d89c572a14544930514052a3e3d291170eda244442e91f09393286c94f89ee9043270490c8a8890032a3c141827d1392065440083ad21f64d243b0831310412a4e13e8344904326fc4108a00900343ec4008a9297e329dca9689ba93932724547c3d70e512726142828304fa38ac4ff8bf1151e54b44e44e2b832a) (ReplayFast.packedGroup 6 0x4c744b888cf04ae1aea26ec00d002a165406e801f01920f7c2ed85d30dbe3274928866b033a006e6738ec6801b13740328015001a006c11280bf2df2256a26ec065044a005406483df001a0f8c2f083e10036174c05f859524de494449286bb253e57544b84225802a03241ef83e30bc2174c2ca874081fb302400ac0fd0bca03742e984dd0eaa176c00a8963044a19ac6739002844b40bc11240fd844a1aa49bd80fd246908961128760803f03744b1401589ba0374006801f003600544b589630e42215a112c95b00ca054438f85c3044a1a644af42258bd201942f085d309ba170c35d80c907c60f84a5782248bd301942f085d309ba170c35d871f02a2003400d80bf0b16037406483df08f612e44b1895f2122251a112c06502a2179406e85d309ba1d542f0801b1b32401c4c4838b1fa608bc1128f848b871c7c2f285d30bd2170cb8494f28b8704dc2e189708e3f25ac26ec7e509ba1c7c06e897112c62494982895a8fcb1c7c5c38c0315e613763f28065003617841c387af09b91f963f2914d12b51f9638f800d003e006c00a897110ae03744b1893f0ee347ec80b4761803e0054006801b10ae1d844ad471f8e3e256c00f8015001a006c42b96cd0ec324fc80b88bd10e60374b5e89628e3f032402787a9001a0f84354904b2886431226ec22502270eac4be40fd822603f476940dd89ba1c7c06484bf0ec230fc06e476192b61c7c06484bf09ba3b4c1f083df12be041c0818ec1211e12b44a344dd9bc21c7c26e89470e3e2de44b8871f16f242644ad853d23ea1d8238fc71f12b637843b8471f8e3e24fc41387e51117150488c482792e21dc45d680c88fcb1dc406483df193225aa3b8c71f001a005448c87710aa2154c0ce88268ee34be438f891912be005400680c907be256c0ce8771096622f445b882511c61f9435e86f30c66441c413c0812a86251a3f2c0c91d26578c060966d128d1dc64ad922b28191c7e8dd877100ca003400f85d3027e1c7c0e88c0d0ba601943b885e10d761c7c2e980650bc2006c112800d017e07441c590fb0ee22bccb1283ab28711c7e3b885e100ca006c11285d30fca1aec38f47e5a1f61dc48b78af28e3f0194006801b017e1c7c0a847718bc2019400d8225001a02fc0a885d30ee20a2c0e6871f8e3e1f8e1ea8e888ee31c1437d930c8ec3209c4924741ac4a11e425e86ba8e3f178400d822504c11aa606483df07c65b9a2b0c46d2329137e1ce89f284c309845cf815089870e649fd440f8a7e4ce4ad543afad3239a2197c32f0e4623fa17ac5350b1216c445e88730736452216dc3771f410ae69b490f10cbe230a0b6ce0d0f7a381a0a8c151143e0e5c0b6415182a2130c1d1816d857205b487d82db144e103c0a88a2f09be0bd41d744df85b6289c4ec8a2e898b07545f842db82da103c895416d881e05440b68789144d05b651582b905b628a40a8816d098727c4144897e82db14fc0b688fb0985103e16d8a29057205440c8818b144e27c42a0816d11f6103c51584c3a4ce0a24503440f82a20ae40c88a27031627c494f90fb145d0ebe94f89f085b70ae4147815085730ae451382db14561544b49815085b7287c15c87e3144d0ae62078a2f143e0b6c15c8a2b075e2764516440f943e0b6c15c8a2b075e127c0a887b5081e288cb5f8a29095a130c51089f1089a49f49d38a070da6247c51285352c85103e3da83af145a24bc49684a1094e288451485530cc64e4493b93950d9a1b2489f831322862894a179134875f24bc49683af14521aa45129171202d0ebe24f8151125e24b425384ad0986288c51089f10b3211342a993a72c9a407c26286bd144a4e0c1f790391f4a28ba15cc2db143e103c26f83af145a130c5148a2f0eca44dcab687172b9e0ccc1de85ab27320ae226fc5ab09be5cb44f844dfab16287a207ca1f0f760e4c38f8a2f075e0c7420791f92b55130e0a884a7095a288c8cd8a20881f464c14e903a87930cec44543afab1627c216dca1f0a8245c4150416b8b1652920a8c9af05b6289c1e48a21095e137c51783a502d628740a884c3143d054626f8a2f135e0b6c51383c9144212bc3b6853d074a0ebc5128589121615a43a089f1076a054420743af8ac228a426f8a2f074a1db44d782db144e0f2451084af0a7a0ebc515892f125a1dc448587a50ec11dc62b08a2905b6289c1d78a2b125e24b42c587618d5228b22b0c4df145e26bc16d8a270792288429e94ba82d7137c51782db144e0f24510853d135e05aca5d8a2882d70ebc5158561143e0ce426f8a2f074a1db44d782db144e0f2451084af0a7a05ac86b8a250b12242c3d28f091459158626f8a2f07922884b4589ae89bf26bc1e48a21075e28ac87d84df143d130e18a856087930ebc51585530986287c2e483c889870ebc515855302d60b6c51389af079222d48ba88c71bbe281a0b5c3af14561dcc51783a50ec2148c16d8a2702d626bc4c389f10986288429e9641234e22c451691270fca1e8c0b1887c89870ebc5158773145e0e943ba87710ec214740b5892f125a0f244589127271e1fa47ce8a2d0d7a28a4923866309861c221e4c3af14560b6c513816b135e405c1e48a2509660fb45ad8a28930f0ebc5158773145e0b6c51389af2c5e030c4589303202e59043d28a251442593451643af930e0b6c513853f135e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45d492788af22c64f9c80d812d026e4a942ca8a5f25260a3c541432f86f60cba487c58d121d1d061ca8740927f1754aac48fb83e623ec0208933125f08ec77d8ed903da33120f9c23703e633a40f38cd283e707cc0f48f3891f700344a3892f03da3bec47d8231127e3b82497c00d1db208ec118892f127e3b3a4a3c00d198a08ec118892f197224fe0d58ae8926724bc11b8c8103e635ca497cc771a8e07b46a6492d925a3c841148f7c925b08dc1188ee6925700346f24323864624ac0fa81f719dd24ae9108f00924b11fc08a847692472b4c91e491f80ca4fa248dc00d22112466296851f24e5242e1bd8375149d04f615588e51dda049c09e48fb846e08ec6a648cfa0ca0982337c40d0cdd231e5868b111636128c59448c3918624ac72b48c39c2a385c1578e0e91771824b2448778bb240323b1cc3d17f20abc614466b9e3e0b247fe450b9d4a42d473444f5a8aa0aa4a7543719f1238c42778f7282fb0194baa838b07aa0dc4b14817d2542096c06c813682fb0194baa838b06e258a40be83c79f1e4034560417d89ea0194baa838b06e258a41ea8ecd08c211d41c5837100ca0f1c1ea804f0a1638643b188bb147229040be8fc289eb0e2c1b880652eaa58a41ea84f90d0a45543cc84f52e3228f2285c38b026e42bc51f44fb9e5e08ac6ce437180ca5d541c5859510ee0dc4a8a850b0d764a8434284f886e321dc2ca84e500ca054412d83710cd6230c28c854b09f6153466883d507162aec7528cb509ea5c6473482c920bd230ead68ced0d761a145a9466b84b621dc1aa84f987aa01942e1815086e3003412d88770b2a01940a8838b01920dc430584f900921aec3428b5319da04949a7816700410dc643b8595078e0194baa838b0cd6231c08584790afe160480683708cd70a2412d88770b2a0f1c1ea806515c65d541c5934f222a077c46186090cd650a43418479023213144ba48c387164d3c144966522b2357c80688c2918f1a141aa835727d64b9c88d450b8b2a36cca2d850a90ef0e2c1e284730b2a0194baa887728b645642858041262204f405f812705120434461cf8f156d21de239859507aa0194571975507162d945ed800d008203249a7918c82fb44544cd817d20391e6e28c85290f35215e20e85ef12a1209e127906a8fcb093c0fd8b688fc751541a5812a8ecf0e54032874102a11d8e0068ae30d76178c33f87b28ec31d84114978c8ec33c341178d568e3b1c747868d5704763caa38ec71d1bd23f4a38ec2370e391d06b52871f9cd208a4746471d846a366235fcd3f1d591ac615f8ea28cd7003406483ad2dfa54940f045e180ca1f8c0a845d397d22fac2c243bb87a23e3a1c4c0031d790326064893b0ba624cc1c483bb0bc2562449145e18d5205a433543bb8d62174c1c4858b07760dcc49985e1062a248c4b096372c62130c29e896f0e2e49dc4a146b1835a06aca758389126658c44b7466b835606b4335896e8d53162c29f8762864f15041938d4a8cd753ac49145e98e2e33ca2edd67f0a150e261c489668b873a34734822b1a890eee1c489330ba651a41ca81ab035a259c1bb83bb12de53ac3da89230b862ee21ddc37728d20e54b2543898cd6248c1c485e10d5224cc2e9801d00160064009896f0f5e176c18a839b077621c48a890170bd2215a354c66b1266174c4b08923035606b435494eb12dd1aa619481ab035a1ebc0b1943106e20dcc1ca939a8cd7174c33585e92b162582335c5d3126617843d7894f0bb614d4b1b45e9a656141a2f0c9330ba617841bb81ab035a25742f4892329d65d244b745e98b160e74ace871d0d7e0efc0ac896f0a6a42a43da894f01961394a9189488bc317844b345e59cd23a6415e8ecc8bc317942f085d312de4a7c49145e58bc206ac0d6895d126625bc0b1943106e644422f0c5e10ba606ac0d694eb2b16248a2f0c9610ba606ac0d3801d001600640d6801312661c54a75814510ae248cb4b85350b120dcc35f45db86e60dd435881508ba7255c49981a7035a002c00e813d009e5a5a2e1c1ab035a05641b744dd82c650c21f1d6f102a10f864d0899281b7215443b40c981920f441ea81a9035a3a72064d46901b606ac0d381ad07960f8406482c1055a3bca1f0c1a7035a3c347c982af07963e8206dd46901b60eb44c740db8fc2036c1f08a3b0bc606ac0d381a90bba0a241e586d912f603243618f2d03ce3d6206dc0db075651a206dc3e112360064009897901b6030ca3483e307c228ec03281510bc606ac0d385d513161aec34c929687c70e5451d85e3035217740d696cd131e1b643618d4887c30a3c03281510032004c48d9469075625e406d80c307c20754145897a87c306ac0d381a91b8e37241148dba87bf1734a3842258ade476a07ec00d03564fda06eccd51e7607cc76d40c980ca05447808fa104523d7a00fc9ff00374a7c5414015864a1d9a006c015001a165c064801b001a03f44ad96cd12e24c1400f401b8036005400685970193451c492401b927e0f8c00680150192169400d87a9214e05644cc801e803705a400d8af30036007c0b480531806065a00dcb87001b0054064800d0a923192006c0dd002a00342ca801f01920f7c1f185db09ba0f8411284790d6612fc25c819d2ad6006a1f0c4dd12b6007c2a380c90bc20f842e995ed0d7a25acaca88b1224e) (ReplayFast.packedGroup 6 0x33640a84dc7844e41ca6ddc2272ea935f6113962a852f089c14b4d73844e4cba6b1c22725d1114e22981509abf089c9e84a1d943a05424f1c9e302a1353611397569a97089c83c4d49844e460242cc85902a1351eb8e81509a87510c0a84d31844e522267bc227292533ce11392369523089c5484ced844e4fe2674c2272391339e814815099a3089c70e4c9d844e455264dc2272d193266113956698ef089ca614c5d844e52c2626c22719a13116113965a988741a40a84c1d844e5c52179c22705e50a7e113829e9827089c6094c0d844e43125f3c22717cd008e11380229813089c950496d844e25b2601c22723152fc6113949a93d7089c4f54beb844e4f825f4c2271f3d2ee611392d4973f089c9f54b87844e40aa5bcc22725cd2dd6113941c96cb089ca854b5b844e54e2442c88502a11a76113869c968b089c5a24b2f844e2dd2596c22726152ca61139064963b089ca404b1b844e4eb2589c22718b92c461139482959b089c6224983844e260a554c227219d261e113906a92e7089c83e48a7844e410a353c6a702a12286113900e84bb09740a8425184a205420e8c22703a1095612a8150849b09340a8425984b205421c6c38d02a1091e1238150849f093c0a8425384a6054212bc25702a102f605e8150849309240a84245848a054211ec23d02a1090e1218150848309040a842238446054211fc23f02a102de05b8150837b06f40a841cb844e072a0e6c2270399072611381c88523089c1484293844e0a4a14ac22705291a8e3518150850f0a1c0a8428185020542359c6b302a11ade35b8150837f06fc0a846ad8d5a05420e3c1c702a11aee11386ba8727089c1c9427f84fe0542059c0b302a10886110815090570e6c4158a3b062a0f04436917521b120ae9dc87e983b229fa35cce6d1505167e4b98150882b1ae40a843a7a54e013c3a19425274904ee09d89bd2d3629da09dc9bd027603f453b87e9031a29fc2a38a4b06662a0c4ff859f0eca0e84a0a931325ee28ec478882b25822d8486885f1025a009c84d8a6f09c62b341d388a7082a25423f4ca7701fa29fc02988a10fd102ee05d81509143164c33a8a8313fe261c27188a0930f29648d88a6507fe150c3b288058b3e4d2c6e747e994fe014c2c9867515522cb458991b10b3e1d942a18b1d07fe04bc53784e32ef20e9440289150fd122860978a6e827703f453b8a81137a29fc5418789031a04ec41ad07514dd04ee525955b13fd03f653b93791506261c41a818f2256063c54087a5137a01940a88a7f01fa28ec1bd88a11dbe29bc4788549111a424c62640fd950203f4488917a81fb22bc3b2818f150201940a8804f0b460c9480d9401211629bc1d5816326fe4614a26813b0a92163c67693ad029603f41d28d62906b2a0c4c38a810f4a4de44de883513fd261e5418593130e28ec708916d13fe1c5c56693e5115e29bc80d965f14fd0cae032815105ce28540d8832b2c4d261e4ae898714fe164c708916d13fe1c5c9ed4b0da65e2b64650859520212bceab793b32ba12ba61ba9656818b0e5c06240bf9b7a02fc4b7809706d92aeeb6a8020955b405cb208a6f2c9a296244ec9990f390c0e086921485cf2ab4032889d0c22526c5b487510e8a3f6c173838702a200ac55d822f1d1a3d7c7ae83cf06063db255dcd451aee35c41e783031b052ade67c8ce5045e3212556c38700ca2274a4d87510e8a3f6c308802b039a001c5b4907900ca05447b083cf13a7351411d8ec8913b019483591030c1a07340238e6717320e1c0a887af026e227454c83cf2965227603291030c1a38a2173c065070e274c17394830fad0b9e03282e700ca274c1c380070fae41e416a806513a6227254cceaf1a8608bc7418e1309de3a2a089c7af0225248e83594832932248a477c68b0aa914262849379051223ba006c00d213928be00690de945b00347374a2b801a5aba514c00d28f5078600681e0944f003490643c9801a0f22512c00d19350e0e00683829447003467b4a21801a56da0dac00d0369067e006819e8f6700343d94a1f801a536250ec00d20a9281e006965093e3003496843e9801a0fa24f1c00d29c5275e00689d693b3003480949af801a278a4d0c00d2705266e0068d7c8d5700343554999801a45ca4c9c00d2b85263e00691409317003460e4139801a04e23a7c00d0e9d1436006850c9313003490847b1801a1ec24c3c00d2d6525fe006960a92fb0034a10497b801a4662460c00d118125e60068efe8f9300343e44975801a2ab24b8c00d265125be006909e9173003445c4449801a11224b5c00d27b9258e00693bc8f5b00343d64949801a450a4a3c00d21d92436006890c923300348e148ff801a40fa449c00d208117ae00690208aab00342f54021801a0082284c9490a120eac00689470192062c3b285551172224c51f8a6927ea461488a81370a3e03042ca83f721760e94a5e891914b9224e4a387a50316515403281510eca1df4192832f292a0f641b990f311fe461409b87170a3e456a284c00d1292062c1c5894707560f6418982890a7e224c4b192c9122222bc9ef850928d222e24b1c3a5128d224e50c8893051e3f2a4afc00d09ae165427295b892b70a3c4a7c3d102f91f1e98d9603045a1f1a4a4c9472cb23d1a197c7650f4a0cba4a3ca8926f229f42c59261116a)) (q (ReplayFast.packedGroup 6 0x38ec2c281b314691bde1c585e914761b1c51f858b0fd216b22f4c38b0d8e28fc1df83dd147a58cc52087a502d213740b180c906e6230437b85e922b11bde1c58a350d8e28fc3d2858b146614f4250942c8d8f0efc0b483dd071628f41c884dc877f0e2c1d283730d8e29041d085fb077d1b1e18e838b0f6a0e941b984df077a44d485488f5146e032c0ac8e3b14690f761ee838b0dee28fa1eec38b06e60f74520839f1f9d0f761c5831f06e60f745aa8a3687bb1da4363838b063e0dcc1ee85971476467c1e18a3310da152c92a46c786e60c7c1d2853f281516be80b8a3689bb0e941c585af0a6a1374032838d146228fcb199119148113762d786c709ba14d41c58a31147e43ec3f3d25914811b1e1c58373076a0e4c9768921148116be1c58a3689bb0e2c1c38a30874b0e2c4f943698c1a1aea19ecbb91e91069618e8317146105ce1b48ce882c3034400d81610d7a5b44bc7416b8c1a384a0b0c4dd01a2006c963816114fa162c0b584bf01aa57ec226926f22be18a452f86d9095a3dbc33f8ff914361a6413f416b80361b7453584a71ff6046c765416189ba034400d92c702c20cf40d3882b02e629240b581a50dba291425383a51ff614f42688a42834b4b1c524801b097e0354afd844d1156457c72081a5148602ec25683931c2653321d2c58b0f4a129c2d788b1224e4df43f380c125b105ae296926f148a15041d2876d094e05aa0b9c4dd01a205840b986c7003520ae4158173a58e006c5248411122e21cc1cf87a519f6587c13f81729057006c363926d0b0e15b42d696531486129c8af8a448fd353bc45846c78a8245fc20844dda58e058419e8a7b1512467452741a58dba3904562926f034a101c70989e2867b0cf4363824d10550cf6068833d09ba257c3d781630fd2389c604801b01ce2acc60186dd2f1e366c7c38fed20025b8404797ae92bf166426e89231812034400d833d1a62011c021803d22ae2adc10286dd2f1e393c0a78fb289bb0cf42cc838b09b91b1e1c586c69057105405d8d4315a609fc84044dd8f5e13723f4ca91078a140a363c4150176350c36387d689bb1f6417184dc8ee30cec4ba87988d8f15fc2cc87cb0ea211fc4758828867b0f8c0688b9f0f5e058c6088e270dba006cbc78c6c82c3058406886dd0316006cbc78eca865711ec23c860d089e1aea0b0c18b01a212fc06a844d24de407c4558eef02c20cac29696ea82f305e453184a314ad05e625684a714a505ce52483311425052e286818081a30344143414993321c2a068c0d10b321abc26b828d130e11ec112951d13d21f72068c4d7051a261c0a480d12db22e6462040d1851e0344146898709ae47a4bdc8703023a06341c9814b2dfe1b1a0a5cdeb1f8e3f347df97b51afd0526146898701a2135c0d3814b0292246c4cd86b91e0e5ee4588833d023a0e2c0b9817906d9058605a81612c111b1e36383790ddf1bbc52446c7949e0de4544919d14f51aa64908a8881a30a3406886c708de1a84359860d0b3215bc06a84d703962c8435446c7850e1b1c14689868d8f135c36340d1850e0a3406880090d72135c4c386c781fe11ea35cc60d039a1aca068c28d01aa033406884d7034e00844cd832b009600f419e844f188611ec3578b110d530e2c37d828f0e061aa458e87ee8d53110c35486b914ba294c52f837915491ae6b70979b06f229a43638a888d53110c5228a4314a21b1cb7043a7981211da195c1a70042266c195433d8afe15bc021832b809611e217ac5f3082e185caf4400d8b2a4d0c265844d203e1b3c2d288ff12be0034a1e401f86e60dd46a1401b874e007c07e801b026e162454182f514760e1cb628a7f064a3cf41d2832b11621d32195c76d10b6449c18692fd053a1e8c8df42f5803e03f400d813715060aac0a08135062e16243b6937314fe38fc19e832a80372a0c00f80fd00ca0bd451d801b13fe16a43548a7f065e2a041d581630f5e0e1c8538b9f06d91aa600f965f074d006e00f801b01f90bd6541801f01fa0bd494f89fe85eb0bd41d3c01f01fa2a048118a8285eb007c3a885970b520e2c272806502261eac9cb413b8a9a1d2c659401f94962a0c1d3839f0d5204ec3b6801f14de30dc35c401f874e04ec00f8a7f0ee22a0a00fca83074e0e7c354813b0fd2007c81682f514dd1fa6541876d074e0e7c09d86b9ad8e2a02354c3a7027628ec54186b914fe1aa454083290a7e1d9489b95cf21ca1e1c1de8a6f0f5e260235cca3b15061ae4b188a808d732a0c1d3813b0d7228ec3f4913514de141c0969113064d1fa651d837507c51ae618a8a3a874f0c741d38a83073e5c1c53f83c110d221c48939151155a2a5c54043a7950629dc35c83a71cda2a021d3c3a70fd11ae653b8a8314de1ae44158a80844f089c58640bf844e02fa181c2270605248e1138922919f089c4674e1d844e5cca709c227214124fe113893e9c23089ca4c4e0f844e429234fc2270d3d0546a4881509bdf089c84b4a2f945e0542516ca2d02a132b61138cac9bd358fc0a84a2b94560542032c06502a11f4e11387d28a2b089c28a4c39844e30e26f2c2272e712b8e1138ae29b93089c90a47a78f4e0542466c22711992c8e1138b229697089c5a54ba9844e2ea26dec2271b791eae11387aa9643089c5904b69844e2da2406c22710191e8611387a099b3) (q (ReplayFast.packedGroup 6 0x4e74180495f89a6153c4bf92f4922f013c073833d122e2c6c0ba817b0c86164426985b9205e26142bf836b1bde0db248bc33d02ea245c0738ad0922f134c95380e70b22245c005895f008a25f24afc59109a649e437d80b0922f11342c884d3163640bc4c2467d831e4dea19ec0e70b22134c19e844d205e245c0329145254e146c82593d50cf9245e07397428cfb2c6c4c24081889a1644040433d8b22134c81780e70cfa039c6ba80e10516039c043825f192d04c619e91450a3a1644269813126a619f2435c06900411e161708b5a867b451428e8591237a4a148d2833d0f0a290c4fa84c7148a599c35e88ed0ed255923c2cde1067a16762c8928514990cf614691450a3a134c9bd8591237a0ed46f08b01009e0cf45428a171eca16749a982870cf916761bc8cf9022e021a19ec33d0b2246f42ce8287010d167619984d3254e16448de84c7076a378458087851432283c5068a110b3a0d1c95a8cee8f0b0ccc8a285330a3a134c9538591237a0ed46f08b010f0a01cc1a38cee8f0b297452a8721122e4d2219ec04f067a0ccc2c891bd076a3784580804f068e2d0c83641d99bc2134c5808a1b150e2a241998547177a2efc5f18a750e4216340ec828712be21ac436864b115e13c4955878483b337840ec8a8697c737848698a86977f2c042698de1177a286c52f807314362a1c52f864115124a9c6868a750ce24c5a5ded02f010e045c9bd41d983b2270a55ad01119d904ce6f08b01009e2efc0998a3f1412413c55a834914622d0e1bc8fa0956b2c040998a3f1bc228f42c884d326f246f41dc92a71362021c390875904be3452099cbbf177a37842698b01009e306c1dc8ab50692242c5f18ef5168606c40968a171416303c0994b43809e23945a1875898372ef46f08b01009e13b40a08759290e23925dfcbbd1bc2134c5808065050e2efa5f1c04f17be4324307907b1c652f7e02788e51dda0504093943e977f0d2402792a7205e05043ac808711ca26c451e8cd714112ef62699081177a1acc3d38287199e11ea5ded0811c222c4423d4bb9882e107466d822919812dd6390905e963b2f7c6108c47045a2f8a586c59109a62e7c7e48b0d012e01146274b0d973e1644269847d1a9645142a785492ed52ba667c8d150f7a3442481c90314092ab628d91449207240c5004aa5873a0e7c50241d98dc60762541c09d16e927660498063004127564b7836e91df187c4774981876230e226ecba109ba04e44ec47159b3e1c52481c7e112061d941998a03073e5c14b6389fb21de27f2481c33314060ed45028197120627ec2a4858f1cd5257e1bc975e922f0e54abe4903873e5c1247ac7451b552006027819c82e70d540b947478c0a306a39bcea91a7608d472f40818e6e240c040473780b247aa354c0650112507c526443d8e2e02240278373087a031440089fd0e86150450197312b2910f603289f50502292c0278a49087a1aa438b8255071603240448ec71d92441437586e5148e3b0476587370e861d1c13f92ff11e6258cbc48db891e7013c1b98a4914a2421452748d3809e0dcc06289fd140a421450148c1811e234a3bdcbb517820abc5df4171874605c221ec6690cca09fc02786552a0e1aa4129879304aa022421e877b118613fc2809604887b013c3548203047e01941a58e8d28ee10f2415cec51d492006044804f018a27f488289fa8ef702241c5814111851aa6032877a864f1aa42c58397064d1fd6044804f14f658c453e46459e2619147ee4085881a02123f4c9192ccd19167a186451b051f9e5288a4f204629221f0c0890f9e0f823b7cf271c960b4c801472d9dd638c41698f8883074a1c1a9834b03051bde4f780c514151b1e944917727dd18661338edc857b30a45fc82bd18e511a623491ee89eb3b2c74682671cf50f861f08ef309ea3e5a2f4d5031cd116b678f8ffd05a6392227ac2d31c71137639b915889872ecc5d182bb17790f765da8ba505762efa1dec2530716000cbe183510b9e2fac1d2c3af01110c467ae82bd1f1103161b99619018a022418a804f06e64d8c53e40c58622013c0448399062a03141c68a7b06e643842ae84c30e5629b41de886901c605643da8e3b11da298a188c3732c3103161b99619062203141da8392818b03140b483b50ef503160b483b5018a0ecc1a68089062a0e641da838b009e2ba4434886d01c6216c8ba816f21b229b438a834314f239fc1328bdc818b0e940b48089009e0dcc53c80c52c0226ea1d2c04f250629f2188c76d01120c5447941b38ede1864188408981120e2c0278a38811306cc1c58089146106ce1c581b3074a0f7487d83ad147a525440043dd871606cc1d2929f148106ce1c3838b147e15043f3838b070e28fc87d87b5147a525419281b31c7a0f720d9c3ab00ca0e2c064818b11721cb40d9800716510f76032838707160dcc51d86991ed205f44ea43bf981211fa0d9c065051e05f47944177819244ea044c3dd071628f41df81690d8e28fc2c584dd036628cc0448a4106e6456438b910c81130e2c0d98a3307ba28f41df81690d8e137427283b502c60e4c2d480c9009e0ec43b987f501123e6c8ac8a2d144e1cdcb1095a50e4e05dc27a41b3871617a451d83dd147a0efc0b486c7147e13742c581630b5216b4458888d0dee29043da83b10ee61fd435e84e50b2a) (ReplayFast.packedGroup 6 0x28fa1f4c4eb14510e3e1c783a1801a28c21c7c28f13610c360fb8bf6802b0f04abe886910da21c442d88af22ea4544186878b2b2a17c400a42f18a820bc49c442c59d623b2411b8e68828f025c6d6413993be2a8c1c78b06801b00344d882c513e60ed40d29380801b04e451d83e91466122400681471469003616289f3076a0e8451e8053027228ec00684c7032d122616289f3074228f409c8a3b001a032c51a84c72b1628e21f4c2c513e60ed41d08a3d027228ec00685470a6e131c26c9243146a28dc51f80cb215e2bca1d0c2c509be04e451d800d13e603241da8bad0ee628d406583a11466263c1f49277225a28fc51b87170b1a05bc29d88390c96241a1d0c1391476051e16289f30912122a09cc00d058a27cc09c8a39028e28fc2c98a9d09b61c5c51986ad066618ecac988a2828f0b144f98931126a051c2e58a3c828f04e4b4d8a3882730b144f9855b058a051c00687b50b4e27cc0648089027222c40718563147e35bc39a83a08ac70b1426f800d0b4e051c09c88bd10e6587c913827f14110e864768963146904e60649017180a28dc51981391742289a0a3c14701820b1426f800d0f6a27cc9c88a3d0666474a0a3c2c509be00343da89f30b420e8451c9391147a0ccc451906f23aa21a451a8563028e13241fe849a87430b144f983a10ab7562c51e43a1a1e2003616289f31482003451d855b074228cc25686c323b10e86162855b001a28ec52089f30b5e26c4b1a83a1282d16be2ad873b116216bc2ad873b11621cbcb269389147d1cee162800d147629044f996552c8e4bbc060886314691cbe2ad8a41058a27cc9828a3c8ab729042658e6d147d132e51c800d1476290416289f3099628d473c89b10ab61ab6b4d8a3c8ab700344be8a3a8997132c0068a3b13620b144f9872f1481132e51c800d147629042648c3f239a28f2006c00d091703c451c400d94820b144f9848b018626c40658a350996030400688b125de1af4afd400d8192405c0068a3689170b144f983a101920224b2a88b1202e122c51b8a3f117e28f43a6855d0ab6409cada448ba5c62a5a162c2c51476122c044912289171ab42458a39147e4e244589633224e447c52046ad947e122c51c8a3d0d5a1c5c20746ad947e28f418f848b14720b1451d80c9011252549c491fb1f423ed452083790f7a0ec47d886ad13151306b3a95aa89170b140788a3a858b0b1451c854109161724150448b896612b4253897f13610b16162848b0e7626c2245d1b1031a28d425191b2858b0b1451a91b11362122c2608a332d16369c9ab8a41072a5bf451e448b876a06947d5833f042608449c58d0500de28ca162c591058a1b1497d8988858b26c42c88413058a21a44378a33111a208c47184cd091527161d89114931354ac51e946d146525fe519919b146909e6b109161043609e24bed1cd14811cee258902f14650fce1f691591b6a0fcc39d844f0aa925b625095f3297d0bd637482f4890b08ac242495f8f4e22724adc3651bdd0ea655283a88bc31784130485586e621523afc4a30ebd1f062c687c092072e7c0324297852e0192477cc1304a921660d489d88d4706ac47744538d46114a41fc38712b520de59980c8900b36b403247a79f16032233eca9b019119c60d6870f0aa9191e3d490db2d0226249c88773243d190e1e889c48b3b0de441f44d39b8e0902225d46914390ee629489d684e3189c138433d9f1625b2190d78f0035097e1cf92d283b31eb43ed4131955e279406589ca825f15bc9a040f181e237840ec89bf03b204c409780f109a6097c3d289b3077219f439093151355097e0ec80f1160227020ecc1d902621644942812f04be40bc521425f8eca497c1468a0a83b33784097859c826303c409889c3025e04c42c8928514a104be098833d025e0a340ec412f960237840978e6d150904be5808de1026204bc41b8902825f2c0419e85912a5604bc8d8825f14ba29cc53483ff09c646c453487650a8e201212fc3330642097a19ec25f01e204c46f08b01137e27044e1833306430de48f6425f826203c46f08b01050e16444df89c113860ccc1cf97051372152473540f1a6f603c4190902f160204c412f8a691512157c52e425f84be112c26992a701e20c84817833d1bc22c04098867d01ce013c58686430c8e0de4bcc4647948a157c528464394860de47b1425f8896134c95380f1064240bc6f08b0101ce013c35982810e12021c12f867115d229a452e84a528e6323a225c59109a64a9c0788321205e3784580813101ce013c37d844b0c8e190c140808704be2162321c44f0b2216e495384510afe145c02785a319d2190cba888ce8c8711440738ccf21d5112e37d847d08ee011488583fa86432ab4825417b9b6e412a099c321157d03c648b8281067a039c2698de1160204c448b86b30f4e190c05e9049014a04cc0bd81750182164402785a3254e16e4817851704be03c440f888d08961c24344895f266617541b382a31451257e3708a8b10b32ba46828a69094a2972225cde1160240bc12f84d3254e164402786ff2d5a19c4058847715d2112c53492eb14b91e9e99b93668c8740bc48b833d02f61e9c35984d308f6190c41447a790b2113c35984d308f6164493c8de1067a19f409987a701ce013c13081ab2d22037c002836b054a0d1c4af92a72956)))) (q (q (ReplayFast.packedGroup 6 0x139403688290afa15ec2bc856b00a211e408d84d92f020f3c9e7916c8147043c12880a3000e010c6a5805184b6043c128860d02a2139403688290afa15ec27485230a2e30841b7805105c61d6c601879e80a301441178b6f09de2d72051c10f2f72094430681a70afa15ec29085230a2e073410481fb0c624f5c1b683cf221e028c08885610339096e12d810e814715f42bc80a284b7148c1288b5b05c220e40fd8209159a096c2be857b0a4215ac1b793d70c621bec3ec87ea821f1394275833d077a043a051c0a310d5043e19e84e500da20a408782e310f1043e3dd869d09ca01b4414810f049e1e745f580510b9e08c4be18c208f770cf427484eb07160aa2277c4ef16fd1a7619e84e500da20a427484eb0d3a316417182a88f3b2a44127469d89ca13ac1dec04705c2051219ec5790ad61394036882908fe05440d3857d0af6010c127833d0d3a1e741de836f0902025c606886a8f3b054419e84e500da20a46198c2518b218443f28c06867b093c02181a70afa15ec27585210a4a2b641b7833d0902025c2e7802117ce3034034469d849e552417e8b12877b013c1de83d5264d05460a8820513d2093c70882d5008607342e7833d8afa15ecbe1836e82a308140a8810f04172c441284151840a15f42bd838b05aa043c783836e821f15ac272806d10524dba036c06d021e261c03284e50af214842b585172af6209c19e406d80da1eec08784e50c2613a42908517041655ec104820715e6111c26781512f0206f43ae802b279231a2123c097004108365a88baa8417043c0328c09071601b43dd84e50c2613a429085230a2e55ec5f3820926ba377c015875504161ef4634420b96fe08ec633406d821e01b40a8c38b18120932036c4e5021e184c0d3857909d215ac28b806d041610c41238065041a1d54329919513c60544568424795d6043a106c57b1a85082e036810f0096069c2be857b0af213ac28b820d04161a7420a954f048e28ac41095af06dd1a762908517088e043c2cfc61317cd082e28b806d0416043c272861309d2148c2cf420d80da082c272810f0c2613a42918517041a167e3cf8754841b043c232857b23ed082e087804b0c2615ec290851715ae0bb45b684472ce211948fb406d821e012c2be857b0f3a01b48ee820d05aa261c57c836e80db043c02586130f3a2a5c290851700da261c1058af326ba111c577869c80db043c3ce857b0b3e01b421984e50af214842b585172af6093c23e406d821e012c3098a970a42145c22384d1099a08140ce8b41143201b44e0479d89ca043c29085170f3a2bdcabd824f280d2be61238249280d2bde087879d15d708244c3479d8a46145c3ce8aeb157e30ea579c5210a2e1344aab4aeb821e13942bd85210ad6145cabd87dc867b23ac6f482988537181c19e425d85c60e2c1b7421d81460082087c5210a2e2bac087821d17d6181c5898444843b043c57585790a4215ac28b847f16ca00f46018444821f2bac12e84cf09a215e4290856b0a2e043c23f821d2f72111210ec38b04120a6c4be802b184208bc5c0410f95d6087412e8aeb09a2148428b8445040e36f40874aef899a0672575c06504ba13342688ad1833a2f6212ec5790a4215ac28b847708f2110421f8b4504b9218e104879e8d3b1394290851716be2f0c11d822f179e3084306957b15ba53145a08b8501d2218c104869c90c72d045e485210a2e2f2c222841b1369130e26180431a3e2bac58d8c210c1a2e143f28265176d130e5d9886301122b641c984c317460d44169800317aa1f3c5e7486395de2b444318bc295df2794575cd1f00062f3a568c24b18412afe1928a8495632be45204aaf97021eaa556cbf717f21612551ccaf1a8208d47808f2f0f023c9a54fc3d71c312a6e50e8187024e3bb41c74a9780ca074419b81cc94e70eb41b34a3795521262518ccc30452337a513c2ff1aaa0e3a3b3c76707b10e9e5b283a69313175c2e68988943b0c04472838e8ffb1ff475549f392ea08624f3c7af017d27965e78bb3046e2f0a4efcdd91baa1ba46e949d993b212cc2588a5693b326d425689ba93af25bc2c249cd9e22360411a8fb693972ac44f389cc93633a6c73f822f1a65263e092813e9317000ca8d43bf973e13641df49898a9a257a4aad01d12aa1432497c1c50f5524b67508e77125a24bc0f38b451cc525fe4bf84a3095a2bda4bfcaef094e2baa4bec2e70fd524d67428ea90452397a499ce611a7a08d4755493192623a82496c92d1d4124c674d823b1a6524be7508e7703da32c2496ce7703de3b0a483cf19046e3fba435c5250a4213ac43548ed8a36147c03448bf9f323e9c11b8ef68d371a6c45f8231046e3b9245fcf7704523c6a451ccb904623312438cd8b045e3dda431c229176520e6306804703991ff6b8f8e871a7a08a45cc8e608ec31d847af47f9988e2ddc11a8bee8d5b019477186ad00c91e3e81887f11652148c768478b809e164c5c6474d973e2e5239dc92d0f1d1cbe2c98f8d26611c7e1188d988d5b1ab43b08d6c8d5b42f403245f18b26454a2d7d379052916863428804871f03c41c745639a321ff22adc0c3018e2a7a0e4c0e7189d00260e481cb001238aa26fc7f91af913666a580072cc107ce49981f3125d122e38f8eb08913328c1148c9e871f0e8414583a1071e4fcc51c8a0919fe) (q (ReplayFast.packedGroup 6 0x158c2ad82848daf00d4064870f2c9217ac3c545af81e216bc03246ab8192273c3cf87350eea2b422e8c9951b59051e34286ba806b01940a38d5f028200d40c885ab01e203f42e8804f028e184430687d70c0e01946048d5f0b9e173492d902f0dae417409b86ab147a1c8457a977b16151aae09a8ac6806b01940a38d5f026e063c0c885ab01e203f42e8804f0c2218343eb86071812173c2e693791626496c81786d720ba269c1c281390e561c9401a413996ea04e22e8c04f028e184430380650ba2173c064855113261e6400483d70796475c2de4147828e2a8454f81470c12565c06485cd0ba21aac35a8aa10282013c57d9441026e063c81781910b5603f42e7937900ca1b64058813913ba1c84558900895f70f5c550c1470c12565c8958aa1290e2f7a550c0c90b9a17440a386ab0b22182430085bf00ca11b48959379009e28f455193d90529277609c8b0913ba2bec8058aa0828f173c032804f17aa051c8754bd580ca2f3e027871c96fb08d42e04af996fa1552502caf9143921c66788871047608c46b249fb940a27ea5e5c2092e412f1e78a8d0489fb140427e944b0bc92f0e018808f177f30acb5440ad889e02b25dec3930879258e24b8f0512c51dc635287350e8a1dc25dbc2a300412eae6d996650e9642c25d1c3ab06cd2e8617f80c888932c6c2244b85a9e22da2599c2e12b812b0e84988288d1f1654347497f8952283a358c97f14750b2e04b92f085671ac41598e2105623a5a159c2b305963852413c1e91ea11fd65678bc70dca209c73145f38be62b0a193c7f506e6022402783270fcd07be47481f503dd281618c808893f702240278b33018a27f45008a052b9a27ea55ac05115692cce5998a4c93e727cca3a46b19d1e1ac470b4b8184220a425bfc38b2ce52dde1c590b293e7031409a89fa831327cc0de81a707161dcc1d8816317d2464c7a4818905c61a2c28f83c893e709fc1c589f30d163d224f9c38b1e920cec1c581ab1652003c1d891932e7a4abc15289f296df1b747fd43f38a960fcc1f686512c752db608884248143059c808858501421f1a5b5c4e52bfd2d46044876318d62fe41a88c22969b065c4154b438716049c1a591fd0fe12d060f48cea966702240278a471666294259dc5a90112013c0cc8bd7176a0b245e04b39935603144d94319862a0c645264b33ab9a2922207c04f018a28044fe840f14051aa60278a490d52293a37bc1d50ded2cc69888dac94770e3c51d40f3903e03ca485c90b07412c362c28aad05a62eba561c41b15852c1e3d7850296030674212410f821e270a57ed4f3123a006a57ccac1011105ce1a6835102e52bde6a1841515a52bbe858946689f713ec7c44aeb8b1a486a56bcb6b0aa92b463d685eb0fb52af601e975c9147036c17c838e9103220445182370452338254bcdb901d63512548cd951aae07ac6ae4a2b9e3e08d46c749e9868227a24c5c2311f123e043c0898a93d32a6c55e838e939b31445fb823718d1267eaa3838e931708c43de8371167524ae48c87ee922f3c4c7dc82371fbd237e86e8d4090f33ec411d8d7690c7154c3cb94ed1291209e0fb81eb19a50bbe3cf82ef0f2d1fb63428ee88f7707c4729478f939a1e3c11d82371aa11e3e3f68f028f1b025c6b98a1c8eef08d45c0469d85f60e3a2e0cf271dba07c466444ef9e5a3e1c1158d9a83df07bc0fc8cb6891f064470e859103220cf42df419183220f5ca224191a1f214743bc819101e2319498394f2832306440328151009e1ed41d696cd091e23543c791d715be1c72247c04f075a51a424784768323064487c87770a46019402785a709de1ed41d694f30b820984a1c88df19ee0c022e0c7b5009e1e3c594858f23ae005ca568301055113be2c887a700ca013c3da83ad0f1e123e02783ad29e61ed40c890f90eee14ac297851d1892019446f94390b721c0497f829503f6081c0e08069125506460c88b3088ef019402790ea87a732bc19782311f010ef61178e8c865f57c418bd0070f023ffa0a8d0fb0aa231940a840db81b638ca174c20510c50546b4d80f1009e5e0466c877301e20544b4d82990f6a4e441ef96e305d258cc0c942e98aa243bc2e0875d133e0cec99d420d842a0f4a0a8c5512d2605420a9c891091d054662b8ca501e2084c0a8856f17c241320a8d0ad21b5043e0a88089062e02241b98387021e2704bbe89b900ca0cbc4df87a50a82565417488b50e2e45d40a9812d2c2505464d9878d021f013c4dd4015866614fc1cb801480a31394028813700da0ef40878207021a38dc667410f877a13bc088880100a213941de84ef022226e41278b6700860294087815100da20a40d385790a4615ac28b929b0d3a08341188c210902025c43584770182127c07a97811046245c3cf88b71e1e0a8461d8325167108361de929b021e05441068c328d3b05445a644ef821e139403688290af215ac23b83bd09ca13ac08a889502a20ef41278043021e41244c543bd80da1394414810f281d096e1048292821f09440a8810f187620e45ad81fb05c24894605410f82a25ee42778bae80a30144087825b15fa0ef2277d37718750ef6272806d105221e219ec1112f01028e08d978080a32f640878251034e15ec05186fb00a2010c08880bf079e5e02028c10f04a2183427481a7014619fc2aa86fb15c6) (ReplayFast.packedGroup 6 0x39a2122c0a51566028405587c70576084412242bb85220e1c4a7423f81562acc05280a1047e1f1c10a87031de20a44122c38702f908fe0558065042a08fc37f8298847f0854055824500b208fc01f8437010508fe15d8707047d0aee10a806501560a62122c0a1048a4b8417982bb1f0e09cc79842f38142376c70582671ba10aee5598065042a02ac14c87070dc60aec1368ffa857719e41368f2d0bf2171c4d4424584aa02847c2900504da381a055c245156602ac11581171cd102ae12280ab04aa040c703826d200a53fc1328f56848b02ac55980a501423e1412a81170b85050e0508eeb01120e2c1888f890e5a049c1648f5f02865ca4388881681572acc05280a10d261f1c0818119050e09140558eeb1bb63dec2fc8ab91352207440396a71f0e53fc79881eb03ce3e047af8605086e187c76a40ab811e2acc05080a50d261f1c83b8ab30142029434987c7022e039c055802f1cd109165598103022e091405080a50d261f1c0738bc31d1909160508f731be609b41328fed29fe3d1211fc255014a11ea050c0a1047d05ce0448c73155a0b4c5d840a1814205cc609824482e70284044838b07a2136415d8351070e2fd40b9817c857702841c593111a9502860448351014209141c883ba81430bcc1ab8355069a0e2c5cf80a1183a18440038b291b5a40c42ef81350eae1d6c3e88f8d195902865cf82f306ae0d541a683510716032404485030fa202b47c680a12f86173c2eb85df10162dac4f893ab20922494088850107b902861a682f30a0602b43e88b9f06ae0d541a8838b168e429c4058dad19420224aa282bb0141140e1c982f3870e0f541e88351011220ac1c5879d077e30742ca80070ba105ce1a883d107aa0a2c17981731b5a02241c59311118505ce1c583870b9e59c44ca828b05e60f541e8835706a202243bd88c309fe05ca1f5c38b01920fac2a68ad6872309141e8824506a202241ea82b30716091403288a1166109161a680ad072209141c9838b072209141ab84d90a05139e0cb8161033911de044804f032e17921c8c35101123e3c1c5834286e71a2c0f040adadfa04d2054c38b0159021e044838b1c3e5924560407f807601941c5807f010e02a402d8c190ee604d2193c5270c52243215dc089184e2fdc15d8bae826b0dcc12d813507220c9a1b9c25b026a0e44527804f0ddd04d60278373026a139c28383130a2a11dc53a451586e6013c29d851514fa0e6c417451586e62d52283c38b028204d40d28e3e89fb0e2c19f44e78112013c523889b149104d6044947507160dcc044804f026a571c23bc92114d9096e044838b009e065c12d814113e6388a12dc4e7009e065c044825b0726093473484771c460b4c46988f289cf13f427385070726093227ec04f032e022427e8507177a17a227ec04f032e39a40f2854d09da02241c584fd1d764e941c993c089cf0e2c0238bcb170e10f223bc04f01120e2c23b8bed067e2d3223bc04f032e02241c5833f0a15096e2a6808907161d0c2cb93a5289642042f241d984b609420e8c51d2751072e6fc910f1d7d05fe11b8f1e82ab50ec0dd40a3987e43dc07880350145036e04b8514815b0cfc3cc403d8c12051a01ac0db225600d451d80db032200f42c992bd282212ec51a8a3d14825dbc519403d81b643bc09b80350322013c51e8a3b00ca28fc52086990f82243c1898c5a806b00f41a28034807b036c8778155006b00f40bf80db21de00d40a08bdf27e2215201ec06502fe036c87780351afa07440e58beb007a055409b80ad026a39f41178d2682ff036c877803500ca013c0ec8d7d02fe04da0ecc47701b643bc01a8065009e168c273875916d607642c987ab1dd1139e02780db09ce16442df846521de2d3a273c04f01b6019435f847781b600d40328beb09ce16bc23b41d981b643bc01a80c90eb21d6c2ec81d88d5b43ac03245afaf86036c877806509ce1e2c3ac803517d6013c2ef85af1dda403447245af81b643bca43455b81e20a52273c46d1081036e06d858f0a9203c427393310b5e119428293110ab601946af804f1a963ba2273c06501b6357c01a804f0ab6139c2d746ab802e2e7c45381650b0917c61bd8a188b5f036c0328d5f179e156e06d937900ca3344577413980ca3ba438e828b028d036e0c7803503224de403281370282036c60481d101e24f542ad85af02722644b5d83208b5f46b42adc03500ca036c0e580ad009e0f3c6018beb02aa30242ad8593166a1f2cb76455b8eb215444e740ad806a01940e880071a9636b42c880ac850b2a4c4a34139832200d40328beb1c265cfc36e40db80ca06449bc804f006a04dc0a083d701b62874142855b0272412413580450162158e1908990827301949bc804f006a063c09b814107ae036c50e8bdf050a156c8178de50b2236f48758e1308da11cc058899125be0e141b894e1027209b4706455b8e3a139e3f686ba850b46b406dc3cf006a013c06d8591205e4e7c142846d25be1d6c3878860850b17c40328591079e00d402785a3132a1d74b2496710e1a33a41b341d9809e164c0ec40db806a013c2c880db0eb22dac4058b8d0f961644032804f0b4633a435640db81e216441eb83cf0282063c01a819126f2019402785a30aa23a0435585af0caa1b5c06d828506ce139c6a587ab013e3132142c0e10f1e))) (q (ReplayFast.packedGroup 6 0x351418383cf1b05013e688804f029e2b34726435380ca18341a981470b320d321a9c03b156e3dcc7af8f3106a20c942f943519f0208bc6ca434d80a218340a3892f077d0d2e01d8cf8868300ec015431980763d02188c03b1e19067e1d8819e85e724648b042bd8076088c15e9192826300ec07081311bd50b6e9a3961c859700bc95942c99a9208f2163cb9f274d0b162068b3e857f17d430b86e903ee107440842bd8c0619c215dc03b1fa50ace01d940485630ed40ce872913560e745e989ba855f00ec1da8a3b06860b6a13ac50109fe0b2a139c03b1726312c1398bfe84b700ec5fb822918a1096607f810d11d9095601d86830d0a1a042e9825504ea41fa12ac03b1829094e01d82091269093601d8f1f1f8e08a47bd42478ab60192122c03b2bed08fe01d8eaa845b00ec87581e18076058404b8d73144e0d6407881e1173e229c1b1822d08d612f462e933f0332130c5e88584845b0784148803b02c2025c6b98aa9143a084c384422b80763002113c03b044d078601d81e10e39089e3fc823704762d8a0fcc03b1dda1a720f0c03b03c243aa0f7c03b058907860f781e083eb0dec53d41ef80760f5c16241e180761e32020c0410f31060e01d90ea82fb00ec8744041807605f43328b2f143a010454d87a70c9e19643cd90e70306153486a852b133223fc6b186ff181a04340ee964f00d2091a0c1c66502fa2cbc01d8a9b112a28720bec6650e0e05844c3847a82e7357411d8f5682c300ec38e413581b23e1411d8d6c81b308bc38f40c589421b1a056c8b9089102ae6a78dc88143342c4138f24811307bc4748089199a32ea044c1f7134901fe20d8f80809f34447f58fff1eae0c5c2f9403b809e02ac032803b2c6604d201dc0ab00ca022418c82550716028401d807f06863ec201dc0ab00ca022418c803b07160d0c67740a181560194044831901420e2c1a18f5e80ff02ac032807f01ce0e2c056834301560194044831901b235da056c08f004a2efa027c0ab00ca01fc1c5804f018a096c3b981970f6a1fbc0568e23269e4abc73d827f0ded02b60558065009e03140cb80ad06963a6404482bf05623b34752843d09f90316055838d015601943bf8089018a27d45018723081d03160558065018a0e3435440d984a602ae05583930f5e02241c5859901b205841e284610f9e05f41f0835302e642e45868c7082fb03640b080ab07261f3c1c583c500fe02e43d7808915b22ddc5bf82bd2171058603f80d901422db20a1c50d258903661c5807f01560e4c0a1817d014203643e386af02c105f62cc87af0192455c0248af114410586055839301421f1c3e787af00fe0584b938b4308ed0586050801b028b1b74bc784ee82870364055839301421f1c3e782450d5e1a9435a8b530b321ebc01d838b019202240278a9507c20d4c1a58b0d03c2113422c845d003616b40bc8443042613f206cc0ab072601fc050838b181203643e7847b021f046c21240d980fe02ac0a183930b320e2c491820518121ebc5e587d50d6a1a945ad8e67021e0d2c06c4143ae4e0582087c089009e065c15940d981560e2c03f80c903c205844fd40ab814202ac41f807f80fe0f54400807e810f07e47ff407f80fe00ec0508d451d1a32d4043810f01d236e406c85c31cd2095476496a9109e2114a27948b2ba6430476340d981b20932087c10f0e522ce206cc07f010e02841c58393084a302460182910f9e2d6c10287991cce0364b8d8a70810f02841c58065070e10942e183d104160a2c0be407f871601fc0328cd12162021c1ea807e810f01940508089071610941e283d1296901fe050838b009e067403f808704b20f14212408781120e2ca5a83af069602b41a1407f87164c446b98252807700ec1298ab30076021c03f80890716060c0a1810d07260c0c5a881670f5e0264b698599044e2ab41638bae828700ec0868ab30076021c03f81450726050c3e78b3a828b2acc043807f028a02220c1cab30076021c03f80a1011230f47af8f01045a3ec40868143028b23bc560414387160e4c3e6822680772acc01d807f1aee02241c58d57058e0abc6948d71024e2bb2043c07f007602841c580c9011201940438b831aee2acc6ab85e105920abc6ce961b0f9e0d4ca2e88bb144a05f2043cab3010e028403280ab87aa1092043c07f010e02245608b771f1d021e236806500fe0e2c06480890c121f3c0be86a1010e08ac3b1828f044e35cc2c193af144a3282054c10d052101fe1e8838b04220cfa01dc38b0156050c032803b042202a4400972917b601fa054c0a902862acc01d821100ca02ac044838b009e06641d7834b015a0d02054c03b042202ac1c59777007602a4027814300ca02ac0ce818315660e9201dc14300ca02ac559808900762004415403b82860194055804f033a02a40a18065047e02ac559838b009e0aec179803b024e428c0a2977309da3b1c75d8e6903ea4f02179d4b501110aee054838b29722fb43f140a98286019411f838b0576084405483488577050c03280ab15660224400850a82872acc05280a109f2050a122c0a109f508ae1c5945d07d65922043c0890716021c70f83eb28b9050e55980a1014a1f1c47780a515660284055829104021f1c12286fb09de08fc0a1822b0c31091655980a1014a1f1c11f80ab048a23bc0a1822b1002) (q (ReplayFast.packedGroup 6 0xcacbdc806508f2046c382827d05290cae16a83d900ca261c144945883eb1834358805100ca0db46a6857f05161c144c38478827700241718051038a0b8403283cf06b20d6c1ae8135211a1a3c3d4813681b343ec00482e305aa0b8403287990c0e2d1409d834101b2261c0e68005284e010409b9233070a07d41ec95e710120d640f68371045e35720fac065052a261c00482a3034e0f3c08d891b12fa1ac419540418f321c0c02040d980120b8c5e5400983ea0364004806481b307d40328b130682302414584d906a61e1406c41f583ea019458983411812202c13e80650d3e2c8c097480b80ca2d6c44944d980ca2c4c1a08c0904f907d60328b13068230240fa82e70f82011c13ec205051601941a9821b045e1e6c6bb814f1a5107d609b806516260d0460481f515c257040048bcb051608141a99233045e44048578d9c83eb04dc032834103ea162429a889316b6082c145820509b20da41b38871101626541e7873504f9224e0328b130682300c6048893026a1204027489380ca0f2c1028b2306cd00ee01d8896910300ec59a40db8076036a3b8c03b0ee121c601d8ba2827300ec09c48618076517a1e9c03b07a51d9e01d8766865f00ec197473380761cca42ac03b1145213e01d89cc907f00ec438482f80762a8a416c03b133d20ae01d89e8904f00ec48b481780762bda408c03b144d202e01d8a728db700ec36d4807807624ca39bc03b0e6d200601d89e48ffb00ec58e47f9807622023f6c03b15d11e3e01d878e8fc700ec4f347dd807626c23edc03b12611f6601d88be8faf00ec3fe47d580762b5239dc03b0e751a6e01d869a8fa300ec541412f807604ba3e7c03b13a91f3601d8d428f8f00ec8fb47c1807634c23d6c03b18ed1ea601d8a988f3b00ecbcd479b80762ada05fc03b017d1e3601d88ce827b00ec09e477f807646fa3bdc03b19511d8e01d8cae8ec300ec4c0475b807632f23acc03b19b1112e01d844a86d700ec1b547578076472a3a7c03b29f11d0601d91928e7b00ec5e642f780760bda39ac03b210d155e01d85568e5b00ecb4b472b8076448a392c03b16911c7e01d8ef88e3b00ecaf74711807651a2386c03b17f91bde01d898c8ddf00ec5fd46d780762f42363c03b15191afe01d8bba8d6300eca1c46ad80762b6a354c03b22f11a7601d91d68d0700ec4f646798076224a338c03b17c9196601d87d88c3300ec753461780761f722f9c03b0fb5178601d8de68bbf00ec7e245d180763f52130c03b04c1171e01d8e5a8b5f00ec62945ad8076390a2b0c03b18a1156e01d8bc486db00ec1b6451580763f02285c03b1af5141e01d8e708a0700ec7cc44ff80763a6a1b7c03b06dd0d9e01d836687b300ec1ec44fd807635fa27dc03b1f8d13e601d8fcc898700ec7d0448f80763f5a245c03b1bd511de01d8fb883eb07d451c445980ca0dec81e444980763ac2001c003125900ae01d8065005633941188d10887b04d4032440f84623e221f5c03b2be10f3601d86ac877f00ec3cc8caf026104d601d81352a610b667ef823b1b0509367bd822f1b1d044e01d85990f5a044c39e87d8822700ec3d685eb23ed00e63c08f88803f00ec00f848b07c5007e01d83e31dd200ec126801f0b3245b401c83cd05b100e601d83bf049a166400f916d07c60f8417281ad2d9a044c3d786af079e04441b68dbd017e00e40ca85610a360fac93a86dd06423cb41148fd487d73dac82543e180760f3c1b343dd87ae0d0e01d848a849b007cb62824c867b00ec7e08f7504523c6212dc6dd286d00563b4801484b3065c2e1424d87c20cf41ee83e304b2257412d803b1dd211b4239810d0222110c3c48957049a12b44a1425b84b20f7400e800b003e553410987a70cfa1d4409f425980760f8419e86a507ba007c0e283e30b321ebc3ec874f1dd2096c236846108e60d0c05c810d022242e41268c110f1225bc20583eb218643d412c801b088205e21f5c03b049a52a4221817914fe014cbca43e187ba5e041f143b5822205f219ec03b07ba09841f1833d00760ed21eec03b07c61abc87543d5889a58521e8c03b1d510d0e05c94af0a42288200fc03b07aa0f441a1801f07c643ac77486af022a03fc0888461049a006c3c4834106ea292425684a71486484c52243d580760d0c1f190eb0d5e5e021e8c3a106870f8c1df91910f9600ec1a196ec877f00ec87583e2876b43a41f1425b84b6308200fc01f105a0f8c1a1c3cf0e81007e01d940507c65e0401d83e3076a0efc0be87a9280a03242e1810d022a03fc2308473126a0d041a193930e6a0a4c4b19189118e007c3584343a02a0d0c73f82291cb10efe01d940507c65e041f183bb82220e921dac03b280a0f8c051848f202a0d0c3b043a580763ba21c9c03b1e910e460d68ba0866b0cc419a8a4c871b00ec890438bac9e15521c3c43722665bd43394263870e38c40fd8e2f04ca368c1318e45221e388a1c3c03b17622ebc721826b0d1608f4694823b1c9a015437d859906d10d5e01d8ee906ca0d843da85750af615bc3428295007a3264799850922f2046408d83d906ae0ce4ae98a1686af574c504435580763ba46a5809f173e16643d78aad046a2e0c55740879a223ffc0f88f56809f019443c804f1d2a08ec0438d1086a701940f2820903f608141a98879009f0194027823b1aba) (ReplayFast.packedGroup 6 0x21c1258003038a002400f847308ea0194049867d06022424304873f09ca1414a2c851b0a3a3534503802305161c0c3188dbd03b5024e043824b08e611d40328d7301260654a5683ab10e24b5c5f693e2810f000c125801f08da11d4032803525be4a9c4848cd1112900de7608ec71cf63aec7658e6903d600dc17a4009817e000c004828b00ca021c70c814715c624fc47f813701b211cc23a8799129a01046688dbd175626540e2901103c6372410c4137810e02fc0328009051638640a38003074a002405f80650516021c0208e19028e43ec001847508da19a400d89d904aa516412940fd800603661d28064817f000c03280d9017e03f42d48163173e058442797c308d61a3207ec0bf00ca2e7c06c800302c208ac427846b172a098a06cc009051643ec001806501b2060c0b080970036372440189d881b313ec032800312961a6c04b87d91b9235cc0bf8d02817f000c1e640878012000c3d787c700ca1a9400f8599035645b414285170a321eaa004c0092129010670c86ba8013000c03280410012386435087030d5e021c064838f13321e7c2a696490282387a055c1ab0749021e03280410e72002438186fb0d4238640018087143e1554a1b87a103b600140078c4f0749021e00181ad03560f843b3404380ca000c0b04009a7e60194001816100ca000c00483ab102643ec0558827098a598a004c003001200ae0b080648013002400180650606025c0c1400980ca010487d8003068200246de8cd103b600ac3a584c5026e286450d89ef224a284a015c82d071e23ec2f84009868243ec13080650f4207cca868d3f079e1e3a001c06500560b9c4c38003008600241e78297010e0364164836b0d3a11fa04cc7990f3e1dd44a440878056091a004c00901e2010c015829700060b9c06c887103290026015804305ce0a5c0018009079e02fa004c087008600ac173806515c6002419c8003205e44bc04c8798817f03641b34087808600ac14b843c8087019401580430529002603280351c220022021c0f10006019401580430c1a2c445cc813b010e0f5c4c140878056010c00182e71e0e0262021c00300560b9c021808701330f3c17b4087805601940218611039a001c07882e715be000c453804f8efe0652021c0f100060194015898705ce069c1eb83cf009e38440218b2f1a3e33b46de80bf170a0d9c04c822505c21a3c50b84cf1c6e0d041f5898b010d013e00183cf07ae01940158987001204ec4c182fd05360d9c2e784811b5a003c90b81668007013c00180650056261c173948f107203f409d812f052a1c1423c960d0b020dba07ec065291e33cc078912b026e27ac3d4404f80563c1c032802b0006261c23d80fd07b2120459182952bce0d6425e84cf0e0e096c4c183bf0b9e201471b804e84b7000c032802b130e18445908167809e0d0207ec065130e03f409d82d5006903f6481847f07961a72001c02b00ca2da42e7891f0005026604c8762800701940158b690c222cbc14b8b9901fa20340014099865e0fac04c840e80070194001971b142d03f6032802b1c220f2c16a836681331e041e9402b80560f3c07e80651a3e026423a8424813300ac03280fd1a3e33b40b3825b06de25cc04c83cf040a082455a8f8d0a5207145e0879f160a137c39a425b805603f40328ced02ce096c68f83cf05161ee41b4842484b7014402180650b321f048a987af038a42e207ec02b01fa05ce1a081f5079e01946a2823b045e3b241648e8c81fb00ac1e780fd051601948778207158601442d185910e9a00d40e08135038635341ca96a5131e09f2098c2bb09f21b942e840fd806a070c01583cf03f60a2c10483ad034e490495e81130976096a056c5850f963532015c28b01fa00ac0048065066e0d040fd81f502760d9c3f58173065500ae03280ad16ce00aa056c043034e02fc3f187b906d100ae68f80ad005604c2131c19507b100ae35880650fa633440218b1b034e02fc2bf83670e260c3c6f2833705c200ac131814f07d502b603281a70086347c05f87b50afe1ac41b38131015a409438986dd1936070c96b87e511fe14b42978630826308141ec819501fb069c03285a3006a06440e181c100a203f468f8ced06ce1ac43f18167205e0b844b98d4d28ce04dc41493330dba158a07ec035066e081c10483d9031e070407e80e127160d4a07ec035066e081c10483d9031e064403280fd0b2240bc18380b1069a0d9c1708973179642fc414827d0ec604c207ec035066e01441ec818f0382070c0c885ab01fa168c0d3806506b616dc2da813500ca2e7c35582d909224334594868b0c4e003c674814d1f5d0b668a982d9093a101c20488ff13ad0b6603282d90d320c84802435b80ca04d45cf8dec86a7164463284bb089a15244c242d79aea0b5a183c1a702d61b7456297630bd50b664e58b371c1507d66bc82e7040e00241458337027601942cc916d069a2b341b3879b079e388c0a787dc827700241719191027505ce16c830702e504ee032800905aa07d4195813b01b22afa195c879098507d609d800905aa0b840e282c906820cac1ec86b103e90cae1d683ab207904ee195800905aa0b8c1648481027601941a082d910f2217c11d83071ead0b2630687eb0d0a0a2c164432b80120b5409d83d9038a0b8403286b1026a0d040fac1f50b02))))) (q (q (q (ReplayFast.packedGroup 6 0x646529819113ee2954199819514be03c431686c114b1065619987210a721da4ab788f110b648b43a0419193ee15242c78a5324aa03c452c8943066621b448883c326aa0ddc52f800d0ea6008a0c7c003033905e61f98a70826705e40c78a1b0266284c0c896e9142d06460bc818f14361db41cf813314260644b638a188323063c50d813314261cac50a8f9d122a454480b8c05141a5934508418f82f204cc5098397031e2f4c4f7418f82f2063c0998a1325da418450c418f8266284c0bc8015142d062eabc874082f3000c5054133800604cc078817914360a4c3ac417f8f5e1f3a0bcc00302fe285c078817882ff03c450a81510aa23a0450d9693205e283c4d68a0d0d8212320bcca15239a282a099c18b0006282c0a8817913de0ec41a381331f4505e60018a0b02a2285c50c833302fe05e41a38399098e0abc507899d107658720c5c003141628647368a1a82ff000c50c8a0b063e05fc50d911f0736495a0bfca15143205e6001817913de1da4505831f0e820a7490741798006282c49389290b9505de0018a450956292a0b9cba5059a2ed20b3c1670b5904ee09d813882cf0b4c24741658006290c1bb8a5c81b3000c06c413b859e0b3472841399e5e0c441688e2c826f000c19f40fd8006067422440d983321122062c003018a1dcc06487b10f3e191c0a8838f067e0a04146834106ea0dec4f096330f6a599c5958aab20ae5afc35e9083163d03165d696330f6a000c0628151071e0e3406c837706ea0a1c0cd80e1139636e206cc00310c103162a9854d0a661dcc0a8838f2c661ed4b5f8177000603f40628b0f24d22c52062c0d9018903f6001820e81b3000c3da926916324e1455340c580062cac5938b1f0b120312067c1bd1b55033693b86cd0d922522049c0030525022608886d680cb04440f74043860259943ab40418006242a015c17914b229942508a7680475c441d883730725002682282608007000c0048023005605ca001c009004600ac09d836b06ce1a740fa800300ca010c3f584d7008211e2021c009004600ac09d869d00ca000c1b5847f00830a244c3402b8046000c0158289172100ae001806516da008c00182891731008e001828900460eb43da96cd269240c43ff87110a5e14ac3bc802b11aa043407f836d00d205944cd402b80060a3c032802b04c20db4358867f263e160425f8c988057000c14780651652033c822402380ca008c015801f0b32092c027403d96ba08d45d3402b80060a3c00d80650056044408a817d04d62472011c00300ca008c1d5818b222a03fc06685c31a9608e2011c00300ca008c021803d03de04440b0403d800601945cf828f051236ec01e86850496352c0208357002e027c3214043800601941dd8342807b000c2848009051e019457182891f22285c53c904703ba0d1422c86da8047000c147828900ca008c01e8111022e00ac28483a50d0a051c0208c9d1696022450b403d80060a3c032803d02fa08e4554811515f900f61ec8003051e01941a1806506b200f417d4023838a000c147828900ca0ce41e583d71ed207bc7348bd91d6a0d0ca868ae3046a3ccc1258f91152100269bc800380120f5c04980d90086008c004800300ca08e414a8d4b1b7600f419b93d9002e0aa42f240938516008c03280931a96311406c80030e0a1bec3818737100e353c06dcd451cd236e476582bf1969024e04980d98046000c032824b03dd024e001823900c9010e0328023006a000c02180878b32013e02783550b5d010e0328023006a000c11c40358f5e092c3e34023800600241ee80648013000c03280230306002401a8023000601940ca81ee8013010c01a80090046000c03285a90756058c043884f02c2025c6688d73052a508c5cf97c30b0a173c2ca88a501b5021e01a816300ca16a402180090046000c1168b9f02c2025cbe188a72a4213948a74043804600de3d787c6806b008c0018065030600d40c885a30046000c0328591006e025c5548b9f1b5a229c05885d700860f640c78d731b7a317417c81e306c6161413982d7173608dc5c440438b4601941e7874d0a2e16f201bc0430047000c0328023006e00d4078808701fa1a1401e81471b5a0c04acb94ac810f00dc00180230b22168c032804f81b2007a01bc0230006019402783d9006e007c2cc83550ac216bc3a64037809e021c38186fb05161c141ec80090046000c03283a50b420d641b0835f0f42024c42a81f9038a09d430e84e9211a00da043c04f07b20024011800300ca0a541d281390d0a0d6401e86010f5a0bec09b404f800601940278167010e1a140bf8ae3007a327418082fb212a000c0328dad001e001c0f182192492456471a417f8046021ca62868500060194382828b0df61c0c9ba8dad1a9e0d041918a2b135a25fc50941678046000c03283a50012013c0b3945d00060194342817f166228120bfc04f298a059c1e780651b765cbc0ca41678046013c1e78009000601941b38685012632745bc87ad026f20bc51e40938d0a019442a81f90e0a36b413a8ca0809f1ebc027859922da000c00f8093038a019401180d98f560d542b040bf846a3c9a049c003003e019438782a9002e352a043c0fd0047024c12583e10126008c043846108ea019466887130329024e032800304960d0a011c0030496008c1a180648047) (ReplayFast.packedGroup 6 0x523c7078fbc83a302fc14681b1017e0a14604866515ce4da419d82e90e962ea40e88828850b01e40d88613017e1b8c0fd820917ce0a1427e8319069613e415d84fb004a03bc42b4285817e06c403c8ae5071a0824384861317ce08140118c09038a01b443c8289026a2ca4596868b244616544148a8b03a240dc14286e08513350411d8316850b0e340d380f112f2000c0118adf0e82066419287da836301e40b040bf800602fc26b8290829b05345c18bf9046a16ba0a6c45d04f902fe05f838d130e01e40a68b9f026606c40e2827d82c211bc8468aad0eee15820d8c38f008206c4188414d80f20e9205fc98700f20e94001807915ca0a4437d87030d5e182c2bd85750ade41fc4c381ab1a961d34355800f000e23fc3db8365029a02fc3d09436817f000c572860b11fe1c0c3578987017e2a2c1a381f8817f0fb400a85750af6261c09980232a6e2a4432080bf09f105364cc827523fe09f40a696f50e5a0e3a0a6c27523fe4e7485b87272e7a053213ec2ef04f314043ae42758aa654d2070d1ff216e2cfa03cc47108e601e407086cb045a261c08888a702f909ce3fc869b083a1cea116c28d01c311cc07880e11a3e000c58040e188e60114044d049030501e6001847308be119c02284711f1a022429084eb09ca01b43fe80e10356025c116829100424e7c03c942a81c30224070806d89ca01b441440e188e60444400408988e6117c23891e10b0a0714604808900060714604838f0b5203841398375138e2e7411b8b8a84e7071460480450ce2412437741e1851a0782131c00314a1097e2cb87430cb1011e0018ea50892011c73482c10741011e0018449008e0b0c1d04047800611240648e23269e4c440238021024e3a6415683a084b7110c00a42538baa069c2f387550721083e2b6857f0be5054e7638ec1082e3aea040c33b0131008e0a980f1041e26fc53f81530046299c817801509620202107c02314ce054c0cdc4c9089a1e24632851b020e125a0a9ca790046299c0a98a010336405c9c48a71150a11342728c10833722f44398413041d054e53c820f073a2f4a082d7470265008e10784830046066c53c822b14fe054c082422b873a032c25386c528fd054e107802301960acc54295d101c622c40cd938914f104167b38a87020a15a40a9419b841e008c0788a7f033607ca0bcc59109b5031e06096fa8047008c50084831ece1af4b8840239402031c011817904b629fa0bcc22b09a2083c0bc849f14f226fc2cc87df2cf2094c5434179845629e4241820f150a096c53f8179150e0e7cb0b891509a24544b4489be84b7133c11541798dc60312011c0c714f22804241896102f229fc2538b6f1ff60f7c0114253a0ce1a4c3a741799402031c0bc822b14f2083c1598a8504a64a9409682f084a729c410782b3150a29e480b88bd10e6094cba3837904ab0a040994253ad42083a0bcc20f1402031c1158a79150e05e4129975282f325842c5858902f22a12129c91522a2498453c422b94f2083c00a804d094214f4543839f12da358415040c7940208ac0788a7f018e063412984a321260052129c0c7031a120c4cb9130818f29fc24189bf018e12ac026820f0dba2a1c1cf81cb1fb108ae11584d5137e031cb868247899a0052115c0f11122244c44688dd093e083c5008a7f09aa26fc2668015009a0ffc543825f20ce10443d186930f8e2a120a9c0cb020a25dc46d8565107a144c0a9420f800629320fac4b91d81020625d80e7002a0204b1c41f3a05e00520f1c44d274e00520edc3750019066e16d95f882f7000c0bd80f11495014e001805282f7000c00a804d13ea066c52280030b22054452683a32aee23c4071887502de056406087b502f5066e001804d13ea054452680150c7656a20cacc871b5e106c6d8418b8006276a0b2c31f27610316b9a8392809b5c9c06293532e220ec429792d70a3a0e4c026919482b712c4a9740c5a6a6000c1d8852f033a4072051c6c509425b0c7b788dd0ab22234b034015818a028c00a8a58818b00540cd40a3818a065200ac00302b627dc00a89b503b6295c25981950146297c1cb876b14b61dcc0c58a5d0b16594c5c788b102ca0de442883a104f2351a0adc015136a076c52b84b303c6296c0c5815b14b9078e0ed8015136a295c25981952b024a420edc1e3032a028c52f815114b600540ed41e3832a028c52f815114b627dc0e6c741053a0ccc3b4920e802b028c0ca8a5f039a297400a8a5b02a2418452b41cd802a296c0c5c1950146297c38a8a5502a2295c2e49016802b000c051819514be00544fb839d0316297429b85472eda2a720c5c01513ee06544a089450b9500560ca818b039a00520c5c1690146065452f8a5d2e06062a0e6c1950146297c54e85930e9e06348d88717248216fc3498a53063e14cc24f90670ed248bc3c340a3839a028c52e87a5223a06520edd53b136907360ca919d14ad028e051819b81e22962051c1950b561f8405184cb2772473452d40a38f5e0aac0cd8a5b01461f320cdd1cd032b000c52140c580061cac52e801514b606541d080c52c62297a0cac01514b6250c52b81952c660ae44fb839d0a82590c09941958e56297452b888b14bd00563be8a57002a296a0c8c0032f01062e0c88a5314ae27dc19993891162216c0ca818b14bd065652b936d2711)) (q (ReplayFast.packedGroup 6 0xa0c00a84f90696107427d41f189f20d2c0f883188507103401d86e30506039c143828d130e13e4188834b052e0c62141c2d1050a003427c834b063213ec07784fd049e0a0c188895305750b4601d807905010a5e2fa802912a10a0e142825683170f4430c8417047d00ee221803b002905f67778aba82f708b40498133033202ec0be801502f60b4431f81d10d7a1b14256853d03f2339c141819d07fa162c79b8c1f116a1a4c927841e82fb06640be86bd0d8a578c0fc417d845a024c099819902fa1d64849804d02a2153c0ce82b3020e045c0928023206e18f40fc80cb0316456414b8e012e4638220c5c1330332008c31e871724c60f941f68aeb148d05f60498759012608b405d81d105a6039c0998199051205f40c5819d05ae07e425382d5148e4564516871700463f44871965285af08b409990372bc6041ca678b0285ab14d425387c3236e18d445988b70c96238c37886930d2a11ec1f284f10f7a1c6c4e4850a85a7162c3ac819c85a3066400a817b03a2028c7b781f90b16339c0ce42cf83f2128c253801521260742164c2cf27850b0e8318ac2857f106c00a42b1819637da150d38b00290a4e128847a84bf470496141b188020052006c00d0361066e0a88022801b066c4e1800d01e205643b6839b063a0a820cdc19b13560e7400680f102b2054401187692d7a0c7c434886d20de038c45789b702de468406090330029066e0068151039a008a006c293036226ec4e1800d11162702006c00d0e560562006c19b0f5e0a4c0d889c3137600344d597832072097c4dc400d852606c44e1819b056200344dd902d2a6626e2158c2930362270c3b6839b062a0a860d882df1385066e01182930362066c0068329054205649ff89c2833706c401187af137630d40cd89b88543008c0d889bb2b160c7c4d582a102c61c7c4db42a1852606c44e18765137614fc3d78dcf12220e049004293856206c20cdd675202d06262a7801482f34aa400a4159820a26f2066c66324ee1dcc2a988c9019a1d2443185d70f650416082883502b200540828179033629920bcc01b02a229fc3b484e30a8e4714478801b02a229fc3b483252036500438b8a9d150105660bc810583320a4c4ff815900361d0414e810514fe0624537915917da4a920c4ca77202e22c442d8164820b29dc14989ff003615043da83b102b2169c4ae92ed09ba0a843fb8a8114de22cc45e864b10e6315451d818902090a4e0ac801b0b4e257415f8a6f09ba0a4c53f42bf94ee056480b88b101c6574406090372c3a2992150ca770036405caca8a6f0e2a2a020acca770332006c02689ff057e005429e895d0732562c2cd8023054212fc226974702660b0c0ac855d0ad216c445887b501c638ecae88a6f0182125c28d852110fa2a0447b8a3b2bf61dcc36986d512920f22161c39914ee006c80c913901c629bc45887152b2a2a02150ca77003601344ff80150a7a299401582a11162038c44690190ace305a15fc1990d7a0afc53b80150a7a006c02689ff054222c407195d10182032cafe8a64857f29dc00a853d0036013424f802b2bf603040cc89ff2ba2038c458959515024e4cac58a7e8573006c9328022815319dc7854003800602a212cc00304b10ace0018334855f000c27341d980060762156c00310550aa6001979c8537000c1d0429980061f9a14bc00305d5069600181a4852b000c1d440578006015a149c0030a6d0a4600195b0851f000ca3a410980060422145c00312b10a26001893a850b000c148422d80060a620cbc003032d064e001819283f3000c52241d1800629220d8c003136506760018a4e8333000c525418b800624f20bec003127105360018348824b000c4fa40fd80060eca06dd2db092d03663428dad188a001c00b8c2c817f2b3c0fb87ba815739a465a95d303ee509c76340958e3a3ff2044c125112901e603c80d9008a025404480bf130d022606c80450156019404440d9815601e40788ac909ae000c0b1819913a60362055c0ab00f2160c2bb857d0ae203c423986a119d2036c4c3828d0006139c07e80e1877a351206dc5770afa160c2b88ce9074902ae00180ab034e06ac0708261045a036a070c0ab0356069c23983a4815701e42c180ab0c161a8448c929c815701e42c185770afa15c40558ac90e021fcc3a682610c26288a06dc3b5052102ae03c8095008a02ac05fc28d189d02ae00182910222261c0be804500f2160c2bb857d0ae241243a684d3021a0a344b787f10f4234d203cc1b1015601e4604806d038a423203cc1b1015601e40a640ab836211bc35786a10c16119405f807901e2074438180db0156000c146899911fe03840ce85c30316010407e418b867602044ad82f881c3012413a820d01c1036e0e880790156000c0d8807908ca182c0e880bf051a15d42bd846f0d5e03c41d294c50e9a0d9447f828503f22e040c580da83f307e45928a8a81b706c423281d100f21c0c1d294c50df602fc14680f101b50a161c793af0d51036e00180fd033228ac06d880683a302fc14681b10c16119405f81d11052069c33381fb17ce1bec14288fe807335043b1822f11be00e41a84285a86e42da0e8c1b10c16119405f80f107da00541048be7000606747638cb5083a3b020d8c003036230240e880f100f202fc26b846300da071438081fb033a) (q (ReplayFast.packedGroup 6 0x7c1058047840a011a027c035003e300c5b282d71579013608d8190807b065c742822f1a7500de3a28bf0806b00d42cc8037069a16643d7803706822e7c6a5809f000e1a14a628191020a024c027804d0006032c08d811319d2429c29292c5007a52b402988f5004659ac4fc86c516f608d45f94053a95a23d40118053024900f61a08af103b600f4147829a8227169c0e2872503b60a42065cd4b013e1ebc5cf85990ba6032c11a8b730f55013e2cc826b0d1653d43d78ce900a2013c1138340809f53d42cc87af0d1633a4028826b009d01360c884bf0322044c08a87af0126000c2cc8165020e040ca6282970682252c2168209009a08ec75e4165973e1694455849709321b4c2908ce8822b2e7c07f8115146d044e04981910b32059407f811503ae113405c801f07aa0e9c0e1811282cb064425f800301c309341a040ad8682021c026822f19b9021e28a8d89045e3dd2010c2751139000e001802101e20642010c021002a000c00684a5096212bc2cc8a770d5e01e436f8a6280730d0401c808708323c5c1148f70810f28c41a0403997720d02001c003006d00ae0ec801e80071ebc010849f0b32038401c857d0aee16040018789254e04444c294c9009602b2001c1d7000600842cc80870172288401540878042127ca64808702bb20a43a88c08807303840eb849f0072169443e95d7089a13ac028899b02ba532201cc0030042038424f802b187e1cbc953845100722e7c7ed836e81c3166432c40ad8f56007a01ccd4b003d008624f816500060414049807d06820674115802101c2007c104844308ba11cc30980510b3202b401c40e182ca000c049807d093e08ac00f82090886008423981fb0682075c4d0882111da041c07040218456007c0b28003012601f424f8209088630242cc8c6300422b94564825d0c2d0086115801f02ca000c049807d093e08242218c09157a07ec0eb80ff00420044151817e845705940018105012601f41a0819d03ae127c2cc8b9f1f920fc411585170a4a148c2908af305a2554c101868518c621aa115c49f0b322e7c7e483f102ca000c082809300fa0d040ce81d70d561eac1c18c6311d630448558111260219d4011805313f2129c4fe419d8b4616940e2819c83af069c0d5801e833b076c0b4c1f9094e07420b2c49f03220a1435780790cce36d423d844308a237220aec7cb04f903f608c8207050900e6102803880eb04441c44039979600e4011404d9b0a31f46c48443057d009e01380fd140601343948a88809b01340ae87e100e903f60b480fd207a03c402640fd809a03f40aec0f114f503f602680fd0243000c00640fd833a0e6402689d12a7629a45d68022809b009c54080fd14d20134ade8a88809b059407e8a69009a00340ce83992c1e27444348a7b2afe066a026c19d150203f4534812114f601341158a02824306740138151004659ac0b240fd8242003407e815d03ae29ea0aec027033a46c40a8815c83af03f40b2819d073a075a0fac4ad1d81075e5e9819c81fb04840068a81004e0674544839f03ae29ec75a84bf089a3b04256801522be03f20ebc121001a009c8d884c90b7e2a04544819d1406461c361839f004e03f418d86b11d6604cc466827e82bb280cb358022824304845408a890df20672090c12114f605740b2c04d140505760a880232a760672090c15d002a590445880e302ca013409041659502057400a96411162449c7ce8a8882bb2a04259802703e904869e98a02804f009c53d8197009a01d60ce919d1511009e0ce82e102a2008cb3b819d05c205440118769072e0c744b48965115e45d442e82e716c205945ee81d7004e048414e81d50e82280c0c980e700062a048d0959100ea05743fd42e185c20672173c19d1aa6008c0a882e1951203c437c8a8082cf01041a04139827204ec0b342df9292266457c42dba3e632d2146c33b05f10a1e2218015120e08e411b8bc6847345ac7f1416f82de107420b8cc1046e33f20b7c16f046e3c5c7918cc3096e36fa0b7cd0708323fa2068c443002a37c420e8417191903366b4844881972dc411a85d280cb01e4b064003850e019414681330006033406887b5024a0e8c065816f074620ec41e885d10a65764b4180230d7a43c2065c0c1019607e43688aff11a1034600180cd051a0a1c14a80fd0266098c0ce812503aa3d0c547880d2a2653a465f40cd81e20a340998003050e033407e8aa508ee0de45448a0314f617ecba340cd81e20a340018287068201041bc8a0314f6259c2fb958b004643c45d680cd0e022cf45348197002a128473940658d5e01e426b82250f8d000e0688065000604440b0828680cb0a3400181330222045c143870300ca3c1c3d0834116fa3702032c703050e000c08b8341051a044408d8065130e110c00a8351049a10743cd4065850e0eec001c287051a034403286fb0e0608e416d800301fe0d04099848905be07dc3eb42df9b4a39941368e5485b708e406885c3050d08e6032870501a20a1c622824b05b5019614380d10472019414342db823a040c08687050e060a1c14692c50a3e14b41d28d4b087610fc03c8286805300a42ff841923c90b66073819085af13440c842d589a20052169c70303b1008601088ed25e90b4629084e912d6111a163c44500290a5e59682c68507133c00a41f183e2) (ReplayFast.packedGroup 6 0x27c0d0801a819b11240298003004e0de402a8ec10242006c167869903623b240ac92bf01fe05ac066405380a600a495b81d1041e01540148ec1096604ba029c053005201540f5812f8036089c09741eb9d8207ac259820f84fe04cc0148055021e2f6c5ec907083d71b8c014844906ee0a6c02a8ec103d645f411641eb8dc6043c05d827f1a8a04cc000881d113212d424186c51d9648ec36e405580524adc2248ec100aa006c25884ad0946298c22682f5004e054c13f81330c7e3b1c19581d78cde188c30f92be82a70de40e8405580aa075c03c815280ab00a495b872b004e1b8c2248ec10d663b243de8ecd02421294257895714c6113422986cf129207441bb8a3a805300a400d805503ae2f6c5ec8ec105021c0c37f81331d923b2c0f58e69041e08ac75d819d04ba54dcae9422b8bf221ea107c029003601540eb8281026604840388285196907ae00d87031d920a04090824f047a351454b8e8d01de240465a8ebb007e0164041819c83af0484381811d041207ba02ac0290036015409781a180f2096c090811d03ca081c0d081ef04960332097c01b1d8e3b0435987091d92048414085ef026604bc65a94ff1cf607ac734824f1a8a11ec0f6880f04663a32097c1f701de39a41278d4480ab00a400d8ec70046054c320807904a900a6760802900aa3b1c37582e71d91015601482e700521ab45ed8bd9123a083c39e861f03ad00a637180231d82009c420812f00aa0cac014891d1d92422434c827f042612cc752833303a100a60138023025e01541958ec10dc6430c73d833704563aec014954121120bc476582432e9500a622481e5041208541098e69196a3a941608028866f1b8c25882c985a23d6c174827e845711cc6a2819d045609741478cb52af603bc06695d304fe04ca02acbdb17b21b8c7608ec70dd618f4374863b0c6e3b240998ecb00aa3a340d081ed08e60bdc6a28251090a39a20d0cebb04b6081c7348343159504be0118ec1025e3b1c375863d0c7618dc76481331d8e11d42378d451d76096c01883e7040e21fc0668e6910920b2a097c02708921b8c011812f1d9624748618e7b0342186c2ca847508de351475d83db00620cdc1748a8b04a2090c7668e691d1a17f416487190cf6231219bc32b0dc60cdc336950503ca03345658e68825f187c3718027065619b40f283370b2a04bc14f846f1d762b2ca828e68825f187c3718027065619b42248ec11d921a643de821504fe3b3465a905901de04bc1358d4486571124300860306550cde3718ec109623d6c3008605039a3b2219ac747070d08a6114801a865f31bc042432b9d921ef47664329844e006a191c60b05ed019657280650d6505e612381788637062412385ba82b311340ac41cd8d261a640e6431981e2006a17ac00301760bd218bc60f05ad073605d847a83330a0400d415d8362126a061c15d051e141200dc01b01860664b1980228333006c0cc81cd018505660d88496818706644ff815901860e74854914881cf039cb8b408381ce020a170c0e705c1037e07380de850b039c9a2422d81ce08b20c7c0e7031d064e0738192823b039c142400d823a003216ac2d5001901f603e800c80ef01dc00640bb8176003205cc0b900190c5626b800c86231354006430f897e003208dc11b00190446088800c8217042c00640ff81fe0032083c1070019045e08b800c82330464006410d821a00320c6c18d001909fe13f800c81a7034c00640d581aa0032059c0b3001902d605a800c8207040c00642f383560bca0ebc1d712e102fe03580be81b306ac06c419f82c6067a15ec2bd072508ce11988c0860f20b4502430390be13f2068c63301a105ce0b9855a85fb06ac4aa41478006051a17dc003102d05ae001816a85ef000c70942f585ce553a178c00319390bbe00186ba82cf000c0b3404180060102175c2e70f8d0ba60018ae2853f000c14f42e780061052041c40d01050b8620684e085af10341fd42d1881a19ca00ac44700290afe21f80148547110400a429d8972005214bc43100290a462198014851f0fb400a428787e2005212ec435002909362158014845710a400a42298cce0052113c663002901f603e801480f701ec00a420b8cae00520fdc651002907b61f7801483cf196c00a41db8cc200520ecc6530029067621b8014832310bc00a417f8872005203bc077002905762a58014822b101400a411388060052087c55300290416a7a92ac81c30de41a040dd8b823d4c0fb834e8197000c1f140ad864256ea04fc6690029021e06e8087198e07b477e408783ce2d0203ac4a31fe1014e1f1802680134c1c004404f8b4e1de4298404d809625bc8464037888602b400a4035850e0d02015c341067a110c00a8cdd04522f1a00fcfff1a22106c7f540038e56064400f8035000600ac03a883e8057007c01a810e804320fc5b3869a803f00d400f81d90042064401a801f2f72000c268844308e60382010c191002a013401a834103ae000c082802b00421dc4011863b06a211b47fa4021805604140108015006a007c0998b990c7e1f52015c0350055008601a801f2f721a9435a81d70b320644082811b0222008410489872d3a583401b8658804300540018087015a18ec025898702ba008c1028020809b00d400f97b90006300c1e28c09009e0054056804d006a)))) (q (q (ReplayFast.packedGroup 6 0x58240a140658376019416a81ae80cb083c04c824f00c902660dd856f02f2006c0dd828f0f6e1ebc0de804b0c26044c04c8ae706821d5410541138f5e006c1078613034e23fc0dd8113051e1edc2bf81bd0f92076424a9271004e094404a81c9896612ac53140998f5e006c0d388ff0f7206f404c81c90266008c31e84f904170944105420f83760a3c30981a711fe1ebc3dc81bd009611940c882970506006c1a080990392082e0998027004618f4a9341c98b0615bc0d383b904dd02660d382ed01322a2a0ddc7af037a012c30982d70266009c0dd820b0d72072403887ed05da1d2c1598cee841706ec0de861300960b5c0d388ff0416188416896f50e9654fc86a420b837a04cc00d863f037a04cc0398d0c839302ec18a8064837706f41428119035f02ec1288ae4812f025c0e4414990322054422884d0b8a06ea09ec1e303f104ee30582ee826f0cec04f821881a33ec47d686e51f6503262ec85cd019604f43ae8595276e15343ba81370caa59c409d801b01920a6c013804104fe082c9d580b7035e06d40a480d1051e0afa068c0c90eea15340da8d75096203420a4c5d70b9a16941ea81490253018401640d181921dd42a681b50bae173413394d7029204a46fa82c518be03420d7c40b080e18a408980df0aae12c40d7420b826e032c09d801b008209fc013829b0bb2173409e875d0b2a4edc32a967101922b2423d847d2a1e0fdc14785010ae61144258812908160c9c06f8557035f09541bb82a882530a6c2a687750bae17340648149036a04a4a6b8d751bba178415b8da0827b04f423d80cb0276006c02080bb004e0a6c0d78c41044a04dc2ec85cd19ea0904105821104b600ec1b7900d0ede12c4682823908361ef47f2420b878e0a6a0d7c5d9026e03242eb8975041604f423d813b0036032c14d80270082008c39180bb09623ff209ec1370276006c2ec85d70196032409e820b12ea06bc14d80270082008c39181f1842609fc258866b1f5106be09e8209026d04f609b813b0036175c2e680cb027a302414d8027035e0814103827f12be083c25880230c761c8c7f941af804e006c57380230e46025480186eb200d05360c4854905ad04f6065829b0bb204e480681f0826f04ec00d824508f6420414d8133029a04dc09e81af0ede18fc089810f002a08b408b85e8835f04dc0a687750266032c013829b0276091423d908115ca2b2400d85d90b9a59c43ae84f70b2a0fdc1478e3b08fa15cca9b832f0e6606bc1bb919502d104f6122847b0bb217340658279048a11ec024814d0b9a09d409b87750f2d04de0a6829b048a11ec84081d904da01241628137027909b6311814d0eea0a6c122847b210217642e680cb04da11f42b981390eba1e4c38581291c3d09b62ec85cd01961654136414d81960532122c13b0036032c1388041804e01041224271817604ec116414d8266009c14d93b700461c8c196814d1f6904ee06580f11d22048409d81fb0c9e4edc1388026839f093cad3413b871e17642e680cb0276073c67a82ad04da17642e680cb0b2a176a156c13b039e310411285d72f8621dc1b7428d84220a120e7c1cf0282073c0658027024203c4748828f0a0209c601c8094839f01e4140813302423a4407880cb039e0a3c01c8071050a34120e7c1cf071e17642e6826d8eba04e209dc70908f6073c03c8281071e176406581f102764edc15641f18bb2173439682790d5104ee3be862b08f6073c1308079071e1b8c2e680cb04420d64322826d04ea153499b80492c9204ec0f8426d8c52189c2ec85cd01925c24065827109ca0fdc0da829484cf16a4a6b8d75172d00e6252803884bb12c416294a082ef05dc52391b703a109566fc8df50dca37da119c18f005108ae0c782da844f28a40ac4069822a01a20aec6e3045903be2dc8731031103b62dd8ec109620622075c49f003612c40ae80eb045a0b64113824101da08ac1018213013e03bc6f181770666008a077c6e71bae099c6e640ed803603ac16c8241044e08b407680ef0466095437386e904da3df212acd0f0dd63422119c2031996338c1328cd4845703ac00d822b0dce1ba41138dfc845703ac00d8dff0dd6089c70240ef81d603bc029801b045a0b641008227048208ac3758f4f04ca3dfa115cf5504ca3e0a077c0eb00361b9c37480ef044f0b6412b40ef845a0b64100821504823d341328f7c81d7006c0778227045603ac11986e70dd209540298d9084ab08b416c8201048608546ac82651acd08ce075801b045a0b6410082151ab6364c37582651b2e090c6b5422b893e006c07782270456349411682d9040e079410a8dc31bfe1bac2fa8e05090a090c4ef422b80361b9c703801b0dd2127c0778227045a006c16c8201048608544ef82671b9503be00d849f01de03b479f822d05b21b9c3748d231a42090c1018d1d04ce346a113c01b04561b9c374823301d6320463f822d05b2090c101822704ca31e2119c01b0dd21b9c6498c91045a0b641218203044e099c644422b990603ac64a422798f603ac64541ad835a069c14680c8807312bc531402b805600e412d420f822600520f5c6e305b106c608882d902220686078818e82d7106c69e412f8c1a051c12440cd8e0200a202ac61f0cdd014e10a822c80533b0401492b7089201540298003004e054c066811d0966) (q (ReplayFast.packedGroup 6 0x38c09c81d1258622c445e88b710a2209447180f7053a07e209cc0e3000a0a4414b80810266011c067821903a601940c78465063a13fc72c83c1027221a414d885b056a0c2a09cc18f19de3a7c72c8ea1078217bca45886910da212c42d899d10ce06cc32440e3800a0204099806505020e5c071412b864a008a071c395031e006c24f813903a1033e032818f010204cc140801b000a127c06780e3025204ac09cd2c30a8222c48938139227a049209ccf9d04c60e4c14382fc82570194067839701c504a61cb81d081c7063c75a40cf8626019404081330502006c06781d1270227f41d886f914f9033e1ca831300ca127c12f92c31162038c065829927a60ec409240bf8512255c388839504bd02ce286812881571fb418180e902d9029ea8484f48137026c008815f0059022e7ee8fe10dca3f7a040c005052e0a4402380dd008e00140c88291052e07945ac953718c20c345ab406d959e02fc184406585aa0016002811b000a01b40c740498b522e5496b404595820c0414d4005800a008c022870705025064099404588ca0014011801b0c76150c024806d093e011c1f2846700ca01140d381d10046414447c925c808b1194011801b0c76127c022854307ca1c5c94c40658046006c31d811904fe042c09982d11c06029c0468dc0808b008c00d863b160e009c1a081392a4e0a6c168821306010016023800508ca119c1304005808a1cac0138049008e119423184570502001440886c7041d0016395860f000a0a6cb38872d02e64c62002c1330416001401f80aa808b088c0d5808b009201b402380b3000a011401f806508ca118c22b83f907ee020413f82e1005a033c095833b05be195411c412b8536032cb2483ae819f033c1224081803604cc116863f0216020414d8139019659243964081825602046d880a7011a34f2040d6b9010104ae0e2820f05fd0196095810b02c616a496281850a4a0d84032412b82c616a4059822303560124036804705c2118c22b83f9045a25ec1dc84070256124c96281850a4a2e52095c6550b5218c40ff94b505360c043a282f9129a4c62059c047009202cc09581bb053504ae095872c83770124023820b019e04ccb7a822d0232119400d82d7061e173430283df03ba1fd2095c2ab297217a2059c0b302560d64b7e822482570ebc14d820b05fd02ce17e83590255017602e813281170124023800f000e022c23281bb0036077c059827f023204cc31f80a70c0a5ae416882d7098a1e4cb0940a79a7a39847618e1b047e0b3405341df800e1194007804708ce098404e81de848b17a414d4239808e554410c41df81ce077a10dd4490045077e6dc8cb501d235120ddc007001e011c18a82810266020c0554049808e1194231804908ce0884130405d83be0372024c2c5009211949ad802700da011c233845700ba0c5413f8119003604cc31f82c50682549c302866f0c4a574a02ec26103564d6c01381bb050257d409980710fda0a340fe808300ba37140a18d74837709840d582e10b4a06ec17e814307d22e520ddc2e10b4a09840dd8493005a004410d8b952062089614a8eb48437139409f41bb8b4a09849ad81bb041f2f6498c41bb845a006c01385e505362214146821306761d6c011863b2a4d02666ca8e0301d23432040c793098901b603682e70f1601b618c86e3062208b404c802707ca119423383110976011c13081bb0f7e1ef410d81ab093e01b4107802302a2089411c837701020a6c302865504460b7a11cc55f04c502062a881ab06ee0a6c1118080844b1b8c19081f914d60ddc1cf84110536244c19d885311c609dc37981d31209083e37183e50c763b5c44f888f11c21bcc35e8321032e088cbb48a6111fa27e41fa82f280db009c04c83e508ca0c4425d81bb0f7a1b8c24f806b007e0854108820f00da493c82888e111f21bcc19081510046150c9c6420f88ca119c2318457008e09842d1863b00461e6416283170416139414d93191c3d082e3a5831683771b8c0dd863b00460544190932283fb02740ecc05901bd06ee24f86f511ce22240d3c06f00d9065eb4381f882273644790837f1bf9026625d831101320f940fc83ff004e127c154875f111e2244927891300de391c21080230a22054493f826281330c4425d86e305ba008c0a886dd0642174203bc02f009f50ec057404787ca013c84080cb008e01dc24f809901e20c4425d801b0226081c037834a8227009c14d837703f2151403783ff03f9026603b8247008d01de0238613009605348ca4047809e420413f9081031e011a036c4230a1e109a032c4632b3d013e032804f037a08b40788133031e5bcc141802880cb013c0de8285052208b40788232809f026403281bd038a012c309806d0266013c232831505aa118c22b83110232006c16b863f0b0a2c5c0b18027032e01dc3a580730ef501de1688ec6809f02ec0328251047a013c564836d001a01dc2c8819707620aba03bcac9001a01dc157818d051501de0258613072601da04cc10b00b501de0cb805f829a16e202dc1070051013e0818065013202ec08c81130096184c0d3804f15ba1f3cb048bb6809f0714036804b0c26069c007807700b6017c0cf82d70b2a30c4503804f029a06be0cb802881330464089804b00ca0262089c0bb04a22b2204cc0bb034e045c081823d0516) (ReplayFast.packedGroup 6 0xd4013800d06ee042c08c81951d6e398469e85ff06fd00d6013800d00020c5400d8311061e0b5424f8035026618fc0048037007a0a6c02087b50002001405d82d5062a006c099863f001a094411e87c506de0b8ca934041800a04643ce403d86ee13e201bc1f90146074201ac0270056000418a801b061e0b54188827f068203840a9876103f2049429e81708057046c00040219e6a22dc47180650de10036000830f062a0034349801b0c660c4424f82d505ce00ac01386f511ba239c446912722a23cdc0e88a632b5210443af89fd018e29f2006c001001a001405d8633061e0c5416a8311093e2b4c13f82d102660bac1a0802700420f7c02a402180364e4419090050de61efc46e8f6f224e07442088a7c801b18cc000831500360c3c16a8311093e002600180270d321bd446e88e7111a454479b8a6302a60ffc36284870ab21bb2000c0210012048400d800d000200dc1698601007a00d425684a314c605440258147028900d6090801b00020b9c01380370c020b4c3198693001a002401086f511ba239c44691511e6e010413f8035048619bc312804b14c61b14680875e809700dc00086010242002413f866f0c4a04cc010800d006a00f4169859102a206742df8321022e021a020c1470d7d00f63008121059100de000800d0242006c0048021006e01940fc8041094609fc174931f1b1a177c11782351ef204bc78e403780020b9c013800d0242006c0048037095a128c531804d13f215141ce859d04fe04cc1988073185d00de00082e7004e04840048021006e038413f403785ce009c00d809302660054121863f1e323dd46c48515005e068c04783770291000606580090242003401b802108f600f4020801b026618fc0498015004e000425684a314c601344fc8545066201cc1ce8c2e80033fbc6c485151e321a5c0008377005e0552020c01b026618fc0bd806503f21b7403a403d8242006c13f80030082009c34c82bb06f201940fc84a31fde3fdc4a5883f0c7641141ef804b040a008c16b820b131100de006812100360024010803704fe0824001894b004e128c07081f8806f008423d860502420024049866f002a032413081c501ee048400480210126005402a803d001b00340908009004200dc23d950f0c0a0b5c0eb804b02c209fa01bc00d089a0bd401381210036002401082d30c02075c13f80e1053e051cafd86bf020e471c0c2400d889a0bd4013812100360024010805100b611ec0e684790ae2161c2ca805d007600dc13f80150d6e090c099800d183e041c4ab81d107aa278c1bb8679054a0a6a01bc03b01c2054c52384ad006e220c35e80d880bb0084226805b08f215c402881170206125c2968181035d016e22680d30012016c01f805d04fe021202ec05d020657ec01f812100120084049821100ce0c8ca874067862e064202ec59f008d0036010800d298a1134069812100ba0bdc13f813329f601b202ec021001a035402885a5257e146c296852100ba096413f405d82665bbc036405b8042016c00680d500a206ba02dc44d0b4a048401081072bf601745728ac900b617b430786131c8209f4afd844d05ea009c069812100360024010827f026653ec0bd863f0e6602841bb87bd0225016e010805d2a1e041c1ea95fb089a034c00482d7000e012c3c6805a80bb041c1ea95fb089a034c090860b05ee011c02dc27f00b9014622685911082041c06d404d831a2102004c009022e00a200ac0470525002600481e3002a09fc0998121009a096c0238b5901ba01441908f2d1a2607dc800405181f61bf4b33404d8012078c00a827f02420084026804703da016c130803d84fe04cc090803d0642088c028405b83c604cc3538051064200f6a74803c80a3599c48c87732a9901360f1813308f658340d3825100a21884312804c80a309440f181331f22043c151852d0a56149c033804d8fde0c8401ecf2d1eb207a4689402b8c3e4c1a004c01504fe04cc0908021005600d412d8047001218ac06e403587be5b8c30f86a3260e05cc23d402b80b6056200ac0210006009c0908093003601f41a080e1002a11ec1478a47026a2e7c23e859102a600ac35e888302d22cb40ac402b8006009c0f1818500ca220a00ac003004e03841448167038a0d0400d802b0cfe1a0434281e300ca13bc169805104b642340268163022a00540c48169007900ae178813b04b5008601580bb0006009c05a80b9024203fc088801b01c20a240a1812500420b3c0ac844d092e12b428d959b03a1008601095fb03f201949e5402196520a7c010402b8176000c01380b5017206cc090801b01fe0444086809302ce03840b2802b03863b0425682cf03a257ec17b925a80570d04015826b049605bc01a41658006009c07082890286049400d869908e211cc0dd8273114e05940fc82cf056106ee1a08003004e0b0c0fa81528367048405d8003004e006c0d9807d0682038412d8471051e291c07f811102b20c6c16780651106054a0d9c0930175069e2b5857908f106763ca919483231d5c022418583a212b40f1816882e7011c13040d38812034c24b40e38442038a0b6c059010504e60f18a6281ef181419a819d019219ba071c96f0439033e0fd801a8103122c07484fc80cb1b140fc400580ca00141234065810204cc03282810036001424f8047019e))) (q (ReplayFast.packedGroup 6 0x36e2035c007001207940028ebb1596093c7344069835a094a030c007001202f405b849f00d214340304069817e0c4c33e406180d6019c065800500da0c4c10981ff05b6001c0048001004e11ac05280bd093e0a740618061104603d4060806902f9018643788b72ca6018409483c080db001c004800100d6093c065846b296a0a6c65a806f053a030c96288ad043204dc0ab406b8012019c00380cb004e029405e80b7093e000403582110cfa143407c881f1046449c45b965303a210448d18a7c80cf00240cc400580120012031c6e305c10186371817680bb1b8c075405b8dc60c8202cc6e31eb5015637182d08037079c00d40538506006a027c6e300a50136066801a809701e400d40498dc61a1a020c1e1003500f6183801a806f1b8c72040358dc62b12018d375003500ae371904480431c1c00d401f8dfe006a00bc6650035003e37186d8801b197400d400b8e06006a003c001001a0a0c00480070d6e0a0409980710e0e12f400585cd11b2003c30881c70196009c0b687ec801f09840fe80dc801b002c00480070d6e1734000800f03ca06fc13097a3001a091c14e94d72e220132006c007002e180c00580090d6e003c0df82610b9a5e8c0028001001a07f4a6b96e12e220c82006c007002e180c00580090d6e003c0df82610b9a5e8c00282fb004e2b4c00084bb003e40c49c881090019007e00d813104c2127c00f821101a2268c080804f076e022a00fc01b000a5b8400f86e5031e3b1a00bc0070016002435b800f037e09842e697a3000a0bec01380010c2a014c0ed832b221e40c402484bb031d002e0048005000e1adca0787c50002005c0058591048e12ec17d822d004e173408280210c06014c05580348043009c00d8131008235d415496fb06ee0c8414d865f0571002e000818f0015005e00581a10001002e00480050002018400480050016000411681e51d7600f46a2400b801600040d08009000e06fc007c22d0001002e0038009037e000400584bd0459002e00385d50012071c00286b70f8a08f4b04814b001e0002003c00100960084003829d002d001e02d84bd000e0084025800b00120014000802b092600b4009805900c608b402a803115a60984111892b05b60a541098eb506b23a72018c0010486029a015c05b097a006c0258009000a0004116805500ba090c033802b1a2e34bc1328d2d0402080c0b58c748057079400080311caa3694015820104d100c601885ff036e12144248da9103600da033c1e5000236bc69c8e5d1d0603a42428cab0c72085475b405d80b612f402a8001045a07940258009000a351402e8daf1d7239740468077289d017602d84bd000208b40f2804b001200f60188e691b7200f40db405580120014128823d15a61f1402a405b8042012c0008017a9ae003e6ba8db8800f00840048001001e001c00b801908a2016ca6b80e280b70064003800f009600240028001097a25bc110822d03ca015456982511d763514734811f1d19015625e80010b4a08b40f2805b0096002471d836f00aa098410281bd15c22ccc39a829a80ab012c004800504a211a45af8bc91842047c5d9402180420154000829d0096550a010c055097a000411681e500360a740258009000a081c10a8ebb1a8a00847638e690062090c1658ec910921b9440d8ecb015e124c0468db880ab019c0048001045a017402a8261072608140de83210dba06947d9405580020024005804b00ce08b403681e5047a027402a804c80bb019c000822d03ca002402e8243072501b603680010016012c033822d05c2002400292c50a3e14b41638213013e04ac653406d8002002c0258067045a07941708009000a05fc126807b040e01b403987c5281e09840c081ab0a5e08840da40738096019c000822d03ca081c03689c500b901b600081fd04c20e4c02e406780960024002800100c30a0c1408707050a0b6a02ec00b00121acc128804c80b7002400282fa80ab468c4e2806101bd014600480050002535c6ba8da5159636ba027c1d104c6162c454404d80120014000832105c21b747f68acb1e59012e005818f0001002e00080f1048e12ec00d800b00920544011863b009602647ad85d70bba187c3f4404b81e2091c00084bb0016012406294d680930c8436e806f1a25002e1238001050a012c00486a70d2601ac078801b0976091c24f80010016012401185430c76115437a81f911ce0ccc69b404b848e000414282150b220024002847f089e4ed407884bb00160a1400d81d900820aa402480230c76084418f8fac809315444cc820c8083006c70180410c76066c36e40419c0e380c3728e0a8017004c00580e6807b02340274037811a02ba01ac081069500ae64f8da501d234aa010cec71cd23a346a286390909002600082d90e0a00240b081b103dd002600082d900f20a0c3838705023a03f41a0801f046208ec00480210382059a010c001004200ac20d80971b0d00ae00080971909008600080971b2900267b9807f19c9000e5cf85a90e9a4c640b187d100910006000800900060b9c2cc80bb000a2202006c21b003500260158001062a0c3c056802700020c5400d830f05aa0c44004849f04fe0d0407086990042054a004c00d00020c5400d82d5026618fc27c8001093e0c4416a830f062a006c099863f001202ec0158037000a) (q (ReplayFast.packedGroup 6 0x1644004973f001e00142268479007e003435b805e801f001400787310001003e00182a08013002c2c8800500124b74006800b001e002418c824104ae093c00b8019000a000c2ab80cb004e0034000839302ba017402d81e503963c747bc8ff70552024434a837729ca087a00cc00d0016003c00480b7017a4b5c388850c802f0044005400f86321644002800f0001004618c859100060014000801b29a100260058319001a090412780b7000600140008017003205740ec94d7126e0864420801102ea443c2c8839306ce0db4004857f06761c4a004c3190b22000400481788033002c2c8800d04ae02dc05e80050002496c00c85cd0bba101c0a6801d257e16ec2758627036a064a00cc00b0632003405e80cb0002057400c84eb09ca007409f80688033002c0028019003a21048878710803b164400680bd000a000451481930b7d00660058001001a095c92d85a30136235c00c83190b22000c00280010092006e0a8802302b605e200cc0b10015005e005800d04ae02dc05e8005000206a445688590166496c27588cb0b4617340a6862e800f063c003400d80020474001800503d6012c006803b040e080418c8003000a00040c785070c32171c0c58033047d003600081eb0632032c002802702a6063c1bc8ec1009a12bc254813c800700140008233002e003400180050b22067402a8178802f0014009c001063208ca007c19301d90036001800b042e0c642c8800501de0002005c00504660002003c0050051000e0018007063200140d74003800e0014000800f0016007c0f192bf006214b429084092182035c0098003033204cc26293370105000e009800b0196000408e8183000636b400b800d00821654a8f4013800a00045b38209023a0052007c013001e001c18c80cb000a000400580190096011c01380391ff23c7c7fd801d012a19dc16285b31c91006618c800100720014005847b16ce13ec7fc8f1f1ff63f9c00e82370151004e003801e801f001c00f800700360ca406783190196003c47f802700460a242608956801f001c114801b019e058c00280010e1a0474005800f03ba004c11e824108f60a3c899802e8027001c00582290002047400d80cf02c6001433c82a5054e073c01e90b104c1003e517838a800f000400384b1000a003c0ac81f30391003e01580250002003ca68839329ad003e00080210056003c0128007096212cc01a800102c615c400384b1000a05e40d7400f8c3e004c00c85e30f4e00b415e800e806b0304a69861f0d7a010c01b800f006a01242258e3b008a1a248878bd8808b0e5406580270c6616440e88a6d14fa10443c189130046214c04f827b03aa04ca021c44d000a00041c987b50da6010c2c895090051010e30f80050b0a25ec99294608057001c00084b1096612ac002802a804b000400384b1095612cc0028025005707cc09c40258042010c0128005008e092423d40258002001c258861f004200ac111800f008606ac0028045004a0a1c121847a808b00040658027096212cc121815d2e7e027ca8480570045010e0108240805f131409940258042000400384b1000a089c3a082bd024e0112003c007004307ac00040078042001c065824f003a0a6c12b8027000a00047d5809505ca3924027814f1a0900860028fab1f2a0c14bdf8f4a803b001427d80051f5600141608f1e800f001c0028015048600146c78f1f1ef613ec7d581a3011e00bc1608148800f0014000847b008e09840ae82230c0a2b94564870d0196009c003809f0caa0b7c14d825d03e21bdc33587bd0a05001e0658027000a0254002847b008e032c003829b21925282003c0cb004e0014000847b008e05740f2804f05563fe46c78d051e3e13ec7608fab0d2e009407481b91bf6211c88788650d060df2002c007000a000400e828502ba008418c822a803b001c000815d00a5001e0038023003a0c6412384bb0002010c35e964511ba239c4468833110e065a021c001003a12ec1238319000e008c021883100c9010e31d964520022374109888d1f660c7c0cb4009804618ec02d94d1200201bc0278d12800f007418c82470976001c00480cb08da116c05280bd000a00042a8815129a2090412780511c4a0cec41b80430e922a4c4a488ff0d210146a68805b004e127c14d805106ee1742028c02703f20aa4131806f26fa03ca00ec0cb00ce0074003800900460184096802703ca11b40028001031e11247648ebb0f7e1ef47668051053606f47348acb2782086c276832b15160162028c377294e074200ec005003a389414d8061025a032c013849f0002063c224837703a2162c9448541116a45d49f6401d80c2019c0038009017a0014000806b2a12050404494ab027e06f419d8123030e1d2402880e7003a1e4416d4051800254240f2829d00a10076275801d0002001c23589af00c501ae0308141067620dc0008067000e00240658027014a02f405b849f00d6162ca5180c100da162c24f88a9033e29d2036c0070012127c19d81bd00c204b405e80050c9a1c5c021406b800e002405e80b70a1a0cec0de800100c2032c01380a5093e29b42c6813f025a057c0c3818f03021c5c29d80c109e50186000818f0002001c004806100ce032c236800500d6009c0f28241049e3b2475d8e8d1cd21a540db8843109a550c10f905b0122) (ReplayFast.packedGroup 1 0x14009800102ba0794003800b0b2205e400084b100120034001800501ca363c7fa8015048618e478f84851ef5001e00080070022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37835 : (runProg 6 (evenMask 217) (s37835,get4 s37835 0) p37835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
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
  intro h12 h14 h16 h23 h27 h64 h76 h78 h87 h88 h93 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s37835 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R (R Z7847 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u88 Z1021 88),(R (R Z5070 u14 14) u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u107 Z1815 107),Z6368,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z7165,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3641,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1240 88),(R (R Z5188 u14 14) u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u102 Z1995 102),Z6727,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2712 113),(R Z7323 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z384,Z3868,Z384,Z384⟩,⟨Z1359,Z5640,Z1359,Z1359⟩,⟨Z2201,Z6869,Z2201,Z2201⟩,⟨(R u88 Z2876 88),(R (R Z7452 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z772,Z4336,Z772,Z772⟩,⟨(R (R Z1542 u14 14) u29 29),(R (R Z6098 u64 64) u128 128),(R (R Z1542 u14 14) u29 29),(R (R Z1542 u14 14) u29 29)⟩,⟨(R u109 Z2326 109),Z7012,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,(R (R Z7626 u64 64) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3394,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,(R (R Z6446 u64 64) u128 128),Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R Z7186 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3713,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1279 u29 29),Z5244,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2054,(R Z6765 u16 16),Z2054,Z2054⟩,⟨(R u102 Z2763 102),(R Z7358 u16 16),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u1 Z414 1),Z4044,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 (R u12 Z1421 12) 27),Z5773,(R u27 (R u12 Z1421 12) 27),(R u27 (R u12 Z1421 12) 27)⟩,⟨(R u107 Z2232 107),Z6896,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,Z7479,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4692,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1582,(R (R Z6168 u64 64) u128 128),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7047,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3104 u128 128),(R (R Z7740 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1124 88),(R (R Z5126 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1885,Z6574,Z1885,Z1885⟩,⟨Z2648,Z7263,Z2648,Z2648⟩⟩,⟨⟨Z300,Z3771,Z300,Z300⟩,⟨Z1318,Z5387,Z1318,Z1318⟩,⟨Z2080,Z6786,Z2080,Z2080⟩,⟨Z2795,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4153 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1461 u91 91),(R Z5966 u16 16),(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6929 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2983,(R (R Z7538 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z923,(R (R Z4766 u14 14) u78 78),Z923,Z923⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6256 u16 16),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R Z2486 u128 128),Z7078,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3179 u64 64),Z7782,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,(R (R Z5172 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u102 Z1979 102),(R (R Z6686 u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2670,(R Z7302 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R Z350 u87 87),Z3828,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1341,Z5507,Z1341,Z1341⟩,⟨Z2100,Z6814,Z2100,Z2100⟩,⟨(R Z2839 u87 87),Z7413,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4178 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1507 93),(R Z6040 u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2307 45),Z6962,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2999,Z7597,Z2999,Z2999⟩⟩,⟨⟨(R Z986 u91 91),Z4866,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6312,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z7129,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3211,(R (R Z7816 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R (R Z7852 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u88 Z1028 88),(R (R Z5075 u14 14) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u107 Z1828 107),Z6392,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z7170,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3658,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u88 Z1244 88),(R (R Z5192 u14 14) u78 78),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2018,Z6734,Z2018,Z2018⟩,⟨(R u113 Z2719 113),(R Z7328 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z388,Z3878,Z388,Z388⟩,⟨(R u27 Z1371 27),Z5651,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2205,Z6875,Z2205,Z2205⟩,⟨(R Z2887 u128 128),Z7457,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z776,Z4460,Z776,Z776⟩,⟨(R u93 Z1550 93),Z6110,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2330 45),Z7022,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3076,(R (R Z7632 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3418,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,(R (R Z5098 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1866,(R (R Z6532 u64 64) u128 128),Z1866,Z1866⟩,⟨(R u113 Z2613 113),Z7193,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3721,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1304 u91 91),Z5273,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2058,(R Z6770 u16 16),Z2058,Z2058⟩,⟨Z2771,(R Z7364 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4127 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1426,Z5779,Z1426,Z1426⟩,⟨(R u107 Z2236 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2964,Z7484,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1592 23),Z6198,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7055 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3134 109),Z7757,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R (R Z5152 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1889,Z6588,Z1889,Z1889⟩,⟨Z2652,(R (R Z7282 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u23 Z317 23),Z3794,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨Z2084,(R (R Z6792 u64 64) u128 128),Z2084,Z2084⟩,⟨Z2815,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4162 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1465 u76 76),Z5980,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u107 Z2269 107),Z6933,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2987,Z7554,Z2987,Z2987⟩⟩,⟨⟨Z930,Z4779,Z930,Z930⟩,⟨Z1654,(R Z6266 u16 16),Z1654,Z1654⟩,⟨(R u49 Z2496 49),Z7086,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3184 u64 64),Z7787,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3614,Z139,Z139⟩,⟨(R u23 Z1162 23),(R (R Z5176 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u102 Z1983 102),(R (R Z6698 u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2674,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z354,Z3843,Z354,Z354⟩,⟨Z1346,Z5615,Z1346,Z1346⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6844,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2846,Z7419,Z2846,Z2846⟩⟩,⟨⟨Z724,(R (R Z4183 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1514 93),Z6064,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2311 45),Z6967,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7604 u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z992,Z4888,Z992,Z992⟩,⟨Z1755,Z6326,Z1755,Z1755⟩,⟨(R u113 Z2520 113),Z7141,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3236 u64 64),Z7823,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1032 88),(R (R Z5082 u14 14) u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1841,Z6416,Z1841,Z1841⟩,⟨(R u113 Z2557 113),(R Z7174 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R Z1248 u87 87) 88),Z5204,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2028,Z6743,Z2028,Z2028⟩,⟨Z2731,(R Z7344 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u88 Z393 88),Z3883,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u27 (R Z1385 u11 11) 27),Z5756,(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,⟨(R u43 Z2213 43),(R (R Z6880 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2934 113),Z7464,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z823,Z4568,Z823,Z823⟩,⟨Z1558,Z6132,Z1558,Z1558⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7027,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3092,Z7703,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3436,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,(R (R Z5117 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1875,Z6552,Z1875,Z1875⟩,⟨Z2626,(R (R Z7226 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3758,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1310,Z5296,Z1310,Z1310⟩,⟨Z2068,(R Z6775 u16 16),Z2068,Z2068⟩,⟨Z2775,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z469,(R (R Z4137 u14 14) u78 78),Z469,Z469⟩,⟨(R u12 Z1430 12),Z5787,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2241 107),(R Z6921 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2971,(R (R Z7500 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨Z894,(R (R Z4755 u14 14) u78 78),Z894,Z894⟩,⟨(R u93 Z1614 93),(R (R Z6232 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7063 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3143 109),(R (R Z7765 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1134 88),(R (R Z5156 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z6598 u64 64) u128 128),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2660,(R (R Z7292 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z331,Z3801,Z331,Z331⟩,⟨Z1326,Z5478,Z1326,Z1326⟩,⟨(R u102 Z2088 102),Z6801,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2821,Z7401,Z2821,Z2821⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R Z4167 u14 14) u78 78),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R u93 Z1497 93),Z6014,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2274 107),Z6938,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2991,Z7559,Z2991,Z2991⟩⟩,⟨⟨Z934,Z4792,Z934,Z934⟩,⟨(R u88 Z1662 88),(R Z6280 u16 16),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2508 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3203,Z7792,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z160,Z3618,Z160,Z160⟩,⟨(R u23 Z1166 23),(R (R Z5180 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u102 Z1987 102),(R (R Z6710 u64 64) u128 128),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2678,(R Z7311 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3858,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1350,Z5621,Z1350,Z1350⟩,⟨Z2176,Z6849,Z2176,Z2176⟩,⟨(R (R Z2864 u24 24) u64 64),Z7442,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z750 u11 11),(R (R Z4188 u14 14) u78 78),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R u93 Z1518 93),Z6078,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2317 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3028 107),Z7613,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z999,(R (R Z5058 u14 14) u78 78),Z999,Z999⟩,⟨(R u102 Z1770 102),Z6336,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2524 49),Z7152,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3260 u128 128),Z7834,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3375,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1039,(R (R Z5086 u14 14) u78 78),Z1039,Z1039⟩,⟨Z1850,Z6432,Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z7179 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3696,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R Z1252 u87 87) 88),Z5218,(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z2046,(R Z6748 u16 16),Z2046,Z2046⟩,⟨Z2749,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z3980 u14 14) u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u27 Z1417 27),Z5768,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2227 107),Z6886,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2947,Z7474,Z2947,Z2947⟩⟩,⟨⟨(R Z827 u78 78),Z4600,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u27 Z1578 27),Z6152,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7033 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3100 u128 128),Z7735,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5122 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1881,(R (R Z6565 u64 64) u128 128),Z1881,Z1881⟩,⟨Z2640,(R (R Z7247 u64 64) u128 128),Z2640,Z2640⟩⟩,⟨⟨(R u102 Z286 102),Z3762,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1314,Z5346,Z1314,Z1314⟩,⟨(R u102 Z2076 102),Z6780,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u102 Z2780 102),(R Z7379 u16 16),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z495,(R (R Z4149 u14 14) u78 78),Z495,Z495⟩,⟨Z1452,Z5854,Z1452,Z1452⟩,⟨(R u43 Z2245 43),(R Z6925 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2976,Z7527,Z2976,Z2976⟩⟩,⟨⟨Z907,(R (R Z4762 u14 14) u78 78),Z907,Z907⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6240 u16 16),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R Z2482 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7775 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3561,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,(R (R Z5161 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u102 Z1972 102),Z6638,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2665,(R Z7297 u16 16),Z2665,Z2665⟩⟩,⟨⟨Z344,Z3817,Z344,Z344⟩,⟨Z1337,Z5493,Z1337,Z1337⟩,⟨Z2092,Z6809,Z2092,Z2092⟩,⟨(R Z2835 u87 87),Z7407,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z618,(R (R Z4171 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1503 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2299 45),Z6954,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2995,(R (R Z7565 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z4812,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R Z1674 u128 128),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2512 113),Z7104,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3207 u128 128),Z7805,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z177,Z3633,Z177,Z177⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R Z5184 u14 14) u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u102 Z1991 102),Z6717,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u49 Z2688 49),(R Z7318 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3862,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1354,Z5634,Z1354,Z1354⟩,⟨Z2196,(R (R Z6855 u64 64) u128 128),Z2196,Z2196⟩,⟨Z2869,Z7448,Z2869,Z2869⟩⟩,⟨⟨Z756,Z4202,Z756,Z756⟩,⟨Z1534,Z6088,Z1534,Z1534⟩,⟨(R u109 Z2322 109),Z7001,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3042 107),Z7620,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1009,(R (R Z5066 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u102 Z1776 102),(R (R Z6348 u64 64) u128 128),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u49 Z2529 49),Z7160,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3317,(R (R Z7839 u64 64) u128 128),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3326,(R (R Z7848 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u88 Z1022 88),(R (R Z5071 u14 14) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u107 Z1818 107),Z6372,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z190,Z3652,Z190,Z190⟩,⟨(R u88 Z1241 88),(R (R Z5189 u14 14) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1996,Z6728,Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R Z7325 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3873,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u27 Z1361 27),Z5645,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2202,Z6870,Z2202,Z2202⟩,⟨(R u88 Z2879 88),Z7453,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z773,Z4366,Z773,Z773⟩,⟨(R u93 Z1546 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2327 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3073 u64 64),Z7627,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3395,Z35,Z35⟩,⟨(R u93 Z1077 93),(R (R Z5095 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R (R Z6448 u64 64) u128 128),Z1860,Z1860⟩,⟨(R u113 Z2604 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3715,Z244,Z244⟩,⟨(R u93 Z1286 93),Z5245,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2055,(R Z6766 u16 16),Z2055,Z2055⟩,⟨Z2764,(R Z7360 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4122 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1422 27),Z5774,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u107 Z2233 107),Z6897,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2959,Z7480,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4696,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z6170 u16 16),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7052 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3105,(R (R Z7747 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1125 88),(R (R Z5148 u14 14) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1886,Z6578,Z1886,Z1886⟩,⟨Z2649,(R (R Z7264 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u23 Z308 23),Z3773,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1319,Z5388,Z1319,Z1319⟩,⟨Z2081,Z6788,Z2081,Z2081⟩,⟨(R u23 Z2796 23),(R Z7388 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4154 u14 14) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1462 u76 76) u91 91),(R Z5968 u16 16),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u43 Z2250 43),(R Z6930 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2984,(R (R Z7545 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z924,(R (R Z4767 u14 14) u78 78),Z924,Z924⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z6258 u16 16),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z7079,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3180 u64 64),Z7783,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3601,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1159 23),(R (R Z5173 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u102 Z1980 102),(R (R Z6688 u64 64) u128 128),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2671,(R Z7303 u16 16),Z2671,Z2671⟩⟩,⟨⟨(R Z351 u87 87),Z3829,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1342,Z5611,Z1342,Z1342⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6815,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,Z7414,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4180 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1509 93),Z6042,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2308 45),Z6963,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3002 43),Z7599,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4867,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6314,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),Z7134,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3232 u64 64),Z7819,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,(R (R Z5078 u14 14) u78 78),Z1029,Z1029⟩,⟨(R u107 Z1830 107),(R (R Z6398 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3660,Z194,Z194⟩,⟨(R u88 Z1245 88),Z5199,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2020,Z6735,Z2020,Z2020⟩,⟨(R u113 Z2720 113),(R Z7330 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3880,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u27 (R Z1381 u11 11) 27),Z5652,(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,⟨Z2206,Z6876,Z2206,Z2206⟩,⟨(R u49 Z2902 49),Z7459,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z811,Z4462,Z811,Z811⟩,⟨(R u93 Z1552 93),Z6112,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 Z2332 45),Z7023,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3077 u64 64),Z7688,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,(R (R Z5099 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1870,Z6534,Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z7200,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3722,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1307,Z5275,Z1307,Z1307⟩,⟨Z2059,(R Z6772 u16 16),Z2059,Z2059⟩,⟨(R u102 Z2772 102),(R Z7365 u16 16),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z455,(R (R Z4128 u14 14) u78 78),Z455,Z455⟩,⟨(R u12 Z1427 12),Z5781,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u107 Z2238 107),(R Z6917 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2965,(R (R Z7485 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4751 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1601 93),Z6218,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2435,(R Z7058 u16 16),Z2435,Z2435⟩,⟨(R u109 Z3137 109),(R (R Z7758 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1131,(R (R Z5153 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1890,Z6590,Z1890,Z1890⟩,⟨Z2653,(R (R Z7286 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R u23 Z320 23),Z3795,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1323,Z5440,Z1323,Z1323⟩,⟨Z2085,Z6793,Z2085,Z2085⟩,⟨Z2816,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4164 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1493 93),Z5992,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2270 107),Z6935,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2988,(R (R Z7556 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z931,Z4781,Z931,Z931⟩,⟨(R u88 Z1656 88),(R Z6274 u16 16),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2505 49),Z7090,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3189,Z7788,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨(R u23 Z1163 23),(R (R Z5177 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u102 Z1984 102),(R (R Z6700 u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2675,(R Z7307 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z357,Z3847,Z357,Z357⟩,⟨Z1347,Z5618,Z1347,Z1347⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6845,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,(R (R Z7422 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R (R Z4184 u14 14) u78 78),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u93 Z1515 93),Z6068,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2314 109),Z6968,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3016 43),Z7608,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z993,Z4891,Z993,Z993⟩,⟨(R Z1756 u38 38),Z6328,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2521 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3237,(R (R Z7829 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1033 88),(R (R Z5083 u14 14) u78 78),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1844,Z6420,Z1844,Z1844⟩,⟨(R u113 Z2558 113),(R Z7175 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R Z1249 u87 87) 88),Z5205,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z2032,Z6744,Z2032,Z2032⟩,⟨Z2734,(R Z7347 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z394,Z3884,Z394,Z394⟩,⟨Z1413,Z5757,Z1413,Z1413⟩,⟨(R u43 Z2222 43),(R (R Z6882 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4576,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R Z1571 u78 78),Z6134,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2358 109),Z7028,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3093,(R (R Z7704 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R (R Z5118 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1876,Z6554,Z1876,Z1876⟩,⟨Z2628,Z7238,Z2628,Z2628⟩⟩,⟨⟨Z276,Z3759,Z276,Z276⟩,⟨Z1311,Z5324,Z1311,Z1311⟩,⟨Z2069,(R Z6777 u16 16),Z2069,Z2069⟩,⟨(R u102 Z2776 102),(R Z7374 u16 16),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4138 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u12 Z1432 12),Z5788,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2242,(R Z6922 u16 16),Z2242,Z2242⟩,⟨Z2972,Z7522,Z2972,Z2972⟩⟩,⟨⟨Z904,(R (R Z4758 u14 14) u78 78),Z904,Z904⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z6234 u16 16),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7064 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3145 109),(R (R Z7767 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1135 88),(R (R Z5158 u14 14) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1930 109),(R (R Z6600 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2662,(R Z7293 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z333,Z3810,Z333,Z333⟩,⟨Z1327,Z5480,Z1327,Z1327⟩,⟨(R u102 Z2089 102),Z6802,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2827,Z7402,Z2827,Z2827⟩⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R Z4168 u14 14) u78 78),(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨(R u93 Z1498 93),Z6016,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2276 107),Z6940,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2992,(R (R Z7560 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z936,Z4795,Z936,Z936⟩,⟨Z1663,(R Z6284 u16 16),Z1663,Z1663⟩,⟨(R u113 Z2509 113),Z7101,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3204,(R (R Z7793 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3619,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1167 23),(R (R Z5181 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u102 Z1988 102),(R (R Z6712 u64 64) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2679,(R Z7314 u16 16),Z2679,Z2679⟩⟩,⟨⟨(R Z376 u24 24),Z3859,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1351,Z5622,Z1351,Z1351⟩,⟨Z2178,Z6850,Z2178,Z2178⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7443 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z751,Z4190,Z751,Z751⟩,⟨Z1519,Z6080,Z1519,Z1519⟩,⟨(R u109 Z2319 109),Z6997,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3031 107),(R (R Z7617 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1003,(R (R Z5060 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1771,Z6338,Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3261 u128 128),Z7835,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3378,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R (R Z5087 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1853,Z6434,Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R Z7183 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3707,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 Z1253 88),Z5219,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2047,Z6758,Z2047,Z2047⟩,⟨(R Z2757 u38 38),(R Z7353 u16 16),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u88 Z399 88),Z3998,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u27 Z1418 27),Z5769,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2228 107),Z6887,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2952,Z7475,Z2952,Z2952⟩⟩,⟨⟨(R Z828 u76 76),Z4616,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u27 Z1579 27),Z6154,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7035 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3101 u128 128),Z7736,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1115,(R (R Z5123 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1882,(R (R Z6566 u64 64) u128 128),Z1882,Z1882⟩,⟨Z2645,Z7248,Z2645,Z2645⟩⟩,⟨⟨(R u102 Z289 102),Z3763,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1315,Z5348,Z1315,Z1315⟩,⟨(R u102 Z2077 102),Z6783,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2782,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z505,(R (R Z4150 u14 14) u78 78),Z505,Z505⟩,⟨Z1454,Z5860,Z1454,Z1454⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6926 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2978,Z7528,Z2978,Z2978⟩⟩,⟨⟨Z908,(R (R Z4763 u14 14) u78 78),Z908,Z908⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z6244 u16 16),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨Z2483,Z7068,Z2483,Z2483⟩,⟨Z3158,Z7776,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,(R (R Z5162 u14 14) u78 78),Z1139,Z1139⟩,⟨(R u102 Z1973 102),(R (R Z6650 u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2666,(R Z7298 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R Z347 u87 87),Z3823,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1338,Z5494,Z1338,Z1338⟩,⟨Z2093,Z6811,Z2093,Z2093⟩,⟨(R Z2836 u87 87),Z7408,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4172 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1504 93),Z6032,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2300 45),Z6956,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2996,Z7579,Z2996,Z2996⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4828,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3208 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z183,Z3635,Z183,Z183⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z5185 u14 14) u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u102 Z1992 102),Z6718,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u49 Z2694 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z380,Z3863,Z380,Z380⟩,⟨Z1355,Z5635,Z1355,Z1355⟩,⟨Z2197,Z6858,Z2197,Z2197⟩,⟨(R u88 Z2870 88),Z7449,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z758,Z4262,Z758,Z758⟩,⟨Z1537,Z6090,Z1537,Z1537⟩,⟨(R u109 Z2323 109),Z7003,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3047 u91 91),(R (R Z7622 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u88 Z1016 88),(R (R Z5067 u14 14) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1781,Z6352,Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3319,(R (R Z7841 u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R (R Z7850 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u88 Z1026 88),(R (R Z5072 u14 14) u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u107 Z1819 107),Z6384,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z7167,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3654,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u88 Z1242 88),(R (R Z5190 u14 14) u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2006,(R (R Z6730 u64 64) u128 128),Z2006,Z2006⟩,⟨(R u113 Z2714 113),(R Z7326 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,⟨(R u27 Z1362 27),Z5647,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2203,(R (R Z6873 u64 64) u128 128),Z2203,Z2203⟩,⟨(R u88 Z2882 88),Z7455,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z774,Z4445,Z774,Z774⟩,⟨(R u93 Z1547 93),(R Z6106 u16 16),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2328 109),Z7016,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3074 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1091 u87 87),(R (R Z5096 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1862,Z6518,Z1862,Z1862⟩,⟨(R u113 Z2605 113),Z7191,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨(R u93 Z1287 93),Z5270,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2056,(R Z6768 u16 16),Z2056,Z2056⟩,⟨(R u102 Z2768 102),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4124 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 (R u12 Z1423 12) 27),Z5776,(R u27 (R u12 Z1423 12) 27),(R u27 (R u12 Z1423 12) 27)⟩,⟨(R u107 Z2234 107),Z6898,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2962,Z7481,Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4720,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z6172 u16 16),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7053 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3108 45),(R (R Z7753 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,(R (R Z5150 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1887,Z6580,Z1887,Z1887⟩,⟨Z2650,(R (R Z7271 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨Z309,Z3774,Z309,Z309⟩,⟨Z1320,Z5411,Z1320,Z1320⟩,⟨Z2082,Z6789,Z2082,Z2082⟩,⟨(R u23 Z2797 23),(R Z7390 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4155 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1463 u76 76) u91 91),Z5972,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2985,(R (R Z7551 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z927,Z4768,Z927,Z927⟩,⟨Z1652,(R Z6260 u16 16),Z1652,Z1652⟩,⟨(R u49 Z2491 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3181 u64 64),Z7784,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3602,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1160 23),(R (R Z5174 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u102 Z1981 102),Z6692,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2672,(R Z7304 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R Z352 u87 87),Z3830,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1343,Z5612,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,Z7417,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4181 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1510 93),Z6044,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2309 45),Z6965,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),Z7600,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z989,Z4886,Z989,Z989⟩,⟨Z1731,Z6316,Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3234 u64 64),Z7821,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,(R (R Z5079 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1837,(R (R Z6400 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1246 88),Z5201,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2021,Z6741,Z2021,Z2021⟩,⟨(R u113 Z2725 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3881,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u27 (R Z1383 u11 11) 27),Z5754,(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,⟨(R u43 Z2211 43),(R (R Z6877 u64 64) u128 128),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u113 Z2924 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z812,Z4464,Z812,Z812⟩,⟨(R u93 Z1554 93),Z6116,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2335 45),Z7024,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3078 u64 64),Z7695,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,(R (R Z5100 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1873,Z6536,Z1873,Z1873⟩,⟨(R u113 Z2616 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3724,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1308,Z5276,Z1308,Z1308⟩,⟨Z2066,(R Z6773 u16 16),Z2066,Z2066⟩,⟨Z2773,(R Z7366 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z459,(R (R Z4130 u14 14) u78 78),Z459,Z459⟩,⟨Z1428,Z5785,Z1428,Z1428⟩,⟨(R u107 Z2239 107),(R Z6918 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2968,(R (R Z7487 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4752 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1602 93),(R (R Z6229 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2456 u64 64),(R Z7059 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3139 109),(R (R Z7762 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z88,Z3517,Z88,Z88⟩,⟨(R u88 Z1132 88),(R (R Z5154 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6592,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2654,(R (R Z7289 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨Z328,Z3799,Z328,Z328⟩,⟨Z1324,Z5441,Z1324,Z1324⟩,⟨(R u102 Z2086 102),Z6796,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2818,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4165 u14 14) u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1494 93),Z5994,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2271 107),Z6936,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2989,Z7557,Z2989,Z2989⟩⟩,⟨⟨Z932,Z4782,Z932,Z932⟩,⟨Z1657,(R Z6276 u16 16),Z1657,Z1657⟩,⟨(R u113 Z2506 113),Z7091,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3193,(R (R Z7790 u64 64) u128 128),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3616,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u23 Z1164 23),(R (R Z5178 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u102 Z1985 102),(R (R Z6706 u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2676,(R Z7309 u16 16),Z2676,Z2676⟩⟩,⟨⟨Z360,Z3848,Z360,Z360⟩,⟨Z1348,Z5619,Z1348,Z1348⟩,⟨Z2155,Z6846,Z2155,Z2155⟩,⟨(R Z2861 u64 64),Z7434,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R (R Z4185 u14 14) u78 78),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R u93 Z1516 93),Z6072,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2315 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7611 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z997,Z4901,Z997,Z997⟩,⟨(R u102 Z1768 102),Z6332,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2522,Z7149,Z2522,Z2522⟩,⟨Z3252,(R (R Z7831 u64 64) u128 128),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1034 88),(R (R Z5084 u14 14) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1847,Z6426,Z1847,Z1847⟩,⟨Z2574,(R Z7177 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z225 65),Z3688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R Z1250 u87 87) 88),Z5207,(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2043,Z6745,Z2043,Z2043⟩,⟨Z2736,(R Z7348 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u88 Z395 88),Z3885,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u27 Z1414 27),Z5759,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 (R Z2225 u11 11) 43),(R (R Z6883 u64 64) u128 128),(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨Z2942,Z7468,Z2942,Z2942⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4584,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1572,Z6140,Z1572,Z1572⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7030 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3098,(R (R Z7722 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R (R Z5120 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1877,Z6556,Z1877,Z1877⟩,⟨Z2635,Z7239,Z2635,Z2635⟩⟩,⟨⟨(R u102 Z277 102),Z3760,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1312,Z5342,Z1312,Z1312⟩,⟨(R Z2071 u38 38),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨(R u102 Z2777 102),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4139 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1433 12),Z5814,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u43 Z2243 43),(R Z6923 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2973,Z7523,Z2973,Z2973⟩⟩,⟨⟨Z905,(R (R Z4759 u14 14) u78 78),Z905,Z905⟩,⟨Z1625,(R Z6236 u16 16),Z1625,Z1625⟩,⟨Z2476,(R Z7065 u16 16),Z2476,Z2476⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7768 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1136 88),(R (R Z5159 u14 14) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1931 109),Z6620,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2663,(R Z7294 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z335,Z3813,Z335,Z335⟩,⟨Z1335,Z5490,Z1335,Z1335⟩,⟨(R u102 Z2090 102),Z6803,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2830,Z7405,Z2830,Z2830⟩⟩,⟨⟨(R u12 (R Z589 u11 11) 12),(R (R Z4169 u14 14) u78 78),(R u12 (R Z589 u11 11) 12),(R u12 (R Z589 u11 11) 12)⟩,⟨(R u93 Z1500 93),Z6020,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R Z2294 u76 76),Z6942,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2993,Z7561,Z2993,Z2993⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z4798,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u88 Z1665 88),(R Z6286 u16 16),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2510 113),Z7102,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3205 u128 128),(R (R Z7795 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z164,Z3620,Z164,Z164⟩,⟨(R u23 Z1168 23),(R (R Z5182 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u102 Z1989 102),(R Z6715 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2680,(R Z7315 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3860,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1352,Z5623,Z1352,Z1352⟩,⟨Z2179,Z6851,Z2179,Z2179⟩,⟨(R (R Z2866 u24 24) u64 64),Z7444,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z752,Z4192,Z752,Z752⟩,⟨Z1530,Z6084,Z1530,Z1530⟩,⟨(R u109 Z2320 109),Z6999,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3033 107),Z7618,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1004,(R (R Z5063 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u102 Z1774 102),Z6340,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2526 49),Z7158,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3262 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1045 23),(R (R Z5089 u14 14) u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1856,Z6436,Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R Z7184 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5221,Z1254,Z1254⟩,⟨Z2048,(R (R Z6763 u64 64) u128 128),Z2048,Z2048⟩,⟨(R Z2759 u38 38),(R Z7356 u16 16),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z401,Z4012,Z401,Z401⟩,⟨(R u27 (R u12 Z1419 12) 27),Z5770,(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u107 Z2229 107),Z6888,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2953,Z7476,Z2953,Z2953⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4684,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u23 Z1580 23),Z6156,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3102,Z7737,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1122 88),(R (R Z5124 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1883,(R (R Z6568 u64 64) u128 128),Z1883,Z1883⟩,⟨Z2646,Z7255,Z2646,Z2646⟩⟩,⟨⟨(R u102 Z292 102),Z3764,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1316,Z5349,Z1316,Z1316⟩,⟨(R u102 Z2078 102),Z6784,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2787,(R Z7384 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4151 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1457,Z5956,Z1457,Z1457⟩,⟨(R u43 Z2247 43),(R Z6927 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2979,(R (R Z7530 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z920,(R (R Z4764 u14 14) u78 78),Z920,Z920⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6250 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2484 u128 128),Z7073,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3176,Z7777,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R (R Z5163 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u102 Z1975 102),Z6676,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2667,(R Z7300 u16 16),Z2667,Z2667⟩⟩,⟨⟨Z348,Z3826,Z348,Z348⟩,⟨Z1339,Z5503,Z1339,Z1339⟩,⟨Z2094,Z6812,Z2094,Z2094⟩,⟨(R Z2837 u87 87),(R (R Z7410 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4174 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1505 93),Z6034,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2301 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2997,(R (R Z7587 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4835,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6296,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2514 113),Z7122,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3209,(R (R Z7811 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z186,Z3637,Z186,Z186⟩,⟨(R u88 Z1238 88),(R (R Z5186 u14 14) u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u102 Z1993 102),Z6725,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2705,(R Z7321 u16 16),Z2705,Z2705⟩⟩,⟨⟨Z381,Z3864,Z381,Z381⟩,⟨Z1356,Z5636,Z1356,Z1356⟩,⟨Z2199,Z6865,Z2199,Z2199⟩,⟨Z2872,Z7450,Z2872,Z2872⟩⟩,⟨⟨Z761,Z4310,Z761,Z761⟩,⟨(R (R Z1540 u14 14) u29 29),Z6092,(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨(R u109 Z2324 109),Z7005,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3052,Z7623,Z3052,Z3052⟩⟩,⟨⟨Z1017,(R (R Z5068 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1784,Z6364,Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z7163,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3321,(R (R Z7842 u64 64) u128 128),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R (R Z7851 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u88 Z1027 88),(R (R Z5073 u14 14) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u107 Z1827 107),Z6386,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3656,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u88 Z1243 88),(R (R Z5191 u14 14) u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2017,(R Z6732 u16 16),Z2017,Z2017⟩,⟨(R u113 Z2718 113),(R Z7327 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u88 Z387 88),Z3875,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u27 Z1365 27),Z5650,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2204,Z6874,Z2204,Z2204⟩,⟨(R u88 Z2885 88),Z7456,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z775,Z4448,Z775,Z775⟩,⟨(R u93 Z1549 93),(R Z6108 u16 16),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨Z2329,(R (R Z7021 u64 64) u128 128),Z2329,Z2329⟩,⟨(R Z3075 u64 64),(R (R Z7631 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z5097 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1863,(R (R Z6530 u64 64) u128 128),Z1863,Z1863⟩,⟨(R u113 Z2612 113),Z7192,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3719,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1299 93),Z5271,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2057,(R Z6769 u16 16),Z2057,Z2057⟩,⟨(R u102 Z2770 102),(R Z7363 u16 16),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4125 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1425 12),Z5777,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u107 Z2235 107),(R Z6901 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2963,(R (R Z7482 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4724,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u27 Z1591 27),Z6174,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7054 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3113 45),Z7755,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R (R Z5151 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1888,Z6586,Z1888,Z1888⟩,⟨Z2651,Z7279,Z2651,Z2651⟩⟩,⟨⟨(R u23 Z310 23),Z3793,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1321,Z5414,Z1321,Z1321⟩,⟨Z2083,Z6790,Z2083,Z2083⟩,⟨(R u23 Z2807 23),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4156 u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1464 u76 76) u91 91),Z5976,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6932,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2986,Z7552,Z2986,Z2986⟩⟩,⟨⟨Z928,Z4774,Z928,Z928⟩,⟨(R u88 Z1653 88),(R Z6264 u16 16),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2492 49),Z7082,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3182 u64 64),(R (R Z7786 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1161 23),(R (R Z5175 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u102 Z1982 102),Z6694,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2673,(R Z7305 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z353,Z3831,Z353,Z353⟩,⟨Z1344,Z5614,Z1344,Z1344⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6843,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2843,Z7418,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4182 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1513 93),Z6048,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2310 45),Z6966,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3007 43),Z7601,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z991,Z4887,Z991,Z991⟩,⟨(R Z1754 u38 38),Z6320,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2519 113),Z7139,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3235 u64 64),(R (R Z7822 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,(R (R Z5081 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1840,Z6412,Z1840,Z1840⟩,⟨(R u113 Z2556 113),(R Z7173 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1247 88),Z5203,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2022,Z6742,Z2022,Z2022⟩,⟨(R u113 Z2726 113),(R Z7343 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z392,Z3882,Z392,Z392⟩,⟨(R u27 (R Z1384 u11 11) 27),Z5755,(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u43 Z2212 43),Z6878,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),Z7463,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z813,Z4466,Z813,Z813⟩,⟨Z1556,Z6120,Z1556,Z1556⟩,⟨(R u109 Z2356 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3087,(R (R Z7696 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R (R Z5101 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1874,Z6540,Z1874,Z1874⟩,⟨(R u113 Z2617 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3756,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1309,Z5295,Z1309,Z1309⟩,⟨Z2067,(R Z6774 u16 16),Z2067,Z2067⟩,⟨(R u102 Z2774 102),(R Z7368 u16 16),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4132 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u12 Z1429 12),Z5786,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u107 Z2240 107),(R Z6919 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2970,(R (R Z7488 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z883,(R (R Z4753 u14 14) u78 78),Z883,Z883⟩,⟨Z1608,(R (R Z6230 u64 64) u128 128),Z1608,Z1608⟩,⟨(R Z2457 u16 16),(R Z7061 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7764,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1133 88),(R (R Z5155 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6594,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2659,(R (R Z7291 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z330,Z3800,Z330,Z330⟩,⟨Z1325,Z5477,Z1325,Z1325⟩,⟨(R u102 Z2087 102),Z6797,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2819,Z7398,Z2819,Z2819⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4166 u14 14) u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1495 93),Z6012,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2273 107),Z6937,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2990,Z7558,Z2990,Z2990⟩⟩,⟨⟨Z933,Z4783,Z933,Z933⟩,⟨(R u88 Z1659 88),(R Z6278 u16 16),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2507 113),Z7092,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3202,Z7791,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3617,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u23 Z1165 23),(R (R Z5179 u14 14) u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u102 Z1986 102),(R (R Z6708 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2677,(R Z7310 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z366,Z3854,Z366,Z366⟩,⟨Z1349,Z5620,Z1349,Z1349⟩,⟨Z2175,(R (R Z6847 u64 64) u128 128),Z2175,Z2175⟩,⟨(R (R Z2862 u24 24) u64 64),Z7435,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R (R Z4186 u14 14) u78 78),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u93 Z1517 93),Z6074,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2316 109),Z6983,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 (R u27 Z3019 27) 43),Z7612,(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨Z998,(R (R Z5057 u14 14) u78 78),Z998,Z998⟩,⟨(R u102 Z1769 102),Z6334,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2523 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3258 u128 128),Z7833,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3373,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1035,(R (R Z5085 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1849,Z6428,Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z7178 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R Z1251 u87 87) 88),Z5213,(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2044,(R (R Z6747 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2745,(R Z7351 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u88 Z396 88),Z3886,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u27 (R u12 Z1416 12) 27),Z5760,(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨(R u107 Z2226 107),(R Z6885 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,Z7469,Z2946,Z2946⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4588,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z6148,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u109 Z2361 109),Z7031,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3099 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R (R Z5121 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1879,Z6560,Z1879,Z1879⟩,⟨Z2639,Z7246,Z2639,Z2639⟩⟩,⟨⟨(R u102 Z283 102),Z3761,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1313,Z5343,Z1313,Z1313⟩,⟨(R Z2072 u38 38),Z6779,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u102 Z2779 102),(R Z7378 u16 16),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4140 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1450,Z5852,Z1450,Z1450⟩,⟨(R u43 Z2244 43),(R Z6924 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2975,Z7526,Z2975,Z2975⟩⟩,⟨⟨Z906,(R (R Z4761 u14 14) u78 78),Z906,Z906⟩,⟨Z1626,(R Z6238 u16 16),Z1626,Z1626⟩,⟨Z2479,(R Z7066 u16 16),Z2479,Z2479⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7772,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3559,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1137 88),(R (R Z5160 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u102 Z1970 102),(R (R Z6628 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2664,(R Z7296 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z341,Z3816,Z341,Z341⟩,⟨Z1336,Z5491,Z1336,Z1336⟩,⟨(R u102 Z2091 102),(R (R Z6805 u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2834,Z7406,Z2834,Z2834⟩⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R Z4170 u14 14) u78 78),(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨(R u93 Z1501 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2297 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2994,(R (R Z7563 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z4810,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R u88 Z1668 88),(R Z6288 u16 16),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2511 113),Z7103,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3206 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z174,Z3632,Z174,Z174⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z5183 u14 14) u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R u102 Z1990 102),Z6716,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u49 Z2682 49),(R Z7316 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3861,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1353,Z5633,Z1353,Z1353⟩,⟨Z2195,Z6852,Z2195,Z2195⟩,⟨Z2867,Z7447,Z2867,Z2867⟩⟩,⟨⟨Z755,Z4196,Z755,Z755⟩,⟨Z1532,Z6086,Z1532,Z1532⟩,⟨(R u109 Z2321 109),(R (R Z7000 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3037 107),Z7619,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1005,(R (R Z5064 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u102 Z1775 102),(R (R Z6346 u64 64) u128 128),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2528 49),Z7159,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3263,Z7837,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3392,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1067 u29 29),(R (R Z5092 u14 14) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1858,Z6440,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z7185 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3712,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u27 Z1270 27),Z5240,(R u27 Z1270 27),(R u27 Z1270 27)⟩,⟨Z2049,(R Z6764 u16 16),Z2049,Z2049⟩,⟨Z2762,(R Z7357 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z406,Z4036,Z406,Z406⟩,⟨(R u27 Z1420 27),Z5772,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2230 107),Z6892,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2957,(R (R Z7478 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4688,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1581 23),Z6160,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7037 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3103 u128 128),Z7739,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1123 88),(R (R Z5125 u14 14) u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1884,Z6572,Z1884,Z1884⟩,⟨Z2647,(R (R Z7256 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R Z294 u78 78),Z3765,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1317,Z5379,Z1317,Z1317⟩,⟨(R u102 Z2079 102),Z6785,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u23 Z2791 23),(R Z7385 u16 16),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4152 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5960,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u43 Z2248 43),(R Z6928 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2982,Z7534,Z2982,Z2982⟩⟩,⟨⟨Z922,(R (R Z4765 u14 14) u78 78),Z922,Z922⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z6252 u16 16),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R Z2485 u128 128),Z7077,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3178,(R (R Z7781 u64 64) u128 128),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R (R Z5164 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u102 Z1976 102),Z6680,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2669,(R Z7301 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R Z349 u87 87),Z3827,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1340,Z5505,Z1340,Z1340⟩,⟨Z2095,Z6813,Z2095,Z2095⟩,⟨(R Z2838 u87 87),Z7412,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4176 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1506 93),(R Z6038 u16 16),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2306 45),Z6960,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2998,(R (R Z7596 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R Z985 u87 87),Z4836,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6298,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),Z7125,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3210 u128 128),(R (R Z7814 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3639,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u88 Z1239 88),(R (R Z5187 u14 14) u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u102 Z1994 102),Z6726,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2708 113),(R Z7322 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3866,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1358,Z5639,Z1358,Z1358⟩,⟨Z2200,(R (R Z6868 u64 64) u128 128),Z2200,Z2200⟩,⟨(R u88 Z2873 88),Z7451,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z764,Z4334,Z764,Z764⟩,⟨(R Z1541 u29 29),Z6094,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u109 Z2325 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3061,Z7624,Z3061,Z3061⟩⟩,⟨⟨(R u88 Z1020 88),(R (R Z5069 u14 14) u78 78),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u43 Z1789 43),Z6366,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z7164,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3324,(R (R Z7845 u64 64) u128 128),Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37835 ok37835)
