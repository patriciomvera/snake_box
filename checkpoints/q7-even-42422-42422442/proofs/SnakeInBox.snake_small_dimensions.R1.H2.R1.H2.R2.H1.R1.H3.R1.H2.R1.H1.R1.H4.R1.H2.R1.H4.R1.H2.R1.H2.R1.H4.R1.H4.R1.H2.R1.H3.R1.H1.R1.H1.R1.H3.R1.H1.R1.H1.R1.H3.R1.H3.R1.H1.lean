import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s16188 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 116011631214660) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3288686631) (lf 127557308317776) (lf 3288686631) (lf 3288686631)) (lf 1826967) (lf 3227907)) (node (node (lf 1171471) (lf 14161526846) (lf 1171471) (lf 1171471)) (lf 134702322458773) (lf 1013431976714698912) (lf 3490145)) (node (node (lf 10330573028832560988180) (lf 855777397084504106) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 4362543153) (lf 7449960523) (lf 9371765731446508404766)) (node (node (lf 1384489) (lf 1071947981517602854) (lf 1384489) (lf 1384489)) (lf 131405666967695) (lf 16443662515) (lf 136351656640566))) (node (node (node (lf 11074183301) (lf 116008006647822) (lf 11074183301) (lf 11074183301)) (lf 1450033) (lf 14564368585) (lf 3359007)) (node (node (lf 3288457225) (lf 792721504474628104) (lf 3288457225) (lf 3288457225)) (lf 135802505322663) (lf 15638241477) (lf 3424633)) (node (node (lf 19059130388) (lf 13154484292) (lf 19059130388) (lf 19059130388)) (lf 1026937276696404100) (lf 1080994218402152620) (lf 123155906297886)) (node (node (lf 57728186064937) (lf 134151156957240) (lf 57728186064937) (lf 57728186064937)) (lf 7583965257) (lf 1103514964915290292) (lf 1687630))) (node (node (node (lf 1122313) (lf 14966620196) (lf 1122313) (lf 1122313)) (lf 132504104607917) (lf 1810635) (lf 3359031)) (node (node (lf 3556974613) (lf 104462731952136) (lf 3556974613) (lf 3556974613)) (lf 31339638497305) (lf 16577847527) (lf 92369177608216)) (node (node (lf 123705863954585) (lf 8707601871202370748430) (lf 123705863954585) (lf 123705863954585)) (lf 99135754527527676485861384) (lf 140203907735783) (lf 7822284270745919422504)) (node (node (lf 8560081976655523119240) (lf 93469494558756) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 131956429430984) (lf 16577781943) (lf 8855365006862502707272))) (node (node (node (lf 1138699) (lf 950357389721616432) (lf 1138699) (lf 1138699)) (lf 3557187621) (lf 1040479) (lf 3359055)) (node (node (lf 2080563207) (lf 9933258772) (lf 2080563207) (lf 2080563207)) (lf 69823350956063) (lf 136904835915945) (lf 7822284261949826400280)) (node (node (lf 1026915284316102788) (lf 792714902036152340) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1663051) (lf 13577312605488242360368) (lf 9150485875051465343020)) (node (node (lf 7315234853) (lf 8707655929791062081578) (lf 7315234853) (lf 7315234853)) (lf 729159) (lf 17114816755) (lf 950367282642059272)))) (node (node (node (node (lf 1138823) (lf 129756533194860) (lf 1138823) (lf 1138823)) (node (lf 7449485351) (lf 130857722298476) (lf 7449485351) (lf 7449485351)) (lf 9076798002143725928598) (lf 3375377)) (node (node (lf 5301854223) (lf 15571083368) (lf 5301854223) (lf 5301854223)) (lf 134152566636692) (lf 1925349) (lf 3260771)) (node (node (lf 88520954929289) (lf 96766418944048) (lf 88520954929289) (lf 88520954929289)) (lf 12953567392) (lf 15906726059) (lf 123155906297886)) (node (node (lf 31339370061863) (lf 11409817642) (lf 31339370061863) (lf 31339370061863)) (lf 8191291231262545068174) (lf 2007157) (lf 113261912113206))) (node (node (node (lf 2617319431) (lf 1044951121556996110) (lf 2617319431) (lf 2617319431)) (lf 401449) (lf 16711950553) (lf 3490079)) (node (node (lf 149536802717704) (lf 90169080578056) (lf 149536802717704) (lf 149536802717704)) (lf 1107986125593821334) (lf 15906676901) (lf 3416479)) (node (node (lf 10551960982613777399822) (lf 13959790672) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 6912811079) (lf 1957999) (lf 94569274638376)) (node (node (lf 97318121824421) (lf 1098992669026058320) (lf 97318121824421) (lf 97318121824421)) (lf 925777) (lf 8121147447) (lf 136354475212896))) (node (node (node (lf 40134926082057) (lf 116009617260582) (lf 40134926082057) (lf 40134926082057)) (lf 131954281685160) (lf 2056415) (lf 3350935)) (node (node (lf 99516071190675) (lf 87970460827662) (lf 99516071190675) (lf 99516071190675)) (lf 66524816023577) (lf 15503777959) (lf 98966247473176)) (node (node (lf 123158188531870) (lf 96766553096206) (lf 123158188531870) (lf 123158188531870)) (lf 128106595147913) (lf 1144046262788374758) (lf 9150485872852442087464)) (node (node (lf 1342130966025822218) (lf 96768029491236) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 1990867) (lf 13872496543863466033208) (lf 136353669906516))) (node (node (node (lf 11476770955) (lf 950367285326413872) (lf 11476770955) (lf 11476770955)) (lf 3825639461) (lf 2089183) (lf 3391829)) (node (node (lf 10268893319) (lf 1310860) (lf 10268893319) (lf 10268893319)) (lf 8523341855) (lf 128108474212521) (lf 139648178307096)) (node (node (lf 3691323431) (lf 1098959680723943444) (lf 3691323431) (lf 3691323431)) (lf 7315480645) (lf 132507192074449) (lf 113261777895476)) (node (node (lf 95119232770189) (lf 134151828045866) (lf 95119232770189) (lf 95119232770189)) (lf 974919) (lf 14093884496544902398014) (lf 14966390792)))) (node (node (node (node (lf 4630683653) (lf 1826956) (lf 4630683653) (lf 4630683653)) (lf 7449436199) (lf 5973385241) (lf 3522833)) (node (node (lf 113810124955787) (lf 87970326577160) (lf 113810124955787) (lf 113810124955787)) (lf 34638441930791) (lf 1990891) (lf 3375473)) (node (node (lf 972861642219094152) (lf 1071953477733564464) (lf 972861642219094152) (lf 972861642219094152)) (lf 1613893) (lf 16846250155) (lf 8855301933377975222302)) (node (node (lf 57728185999399) (lf 1071953479075741744) (lf 57728185999399) (lf 57728185999399)) (lf 1712209) (lf 136905641320629) (lf 116561118134336))) (node (node (node (lf 11208302727) (lf 14161133582) (lf 11208302727) (lf 11208302727)) (lf 925745) (lf 16711884953) (lf 3162411)) (node (node (lf 1543675923) (lf 91268592222216) (lf 1543675923) (lf 1543675923)) (lf 66524279136309) (lf 7449944167) (lf 3441023)) (node (node (lf 105014166282391) (lf 15973056622) (lf 105014166282391) (lf 105014166282391)) (lf 13893165191) (lf 8523751535) (lf 100066832859176)) (node (node (lf 128104984289447) (lf 15973220462) (lf 128104984289447) (lf 128104984289447)) (lf 7584096337) (lf 16712130803) (lf 2080894))) (node (node (node (lf 92919001325701) (lf 14966636582) (lf 92919001325701) (lf 92919001325701)) (lf 100617462112403) (lf 1728667) (lf 3473729)) (node (node (lf 954846693886673028) (lf 792711609138413582) (lf 954846693886673028) (lf 954846693886673028)) (lf 434221) (lf 66528037642313) (lf 105563317338136)) (node (node (lf 99517413531813) (lf 87970862792724) (lf 99517413531813) (lf 99517413531813)) (lf 128107668971721) (lf 1144045712696983758) (lf 8855446054063609479208)) (node (node (lf 128654404575370) (lf 11006312484) (lf 128654404575370) (lf 128654404575370)) (lf 64327135043605) (lf 1121531563521933528) (lf 116010288668720))) (node (node (node (lf 11476885643) (lf 1071979318672736304) (lf 11476885643) (lf 11476885643)) (lf 64325255864341) (lf 1585320401457315920) (lf 3424599)) (node (node (lf 10671546503) (lf 11007000612) (lf 10671546503) (lf 10671546503)) (lf 140200551833759) (lf 136904835670185) (lf 8264898036627138740254)) (node (node (lf 100616656707719) (lf 90170691354660) (lf 100616656707719) (lf 100616656707719)) (lf 100949364644900102929465414) (lf 132507057856689) (lf 105565196386356)) (node (node (lf 130304007577765) (lf 11811618864) (lf 130304007577765) (lf 130304007577765)) (lf 1777875) (lf 140204578889967) (lf 14161281164)))) (node (node (node (node (lf 13221568645) (lf 1004393985898496014) (lf 13221568645) (lf 13221568645)) (lf 7449600039) (lf 8120901705) (lf 3522841)) (node (node (lf 113259295359110) (lf 9396355080) (lf 113259295359110) (lf 113259295359110)) (lf 105015642841255) (lf 7315693637) (lf 3178869)) (node (node (lf 253979) (lf 1062953975060201534) (lf 253979) (lf 253979)) (lf 117111478853765) (lf 132507057873069) (lf 8855364983772758523934)) (node (node (lf 57727649128485) (lf 1098976176351641650) (lf 57727649128485) (lf 57727649128485)) (lf 5436465225) (lf 134705544077493) (lf 123158724870216))) (node (node (node (lf 13355835527) (lf 122606956314666) (lf 13355835527) (lf 13355835527)) (lf 7583703081) (lf 614427) (lf 3162419)) (node (node (lf 12013707411) (lf 8560081958509419560968) (lf 12013707411) (lf 12013707411)) (lf 31339772715033) (lf 16040927463) (lf 6198817661073102192664)) (node (node (lf 8191210140627843104918) (lf 936836692953399310) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 57729259970569) (lf 8523735143) (lf 131952670539816)) (node (node (lf 128104447385737) (lf 8560036937906308562980) (lf 128104447385737) (lf 128104447385737)) (lf 132506252353737) (lf 17114783987) (lf 8855392024062220468288))) (node (node (node (lf 900812293645844612) (lf 1044957720505810986) (lf 900812293645844612) (lf 900812293645844612)) (lf 133052988022930) (lf 9224371956932425629850) (lf 3227973)) (node (node (lf 1237015) (lf 1071934786035892238) (lf 1237015) (lf 1237015)) (lf 35738356211743) (lf 108807456308923179341512744) (lf 131951596797976)) (node (node (lf 99517413499013) (lf 9002749779680795328532) (lf 99517413499013) (lf 99517413499013)) (lf 8560226109437932765320) (lf 62129856913457) (lf 139649252048936)) (node (node (lf 3020251173) (lf 96768163708966) (lf 3020251173) (lf 3020251173)) (lf 9003002018649834406084) (lf 136905708339416) (lf 950340894362599432))) (node (node (node (lf 9463480452) (lf 116012436029496) (lf 9463480452) (lf 9463480452)) (lf 64324987297813) (lf 123709622460577) (lf 3375457)) (node (node (lf 31337759301641) (lf 1044926382411153446) (lf 31337759301641) (lf 31337759301641)) (lf 1144019871287656606) (lf 9150634525732254580904) (lf 98966650126366)) (node (node (lf 126456052383911) (lf 765703206855852070) (lf 126456052383911) (lf 126456052383911)) (lf 100949364644899552838074382) (lf 1085497268139327664) (lf 123157382692916)) (node (node (lf 8707655931444491223180) (lf 130853695766576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1728711) (lf 1148555360443547838) (lf 122607358804016))))) (node (node (node (node (node (lf 1106053) (lf 116012436521040) (lf 1106053) (lf 1106053)) (node (lf 3288686607) (lf 129757942218856) (lf 3288686607) (lf 3288686607)) (lf 2023623) (lf 3285391)) (node (node (lf 122891) (lf 14966833214) (lf 122891) (lf 122891)) (lf 99517749035156) (lf 1013431976446263456) (lf 3514795)) (node (node (lf 10330573028832560988168) (lf 936842190377320490) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1441187619047669808) (lf 16040960235) (lf 105563719991326)) (node (node (lf 26940786663461) (lf 11141382182) (lf 26940786663461) (lf 26940786663461)) (lf 131405532717255) (lf 16577880243) (lf 1490998))) (node (node (node (lf 13221666949) (lf 122605076414478) (lf 13221666949) (lf 13221666949)) (lf 3288703017) (lf 16711885013) (lf 3408159)) (node (node (lf 5435940873) (lf 87970057486344) (lf 5435940873) (lf 5435940873)) (lf 855784546461073558) (lf 15638241445) (lf 3449251)) (node (node (lf 1302559) (lf 1044949472155336784) (lf 1302559) (lf 1302559)) (lf 125358554259588) (lf 131957302050988) (lf 131951999451166)) (node (node (lf 57727649128457) (lf 1310776) (lf 57727649128457) (lf 57727649128457)) (lf 663625) (lf 1117027413064843444) (lf 123159530176596))) (node (node (node (lf 2751668233) (lf 1004396186532397094) (lf 2751668233) (lf 2751668233)) (lf 132504104607913) (lf 2056413) (lf 3424567)) (node (node (lf 5704458261) (lf 7674728314962298044424) (lf 5704458261) (lf 5704458261)) (lf 66524279119897) (lf 16040911047) (lf 7084306412609045069848)) (node (node (lf 123708011454623) (lf 90169483231246) (lf 123708011454623) (lf 123708011454623)) (lf 128106595147973) (lf 140203907735759) (lf 8265006128515753967656)) (node (node (lf 1044928033423917192) (lf 792723698129174564) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1728595) (lf 9372063017957968363702) (lf 131954818023496))) (node (node (node (lf 2885804043) (lf 116010288349232) (lf 2885804043) (lf 2885804043)) (lf 3557187605) (lf 778271) (lf 3457359)) (node (node (lf 3691241495) (lf 96767761809456) (lf 3691241495) (lf 3691241495)) (lf 4228309023) (lf 136905372803301) (lf 113259898847256)) (node (node (lf 1026919682362613892) (lf 7674638249566820237332) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 647243) (lf 132507192107241) (lf 100067638165556)) (node (node (lf 97318390292645) (lf 96768432144426) (lf 97318390292645) (lf 97318390292645)) (lf 974937) (lf 17114816747) (lf 1071979315988381704)))) (node (node (node (node (lf 1204359) (lf 130856850129006) (lf 1204359) (lf 1204359)) (lf 7449485327) (lf 6510288981) (lf 3408145)) (node (node (lf 647183) (lf 1071986468652433516) (lf 647183) (lf 647183)) (lf 1499191) (lf 1990885) (lf 3309923)) (node (node (lf 720660063086346376) (lf 882802293383659568) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115624206496) (lf 16846282987) (lf 1294366)) (node (node (lf 26940786663433) (lf 801737501433020464) (lf 26940786663433) (lf 26940786663433)) (lf 8781650092566125297806) (lf 66528305913909) (lf 136351656640566))) (node (node (node (lf 1543626759) (lf 1044957718626762766) (lf 1543626759) (lf 1543626759)) (lf 7583703081) (lf 15101272217) (lf 3522847)) (node (node (lf 149538950479886) (lf 6494001586253917896712) (lf 149538950479886) (lf 149538950479886)) (lf 1107989974220062870) (lf 16443547845) (lf 3359103)) (node (node (lf 10551960982613777367054) (lf 15570403432) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 13893181639) (lf 7584211051) (lf 98967321215016)) (node (node (lf 92919941079177) (lf 13959954512) (lf 92919941079177) (lf 92919941079177)) (lf 62128917192777) (lf 8523800691) (lf 1835104))) (node (node (node (lf 92919001325703) (lf 950367284655325222) (lf 92919001325703) (lf 92919001325703)) (lf 1466419) (lf 1826971) (lf 3375425)) (node (node (lf 99516071190661) (lf 738668413609869326) (lf 99516071190661) (lf 99516071190661)) (lf 66524279021593) (lf 9076870068535266164902) (lf 7084360455804573614104)) (node (node (lf 1008911880453079192) (lf 9529917454) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 128107132035269) (lf 1080995317913796814) (lf 9371846801737359360040)) (node (node (lf 11544125578) (lf 97867541135396) (lf 11544125578) (lf 11544125578)) (lf 1728659) (lf 13872496543862660726840) (lf 139653010145376))) (node (node (node (lf 13624254603) (lf 1044957720908464176) (lf 13624254603) (lf 13624254603)) (lf 3825639445) (lf 1826975) (lf 3424597)) (node (node (lf 12282175639) (lf 765702106002047012) (lf 12282175639) (lf 12282175639)) (lf 106115691372703) (lf 136905372803273) (lf 92369580261406)) (node (node (lf 6912548903) (lf 9932570644) (lf 6912548903) (lf 6912548903)) (lf 7315529797) (lf 132507192074417) (lf 131953475846196)) (node (node (lf 130303739125925) (lf 801737494453698608) (lf 130303739125925) (lf 130303739125925)) (lf 581655) (lf 14093884496544365527102) (lf 116008007335950)))) (node (node (node (node (lf 9463472261) (lf 950340894765252622) (lf 9463472261) (lf 9463472261)) (lf 4228210703) (lf 6510288969) (lf 3375385)) (node (node (lf 113810124955783) (lf 747674513084563464) (lf 113810124955783) (lf 113810124955783)) (lf 93696104730989123407855638) (lf 133056612319460) (lf 3441009)) (node (node (lf 972865490711134344) (lf 1098975075497836592) (lf 972865490711134344) (lf 972865490711134344)) (lf 5704851525) (lf 15772246187) (lf 9150449838557864919070)) (node (node (lf 57727112241161) (lf 1098975076840013872) (lf 57727112241161) (lf 57727112241161)) (lf 6510223439) (lf 136905641205973) (lf 131954281152576))) (node (node (node (lf 13355786375) (lf 14966439950) (lf 13355786375) (lf 13355786375)) (lf 3288703017) (lf 680011) (lf 3244331)) (node (node (lf 3422724115) (lf 93467615510536) (lf 3422724115) (lf 3422724115)) (lf 35737953558569) (lf 7047274535) (lf 3473791)) (node (node (lf 105014166282383) (lf 16375709812) (lf 105014166282383) (lf 105014166282383)) (lf 1035941177416278150) (lf 7584211023) (lf 9371765736944066543656)) (node (node (lf 128104447402121) (lf 16375873652) (lf 128104447402121) (lf 128104447402121)) (lf 123709085573321) (lf 17114800375) (lf 8855337980866691924032))) (node (node (node (lf 110512261243017) (lf 1004399485335765034) (lf 110512261243017) (lf 110512261243017)) (lf 133602945179827) (lf 2056395) (lf 3506497)) (node (node (lf 954862087250813074) (lf 855762003921715214) (lf 954862087250813074) (lf 954862087250813074)) (lf 173727132581932) (lf 66528037642281) (lf 109961363914776)) (node (node (lf 95119098552453) (lf 1098966279941685268) (lf 95119098552453) (lf 95119098552453)) (lf 128107132035209) (lf 1974385) (lf 9371954888128416448552)) (node (node (lf 15704875146) (lf 129753378816036) (lf 15704875146) (lf 15704875146)) (lf 12544308436063486623812) (lf 136905708437736) (lf 116007873085448))) (node (node (node (lf 13624500363) (lf 1098994319367241776) (lf 13624500363) (lf 13624500363)) (lf 3557072917) (lf 193520556818520) (lf 3359067)) (node (node (lf 12282224791) (lf 792724803277946918) (lf 12282224791) (lf 12282224791)) (lf 105565935550622) (lf 9150666052579048063176) (lf 8855193846986918133790)) (node (node (lf 127005875314855) (lf 1044925284241702948) (lf 127005875314855) (lf 127005875314855)) (lf 100948774286038799349235726) (lf 132507057660081) (lf 109963242962996)) (node (node (lf 130303739076749) (lf 104465416306736) (lf 130303739076749) (lf 130303739076749)) (lf 1777863) (lf 140204578824383) (lf 116009617948710)))) (node (node (node (node (lf 10000375941) (lf 1004396184921784334) (lf 10000375941) (lf 10000375941)) (lf 7449403407) (lf 5973286937) (lf 3375389)) (node (node (lf 113260302033034) (lf 720654014831771656) (lf 113260302033034) (lf 113260302033034)) (lf 105015642841239) (lf 7852564549) (lf 3252619)) (node (node (lf 10671579283) (lf 12751831102) (lf 10671579283) (lf 10671579283)) (lf 125358554284229) (lf 132507057823917) (lf 9150512888952648220702)) (node (node (lf 31338833158153) (lf 11946688562) (lf 31338833158153) (lf 31338833158153)) (lf 6510223439) (lf 1117027414004498644) (lf 136352864600136))) (node (node (node (lf 11208417415) (lf 130856850292846) (lf 11208417415) (lf 11208417415)) (lf 7583834161) (lf 1007643) (lf 3227955)) (node (node (lf 7748434236364146507923) (lf 96766150443016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279136297) (lf 16577798375) (lf 86871619387416)) (node (node (lf 8191210140627843072142) (lf 1071944681774759950) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 99135754527527676485877828) (lf 8523735119) (lf 136350717116456)) (node (node (lf 128104984289417) (lf 91270471270436) (lf 128104984289417) (lf 128104984289417)) (lf 1080987069898670280) (lf 16577880247) (lf 116561118134336))) (node (node (node (lf 7379454317793297612932) (lf 1071979318270083114) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 133053122240658) (lf 15101305045) (lf 3408201)) (node (node (lf 2080579607) (lf 9530605582) (lf 2080579607) (lf 2080579607)) (lf 69823350956087) (lf 136905372803303) (lf 136349643374616)) (node (node (lf 125906229502117) (lf 90169885884436) (lf 125906229502117) (lf 125906229502117)) (lf 8560262138234951729288) (lf 62129722695729) (lf 6715425585324827770924)) (node (node (lf 7315234859) (lf 1044926379994841126) (lf 7315234859) (lf 7315234859)) (lf 8117540287063797563540) (lf 136905574121688) (lf 950350789967396872))) (node (node (node (lf 11543879818) (lf 130856849883192) (lf 11543879818) (lf 11543879818)) (lf 99517816152213) (lf 1013431976714764496) (lf 3408225)) (node (node (lf 31337759285257) (lf 1071947980175425574) (lf 31337759285257) (lf 31337759285257)) (lf 139650796011678) (lf 9150666052579047833768) (lf 100066161770526)) (node (node (lf 126455112851590) (lf 792724804620124198) (lf 126455112851590) (lf 126455112851590)) (lf 131405666967755) (lf 1990771) (lf 105565330604086)) (node (node (lf 1062946280693907596) (lf 11945836594) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 2023635) (lf 1148555359906676926) (lf 116010423255090))))) (node (node (node (node (node (lf 1138821) (lf 127557509939304) (lf 1138821) (lf 1138821)) (node (lf 7449485355) (lf 130857453863016) (lf 7449485355) (lf 7449485355)) (lf 1630359) (lf 3293443)) (node (node (lf 122887) (lf 1071979320820219984) (lf 122887) (lf 122887)) (lf 134152566751396) (lf 1594336947366314084) (lf 3539297)) (node (node (lf 10330573028832560971784) (lf 1062942979943923754) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 106115691323553) (lf 16846266603) (lf 109961766567966)) (node (node (lf 31338833174565) (lf 792727003643379754) (lf 31338833174565) (lf 31338833174565)) (lf 131405532684431) (lf 16846315699) (lf 105565330604086))) (node (node (node (lf 13221798021) (lf 1004407180038225934) (lf 13221798021) (lf 13221798021)) (lf 401453) (lf 14564368537) (lf 3440927)) (node (node (lf 5436219407) (lf 1098966279136378888) (lf 5436219407) (lf 5436219407)) (lf 1107989974220161190) (lf 16443613413) (lf 3506553)) (node (node (lf 10551960965571011592206) (lf 1062963870664851536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1630279) (lf 130307833233580) (lf 136350046027806)) (node (node (lf 57728185999369) (lf 12751994942) (lf 57728185999369) (lf 57728185999369)) (lf 7584096337) (lf 2023543) (lf 1736788))) (node (node (node (lf 4899151881) (lf 950356289538883622) (lf 4899151881) (lf 4899151881)) (lf 131953275011240) (lf 1810587) (lf 3506487)) (node (node (lf 5704425477) (lf 114358336749576) (lf 5704425477) (lf 5704425477)) (lf 35737953443865) (lf 16040911015) (lf 92369177608216)) (node (node (lf 123708011454617) (lf 91268994875406) (lf 123708011454617) (lf 123708011454617)) (lf 110514274869385) (lf 140203773485263) (lf 8855301938875533361192)) (node (node (lf 1044931881915957384) (lf 8560081973902582349860) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 696403) (lf 2039929) (lf 139651399532616))) (node (node (node (lf 9597722763) (lf 122607358115888) (lf 9597722763) (lf 9597722763)) (lf 7852171315) (lf 1843423) (lf 3539279)) (node (node (lf 10268893331) (lf 10738565176) (lf 10268893331) (lf 10268893331)) (lf 8523341879) (lf 136904835899593) (lf 131951596797976)) (node (node (lf 1026919682631049348) (lf 8781442893991406600212) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 15772278987) (lf 132507192107217) (lf 100067638165556)) (node (node (lf 97318390292621) (lf 107763548586026) (lf 97318390292621) (lf 97318390292621)) (lf 729111) (lf 2089087) (lf 1098994316682887176)))) (node (node (node (node (lf 1204363) (lf 134154579705972) (lf 1204363) (lf 1204363)) (lf 4228210727) (lf 5973385289) (lf 3440913)) (node (node (lf 43432789794827) (lf 15839420524) (lf 43432789794827) (lf 43432789794827)) (lf 31339772796967) (lf 1925351) (lf 3457383)) (node (node (lf 7969714099905612644488) (lf 936845488912203824) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115624206496) (lf 16040943819) (lf 139648580960286)) (node (node (lf 57727649128487) (lf 96767761121328) (lf 57727649128487) (lf 57727649128487)) (lf 8781650092566125265038) (lf 13724918087124272316468) (lf 139650191573046))) (node (node (node (lf 4764852231) (lf 1071979316391034894) (lf 4764852231) (lf 4764852231)) (lf 532529) (lf 16711885001) (lf 3326247)) (node (node (lf 1225023082331226120) (lf 747672308692598792) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 31339772813353) (lf 16443547813) (lf 3383707)) (node (node (lf 86441664369572064459407374) (lf 1099008060846669932) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 13490512007) (lf 7584211047) (lf 100066832859176)) (node (node (lf 128104447402149) (lf 15570567272) (lf 128104447402149) (lf 128104447402149)) (lf 6510223433) (lf 8523800679) (lf 1966192))) (node (node (node (lf 110511187370119) (lf 1071979318001647654) (lf 110511187370119) (lf 110511187370119)) (lf 1378131176279400466) (lf 1728715) (lf 3408193)) (node (node (lf 117110136316053) (lf 747675612864626702) (lf 117110136316053) (lf 117110136316053)) (lf 532533) (lf 1908841) (lf 100065759117336)) (node (node (lf 123158188531864) (lf 738678309751390228) (lf 123158188531864) (lf 123158188531864)) (lf 114912455598217) (lf 1144046262788374734) (lf 8855392010868080934952)) (node (node (lf 15704883371) (lf 1044925280483213348) (lf 15704883371) (lf 15704883371)) (lf 1744981) (lf 13872496542763149099064) (lf 136355548954736))) (node (node (node (lf 10403045515) (lf 1062965522348212272) (lf 10403045515) (lf 10403045515)) (lf 7852204085) (lf 1843297) (lf 3539285)) (node (node (lf 10671546515) (lf 792723703766319140) (lf 10671546515) (lf 10671546515)) (lf 140200686117047) (lf 136905372803241) (lf 7379454321087469649950)) (node (node (lf 6912663591) (lf 747687708834709540) (lf 6912663591) (lf 6912663591)) (lf 182524299526212) (lf 132507191877809) (lf 1474612)) (node (node (lf 130303739125901) (lf 855780690384846896) (lf 130303739125901) (lf 130303739125901)) (lf 974871) (lf 14093884494345342271550) (lf 122605077102606)))) (node (node (node (node (lf 10000343173) (lf 122606285078542) (lf 10000343173) (lf 10000343173)) (lf 7449600043) (lf 8120967257) (lf 3408153)) (node (node (lf 86871016292486) (lf 765688911594078216) (lf 86871016292486) (lf 86871016292486)) (lf 93696104703966975552176150) (lf 7315726437) (lf 3457393)) (node (node (lf 972865490711117960) (lf 11812306992) (lf 972865490711117960) (lf 972865490711117960)) (lf 6778691653) (lf 9224444023324234301610) (lf 105563719991326)) (node (node (lf 31339370061861) (lf 11812470832) (lf 31339370061861) (lf 31339370061861)) (lf 7583965263) (lf 136905641205941) (lf 1572928))) (node (node (node (lf 10134610055) (lf 950350790772703252) (lf 10134610055) (lf 10134610055)) (lf 7583703085) (lf 1007699) (lf 3457327)) (node (node (lf 3422773267) (lf 792708304966385672) (lf 3422773267) (lf 3422773267)) (lf 35737953558553) (lf 6912794663) (lf 3506559)) (node (node (lf 105014031999119) (lf 747685508603494414) (lf 105014031999119) (lf 105014031999119)) (lf 1646665) (lf 8523735147) (lf 105564391079976)) (node (node (lf 97318121808009) (lf 6494001601647080685604) (lf 97318121808009) (lf 97318121808009)) (lf 132505178595529) (lf 16712130791) (lf 109964048269376))) (node (node (node (lf 756688309476966532) (lf 122606955462698) (lf 756688309476966532) (lf 756688309476966532)) (lf 100067639189650) (lf 1663131) (lf 3522881)) (node (node (lf 954862087049461892) (lf 936826797214531598) (lf 954862087049461892) (lf 954862087049461892)) (lf 1564735) (lf 62129453998121) (lf 113259898847256)) (node (node (lf 125905692598437) (lf 10738630676) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443769540) (lf 62129856946281) (lf 131952670539816)) (node (node (lf 1417261) (lf 792724797640802342) (lf 1417261) (lf 1417261)) (lf 12544182333624451366932) (lf 136905708437720) (lf 122604942852104))) (node (node (node (lf 7453250302387237781643) (lf 14161412144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852171301) (lf 193520556818512) (lf 3440987)) (node (node (lf 12282159239) (lf 91268860805158) (lf 12282159239) (lf 12282159239)) (lf 139650863194294) (lf 9150666052579048063144) (lf 92369580261406)) (node (node (lf 127005875298439) (lf 1098968479770247204) (lf 127005875298439) (lf 127005875298439)) (lf 100949364644900102929465358) (lf 132506789224625) (lf 113261777895476)) (node (node (lf 792728653582860428) (lf 127555160834096) (lf 792728653582860428) (lf 792728653582860428)) (lf 2023641) (lf 140204310388927) (lf 122606687715366)))) (node (node (node (node (lf 11074117765) (lf 950356287928270862) (lf 11074117765) (lf 11074117765)) (lf 7449600015) (lf 8120901657) (lf 3391773)) (node (node (lf 113260302033030) (lf 6493893499862860808200) (lf 113260302033030) (lf 113260302033030)) (lf 135802505322675) (lf 15906709733) (lf 3375481)) (node (node (lf 10671579275) (lf 1062957273595084868) (lf 10671579275) (lf 10671579275)) (lf 116561655931012) (lf 131957302051044) (lf 113260301500446)) (node (node (lf 57728185999397) (lf 104464342564920) (lf 57728185999397) (lf 57728185999397)) (lf 7583965263) (lf 1117027414004498612) (lf 1638472))) (node (node (node (lf 13356032135) (lf 1728672) (lf 13356032135) (lf 13356032135)) (lf 106114751766697) (lf 12765696389844098957338) (lf 3277107)) (node (node (lf 1220629) (lf 1044909887320424456) (lf 1220629) (lf 1220629)) (lf 66524279136281) (lf 15638257863) (lf 9150296712871999160344)) (node (node (lf 8191210140077751713934) (lf 10738581518) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 99135754491495030974873608) (lf 140203907735787) (lf 1376296)) (node (node (lf 792726454291169416) (lf 6494019616045590200356) (lf 792726454291169416) (lf 792726454291169416)) (lf 131955422773448) (lf 17114783975) (lf 9150666030031676768320))) (node (node (node (lf 900812294652502150) (lf 14161362986) (lf 900812294652502150) (lf 900812294652502150)) (lf 1482805) (lf 794719) (lf 3424585)) (node (node (lf 3691192343) (lf 792714907673296916) (lf 3691192343) (lf 3691192343)) (lf 4362592287) (lf 132506789404873) (lf 1245208)) (node (node (lf 810742502202318980) (lf 93468420816916) (lf 810742502202318980) (lf 810742502202318980)) (lf 8560262142083443769480) (lf 62129722499121) (lf 105564659515436)) (node (node (lf 3288703013) (lf 11140530214) (lf 3288703013) (lf 3288703013)) (lf 9003002018649834406036) (lf 8523833459) (lf 1004396184519131144))) (node (node (node (lf 94567463469188) (lf 1728568) (lf 94567463469188) (lf 94567463469188)) (lf 134702322573477) (lf 8302034753247350751392) (lf 3440993)) (node (node (lf 10330428896601853558792) (lf 11141218342) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1581121) (lf 9150666052578913616040) (lf 9150404802561591132190)) (node (node (lf 1035927981128999046) (lf 91270202982438) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 131405666967751) (lf 7852679219) (lf 123157516910646)) (node (node (lf 1062944631225090188) (lf 15972810808) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1728663) (lf 1148553160883421374) (lf 14161117240))))) (node (node (node (node (node (lf 1204357) (lf 127558315245672) (lf 1204357) (lf 1204357)) (node (lf 3288653839) (lf 134155988795496) (lf 3288653839) (lf 3288653839)) (lf 2023575) (lf 3547567)) (node (node (lf 253967) (lf 1071984269629177960) (lf 253967) (lf 253967)) (lf 134152566751380) (lf 1892581) (lf 3162467)) (node (node (lf 88520954929301) (lf 11409653802) (lf 88520954929301) (lf 88520954929301)) (lf 12953567408) (lf 15906726091) (lf 113260301500446)) (node (node (lf 57727112241189) (lf 1071950180540858410) (lf 57727112241189) (lf 57727112241189)) (lf 8781650092566125297862) (lf 9224480056519836713138) (lf 109963377180726))) (node (node (node (lf 7231862348606289805445) (lf 950367283044712462) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4362477609) (lf 15101272265) (lf 3473695)) (node (node (lf 5436219401) (lf 10738532360) (lf 5436219401) (lf 5436219401)) (lf 1107989974220161174) (lf 15906676933) (lf 3187075)) (node (node (lf 10551960982613777399830) (lf 1071971069919608912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5302198343) (lf 131957302001836) (lf 139648580960286)) (node (node (lf 89464347826477860678582280) (lf 13154648132) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 794705) (lf 8523817079) (lf 131956428636256))) (node (node (node (lf 4899282953) (lf 1004399485067329574) (lf 4899282953) (lf 4899282953)) (lf 131954281685164) (lf 1827019) (lf 3178813)) (node (node (lf 5704687637) (lf 134149546344456) (lf 5704687637) (lf 5704687637)) (lf 66524816023593) (lf 16577781927) (lf 94568200896536)) (node (node (lf 105563922088088) (lf 8707628892800135020558) (lf 105563922088088) (lf 105563922088088)) (lf 128107132035271) (lf 140203773452495) (lf 105564391079976)) (node (node (lf 1044931881915941000) (lf 8707655926492527198244) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1745107) (lf 66528306077753) (lf 123159530176596))) (node (node (node (lf 10403029131) (lf 950363986791481392) (lf 10403029131) (lf 10403029131)) (lf 64324987412501) (lf 1827023) (lf 3375445)) (node (node (lf 10671562903) (lf 114359947853904) (lf 10671562903) (lf 10671562903)) (lf 69823216672799) (lf 136904835899561) (lf 136349643374616)) (node (node (lf 1368103) (lf 97866467393556) (lf 1368103) (lf 1368103)) (lf 13893197963) (lf 132507192107185) (lf 109963242962996)) (node (node (lf 130304007577771) (lf 129753781469226) (lf 130304007577771) (lf 130304007577771)) (lf 778263) (lf 14093884496544902529118) (lf 14161084424)))) (node (node (node (node (lf 80273610948740) (lf 1728652) (lf 80273610948740) (lf 80273610948740)) (lf 2886000655) (lf 8120901717) (lf 3457297)) (node (node (lf 5301854223) (lf 639588122027474952) (lf 5301854223) (lf 5301854223)) (lf 65424767508531) (lf 1990887) (lf 3342697)) (node (node (lf 972865490711134356) (lf 1062946278478807088) (lf 972865490711134356) (lf 972865490711134356)) (lf 12953452704) (lf 16040943787) (lf 7379562407478526738462)) (node (node (lf 31338833174537) (lf 936845490254381104) (lf 31338833174537) (lf 31338833174537)) (lf 8781650092016033906830) (lf 136905641320661) (lf 113262583201856))) (node (node (node (lf 9597689991) (lf 1098994317085540366) (lf 9597689991) (lf 9597689991)) (lf 7583834161) (lf 14564270233) (lf 3424553)) (node (node (lf 149538950479880) (lf 8560036922513145774088) (lf 149538950479880) (lf 149538950479880)) (lf 31339772813337) (lf 15369543845) (lf 3408255)) (node (node (lf 105014166282395) (lf 15838838892) (lf 105014166282395) (lf 105014166282395)) (lf 15503843527) (lf 69826572574799) (lf 8264961092519480180776)) (node (node (lf 97318121824393) (lf 15839002732) (lf 97318121824393) (lf 97318121824393)) (lf 7583965257) (lf 8523800631) (lf 2031736))) (node (node (node (lf 110512261111943) (lf 1098994318696153126) (lf 110512261111943) (lf 110512261111943)) (lf 1378164161628233746) (lf 2056403) (lf 3440961)) (node (node (lf 117110136283269) (lf 765690011374141454) (lf 117110136283269) (lf 117110136283269)) (lf 532525) (lf 57731273269289) (lf 100065759117336)) (node (node (lf 1351717) (lf 801728704534691860) (lf 1351717) (lf 1351717)) (lf 128106595131529) (lf 1144046262788341966) (lf 9371900844932887904296)) (node (node (lf 128654404575370) (lf 1098968476816965668) (lf 128654404575370) (lf 128654404575370)) (lf 48933972254741) (lf 136905775554793) (lf 139654620758136))) (node (node (node (lf 11476787339) (lf 1071972721602969648) (lf 11476787339) (lf 11476787339)) (lf 64325255864357) (lf 1585320401457315920) (lf 3359063)) (node (node (lf 12282159251) (lf 1062939681409040420) (lf 12282159251) (lf 12282159251)) (lf 140200686117023) (lf 132506789159081) (lf 7600815249972386922526)) (node (node (lf 10847144912192706764806) (lf 801730904363253796) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 182526178623562) (lf 132507057856721) (lf 8855301945472603127860)) (node (node (lf 97318390243469) (lf 1044931877552980016) (lf 97318390243469) (lf 97318390243469)) (lf 103367511432038938879508502) (lf 115457101795695841518534718) (lf 116008409989140)))) (node (node (node (node (lf 11074084997) (lf 1004392886386851854) (lf 11074084997) (lf 11074084997)) (lf 7449436175) (lf 6510288921) (lf 3424537)) (node (node (lf 927828394254614662) (lf 792710509358350344) (lf 927828394254614662) (lf 927828394254614662)) (lf 93696104730989123407757334) (lf 7852597349) (lf 3482023)) (node (node (lf 1269787) (lf 1146936) (lf 1269787) (lf 1269787)) (lf 11953940565910847266820) (lf 7584194605) (lf 109961766567966)) (node (node (lf 26940786647049) (lf 97867272749106) (lf 26940786647049) (lf 26940786647049)) (lf 663631) (lf 136905641074869) (lf 139650862661696))) (node (node (node (lf 11208351879) (lf 950356288330924052) (lf 11208351879) (lf 11208351879)) (lf 4362477609) (lf 1007691) (lf 3522863)) (node (node (lf 10403094675) (lf 7010555456314998652936) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 108203214782563847118569510) (lf 3539327)) (node (node (lf 8191075032088930599054) (lf 792721504877281294) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 40136939708425) (lf 69826438291535) (lf 123156577386536)) (node (node (lf 128104984289445) (lf 747687701855387684) (lf 128104984289445) (lf 128104984289445)) (lf 132506252353743) (lf 16712130743) (lf 113262583201856))) (node (node (node (lf 900803497552822404) (lf 1004407181917274154) (lf 900803497552822404) (lf 900803497552822404)) (lf 133053122248883) (lf 2056347) (lf 3547567)) (node (node (lf 954862087250813060) (lf 1062927586781134862) (lf 954862087250813060) (lf 954862087250813060)) (lf 4362592311) (lf 66527500509225) (lf 123155503644696)) (node (node (lf 125906229469349) (lf 738671706507608084) (lf 125906229469349) (lf 125906229469349)) (lf 7969930299079227113608) (lf 62129856946225) (lf 9372026945722454507560)) (node (node (lf 3288703019) (lf 8560081975002093977638) (lf 3288703019) (lf 3288703019)) (lf 12544308436063486623764) (lf 1121531563521933528) (lf 1004380791356112904))) (node (node (node (lf 94567463469188) (lf 14966718512) (lf 94567463469188) (lf 94567463469188)) (lf 7852171285) (lf 123709890896033) (lf 3318163)) (node (node (lf 1253401) (lf 855775198061248550) (lf 1253401) (lf 1253401)) (lf 139650863194270) (lf 8855486620552901755048) (lf 9371702681051725103134)) (node (node (lf 100066833784966) (lf 11007164452) (lf 100066833784966) (lf 100066833784966)) (lf 100949364644900102929432590) (lf 1085498367919587504) (lf 116560312827956)) (node (node (lf 1062946280693907620) (lf 129754184122416) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1777815) (lf 1148555360443678942) (lf 116010289037360)))) (node (node (node (node (lf 13221601413) (lf 1004399483456716814) (lf 13221601413) (lf 13221601413)) (lf 11142328850567661928462) (lf 15101272277) (lf 3440925)) (node (node (lf 927828394254614662) (lf 81372987424776) (lf 927828394254614662) (lf 927828394254614662)) (lf 105015642742935) (lf 16443580645) (lf 3408249)) (node (node (lf 221205) (lf 1071964472849842244) (lf 221205) (lf 221205)) (lf 125357748953220) (lf 1080994218402152620) (lf 116558836432926)) (node (node (lf 31339370061833) (lf 127554087092280) (lf 31339370061833) (lf 31339370061833)) (lf 6510223433) (lf 1117027414004367540) (lf 136353267253326))) (node (node (node (lf 7305658333200028598407) (lf 1071979317867429924) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833321) (lf 1810643) (lf 3326259)) (node (node (lf 1677893651) (lf 9127264264) (lf 1677893651) (lf 1677893651)) (lf 66524816023605) (lf 15638257831) (lf 86871619387416)) (node (node (lf 106113677910169) (lf 6272631653468280750094) (lf 106113677910169) (lf 106113677910169)) (lf 99135754527527676485877768) (lf 132507192090831) (lf 139649252048936)) (node (node (lf 1044931881915957412) (lf 8707628904894762926116) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1080987069898670280) (lf 17114783927) (lf 136352327729216))) (node (node (node (lf 900812294652502148) (lf 14966669354) (lf 900812294652502148) (lf 900812294652502148)) (lf 3825639475) (lf 778319) (lf 3391821)) (node (node (lf 2080563219) (lf 1062930885316018196) (lf 2080563219) (lf 2080563219)) (lf 8523358271) (lf 136904835915977) (lf 139648178307096)) (node (node (lf 1026919682631073957) (lf 6567833605142233874452) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8560262142083443753096) (lf 13577312605488510795824) (lf 1409068)) (node (node (lf 7315267629) (lf 104464745218086) (lf 7315267629) (lf 7315267629)) (lf 9002984002601856041108) (lf 8523833451) (lf 950356287525617672))) (node (node (node (lf 11543879812) (lf 1826872) (lf 11543879812) (lf 11543879812)) (lf 134702322573461) (lf 1013431976714764448) (lf 3473761)) (node (node (lf 10330573011789929414664) (lf 792727002301202474) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4362592313) (lf 7315742763) (lf 100066161770526)) (node (node (lf 126456052375686) (lf 1044926383753330726) (lf 126456052375686) (lf 126456052375686)) (lf 114912858267791) (lf 8255332403) (lf 131953610063926)) (node (node (lf 1062946280693858444) (lf 134153572876356) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 2023647) (lf 9408965512754617893054) (lf 14966423608))))))
set_option maxRecDepth 524288 in
private def p16188 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196c19d447388ba11ca5a5c1190cad2d260a0810e968f118c06d8126968b0eac2b04b438d560c0a5a0c0bd144d2cfe351865c967b2b8407e4b3b85ae0c0a31dc69b0c752ae635285ca944310c42ea43e395720f941f18a20967316dc2ec4b19808e2c6259bc2bb166b16a42e54b33845205a44bd4a9188d60bc454843d5878a0f52494c3a712512cc60618abc965f011c0574b0f88c62c3a58ac3ed0b95190e31286a30c862c5258ccb19015a1974351860c965b198430446938d461a4a57bc5b30ba919de1428af7050d181600086770c09283608c846314192cae06d81009653010c0814a1588c60b9c50a4af78042058232bc46315ed184632b86108cc31ab43304b27802a0152348c01300ed041623085a70d2103f608283e501f92c961728b14960f11940a08b068d2314c42b085ed15921a42591c6410c952c8630b864e963f0f941f18296963b0f1420780c70b160f5a58dc39701552c6626b8419008e0c9c1cc833e8d2b1a5c34a4aa987ee2aa2566c45d1599089e11382df06052c5e325830295f3104457c48ab93ae069445546378cae18da58ac169052d2c4e1da8a2c959b2b3457a46358d2e18d21eec3c707b928862308a20960b2c142e44aa5882a285c2c58aa4854b032c00742a38546101c1524a219442049a588c425021d2c3e0938b0d95460c0a585c465160d2c261c0809a960f10ac23f4b0594721a7a581c3c506260f4a320c6ad0c8119be356866f07dd2c062dc85bd09252b365668302958710ec5614aff88ca0ee4213847a95fb09844b846558cae195257dc22d06051ace35986638d2e198a57cc0c302012bde1718a1495eb105423943dd819a0f72579c41915e313442e54aef80d6003a41dc54d10752bb61f580fe95d7011407f4ae988260eb42384ae78a62158253fc3c714fd283650680db0d0a049c315c6570c552b96351864295c7105c506810115c319f430bc6a30c2d2a862da85b109251aae55086aa95a311a4177813908ae17e2310cad10c412b7e2f185e109252b761928408944f0f1c1ee468393222614108897a87b30f1c1ec46818d061a0212ac0b904a9017e513810080bb0174001805e9563138c5584adb88c6021c0954ad98b2216542494ad7845e0c0a56ac53d0a82124a569c431021d2ae62308ab895a31ab433c4ab988e619e435686210d562ae2567c431155d2b062328ac0957b10441e28abc959b1a043418652959710b427585d895931ab43554ac788c216bc16d85e8958b19e450b4ac388c216bc17385e89583108c22d847e8cd30cac1ae465b8cd21aa432d4ab588622ad255fc3c508160f5c51d8a16957b0f5c0808abb8cd21aa430a4ab9824e0fb42f44ab78cd21aa43114ab5827e039c0874ab3897217da558c5b308d2136c24985e30a7a17da557c0eb021d2ab61e385930a16124a314c6830c512aae2db85d48c3b1aa430e4aa9880e1752553c04101592a962e486a58d021a0c3524aa38c422a86356864a953f03ac2df82a6953b11a42d985f88a4f11942934a9b8b662a662cb8a978846175254ac06914a1132626484c708112a4e2878548952316fc2fc4a8f806205ea546c01b00f92a2e25f8a6c80ff01c422c407b80f6001403f4a89885a1022543c50903992a16255859c950712fc0d88a6288f30fcc1fa8478950312e42a4427f817209fc5294a7f88b60f7253ec5b714f710b427885d694f3079453bc069039507460f281d094eb1234248817f0016096a539c009001a05fc247825a94e3108420445db893e13da2e9c5d307ea176a537c5030a3d29b601b817e94d712442a44639826a025230cc6a70c71181e303861894d300f42044a67897213da532c4b909e9298e01b817a94c305dc0bc8009091a074a52fc025095e058a52ec039070a296e261833294b31474282850708b105d6249800f02ea124c00785c114ab03d415546478352191c0b0848709122952323c003000a05ec24681ce8c7b14240e7424d81660932301c6030c7918c6318864694af0094257831e8643009425783208c631a9c3184a5582f600240e746598d361962289c025095e0582039c51300e60742529c58104b1294628781ce8a4f116c20f847c8a47148c244852693ff182404ec6ad0c41026e04d800901391f061d183a9072e1f02463c8c7067227fa527c581093e166a463c8bf0b8e231a526c06f0a12074a525c4c50a061542524c5a70b9613f618186a10d46193a23cc46508f217dc229838689f713f424384fa948f11941e3841f08112916232842908fd28b62338a2c9487143c2a54a418b060a7412d450d943e04f41afc11d001d0d661af83f306b1142e286850b08b128fe2178110947b10bc0894a3b8cf628e63548668946f0484335c66b0d46187a51ac12108e21874354867a94670d8c1b64a31884e11941d98a2b088211ea517c0cd02210f9e1f683e70bd128b6195838c94570cac23283b3071116162c28258915722ac45a81911171153e28781d28a9b153c246854c9453040c513c6210d5a184a512c5bf05ed288e2188112944317a408ac6290d061ad2085c11507ee042a50fc0ed023604f250ec23b075202aa50cc4630232286250dc41d057a172250cc2d91429285e22e840b08e52856071812694270e9c1b64a1188ba0ec42374a0f88ba28361d3846f882e11ba035c06700d61162505c01b00f1) (ReplayFast.packedGroup 6 0x28ee2058a3a987718443424c39827e04e261bc2bb157130d6256815e9867143c0e64c3182d22772617c04b001d2ae620a84d3157211ca616c16912f930ae00680d494db12a40af45c3898a29b225dc4bb0b8530a62fd85fd0b7a2b7a5fac4ef17e9309e0328078984b01a403c4b41804200941ed4af58912152a578c6750c2e2d02231c41507562bd457844338c4e198c312846301120c9c1f7843306e5308e20e8100968310745a08a1a86e310dc1b84b41968204025ebc2e717ae2852610c00300f10d9e1b3800e88ab0e341c5840508aa04f260fc2071301007e00d801f07b5307658085fc9837019404c4c1980de153a5eccbd916c11a9650d86a5141d28d608d8a34982f01a460ac01300f1304e1c98c1186c60dd2607c1f7181b07fc605c06903a52e3e22985fa95a308c4055447f971e11fc1fa83f715a12e3e222844305de2e3c604c2ef0bf12cc606e8b30980f0c4c4d34c058b52169c3c648ed91da07740ec88fe91db23b40eb88ea98070084600c4ad02c904162688104968f1e0417182e50e19017e06d805f168d0d1e1a88347081112f625e84bb08112ffe06e810097fb0c4c1ea4bfb883a19d430b85cb07da04025fcc3b709012fde11e81fe97eb0cac1da835c97e70ec423a42af81820aba30ec61d0c45035e2db8aca81a7035c00380d28d1f0e9c347445d81861172570c5b30bf22b842fe4bf1897e05fa5f7c42915552fb608c8a378822030c51b83d697d7007403b4ae784622b9a5f4c06f001d2f9e220847a954b0b0c55242af855e0402594c2cb16512f96320861297c715c42e9432380320c8a5f0c4ad0b352f7e30880ac97bb0ba456d4bdb813a19e43444bd98c42285a5ebc1150bd92f56118808701592f4e25c8ade958717e42fe8af70bb2178c2f086458972127c24946298c8a2b9431486b115852f462818492979f13c42ec4bcd8112049214ac67d0c2e19e432080dd0202040c05e8041050e071412581670529065e0cb89f088df010c2374bcb8a8e15142494bc38bee17e429482d517860dda5e4c00f178f04740488136942b046450a4bc5866610225e1c6650c5604a25e0c08702512efe255831a977b021c4a44bbb86560e1a5dcc68108e92ede2188bb3176b101c0874bb388622ec627685d896db102c1cf831316d92dbe5b783d6975f16cc2ec4bad8c4211c25d5c5b30bed2ea61f9840502212e9e2738492974b10c408844af895e0c8a527c283149e0a225d1c40702252e86331867e973f039c0894b9d86ee0dd41f5843902491aa620f86a8973700c40df4b99884e0ee42414b97862216241ec461d8c3a04825cac403071d2e4e1788138972312e42a54b05960a0f5a5c7c40702712d8e27685d295db2d8c1eb434186820cfc1e88aec971b16fc17885fe9717021c0924b898bf217dc16a852902560dd43318626970f187432f812108720db25c2cabb01f9161e2dd82530b0d179e21b85e695872b0c50a4b8386ca14fc1c34b81802a015a5bfc48f0b35196e1a0865b07a502ee07780ba94a301bc5284b7d8b4e17a25a0c58916812cd615e8b3496f7006418e4b79846202b25bbc4a50a3d01f6032807c96eb10a423d4b7381b604640924b7188e6046433c809d02492dbe51c867b08e52db61ea8a390cf611c25a6c313169a0f5205dc2510175168e255831e8b3f168c245859e96d710a42414a3b88e228ec1eb4a3581da02ea338c0c315f20c4c51a46058c0a19c25b4c5310bd92d9e2df85f896cb128418f4b158c2e19d420e8b1515f12d8e55d80fe94ab05c452a4b2588b6107c23d4b19804a12bc0b24af58d4a11c2574c27b035a0aa2571c3d9144e033c18f4aad88061762520c53105ca17b251acabb07a928be2db85d68d5b0cac1aa46a988b611fa237c2b908dd1a9e00a801907b503d607a86a380661022350c58f15591a6e2188b4e8d2f0e6458c445d88ba2b8a286c46b0a191a3e22e8a348d1b16bc592468b801a2902344c45d15d11a1e22e8af488bf1094517412988c604a21b9c45f06e50f5e1e283d687a70f141e9447588ba11d22f4c4610bd104b6231812c824b118c092412b88c604aa2f5c4610bd5179e23085e68bdf11842f7437988be0de21bbc45f06ed0dc622f837086eb117c1ba40018d36000225bc697096d183e34b860e87df1a8c1f7462f8d4618ba33ac6a30d41197e354865e8c031ab430046498c921a3a339c6a70ce512de34684b6890b1a2424246738d0e1212338c68b090910f633a843c8c0319cc21e43ef8ce20fba000c601000105be259816e96c3038c093c463024d2d7e20b847188ba11c22f6c4610bd9286e2d48a1a956711a45594b3988622ce22c3c3c90b0d02ee1e580ba89031194240447f88ca11fa23ec46508f911ee232847a87b70f1c1ed43df878e0f7a1c4c4670711120e23284828717119c1c5438788ce0e1a1c6c46707190e3e233838e8bff11a42ff45f788d217da2fdc4690bf5288e0758a22827711ac09d413788d604da09cc46b027117e623485f88bfb11a42fe464783c6191a50fc46b143d2b862f185e10a822ac456c85d2827b11ac09e446f81ba105c22e810315c211ba5aec42d16b713ac2e84b59891e13d2559c5bd15652d5e233832b08112d561e888728d27119421683b909051976349865c96a7128c27b4b5181d604425a7c5b30baa17642c88ab0969b)) (q (ReplayFast.packedGroup 6 0x17da61bc5bf0bed28ae1b08081145513ce24e84f298230a24252881e90e308b44384223844627c2605c01d1435273e13989ce951706f454581c698072a3c0894bf782460bea582c40f16092fae0178094895f2b242f64025804a12ba5dac045114d2e9e1f7843c973700840b14b9398820a125bcc0b904b1013e445804f038d2d9e0bb8179007613222d1c41f14fe168c3ee4b6582f600ec1534b4d869a1a9c18f469d8d3a2b24423432d865a20924fdc26313f527ae13189ea966b05445fb4b2b86962d9228ec5090a392ca6120830e96470cb4027835a961b0bb45b34ac3891212442cd4aa5895a07bc1df40ef85460aac077825882ff06fc0bf81c694e329044f04a4b8b7e17f2444c5811111290624584910a39286e256816293c312942cd448585260a5c12784b50909092e15e85a90cea2b9450d82930b12092c143494788ce0cac412488b9116071a4a0c241060d244e17683068a33146424948dd8fda0544445cb9b00ad2226256859c910f0af4595417f806205fa442c43b0251154611785a70a620b7c2a8487f8a66304243dc003000a025243bc427076619a2438c08705ba2c34095486b86062c8c14945cb883a0b242e54865938e07644f047718ee2162c3dd485f928207644a3485b82a206f22afc5170abd0eee19883ba90b3244c1e888dc90af0fd45da482381d200fa301c82310421022242c6030909215614482830b02096a23ec44508f910d62308ac90cde10d45be48538b5230da157c0dd055d214620e8b28909b10345a648478b5e2902421c41d166921060738c38907f01a45f5483b80de072a41cc42915ed20ce0798b928fbb107c3ee447f828611fa416c281180520ae0758c4686e314bc1b885ea86cf0e341c5833106cd16f62de85b915be2b542fd4825878e29c21c1ca4709860e0c2a5445f81d6014c22f481f85120a0c2c0859a903701145bc4819883e116c1ec48178b66312a40ac1b502c120461f68126829f053c0f088ee8ff316fc3fc480b836e19da403c1b7088d1ffe21183da8ff303ac20447f581e60aaa3f6c151047a071a3f4c43115ed074603481d08fc7169c5524505981a147428285f68d5b0ed435647dd88b60f6a3ebc4e1174d1c0e21485b31585188623a862102511bbe02080ae8897072c0e6800508951aae18282f68abb021c045871c8a2b1454249455186061aac2f6444b89120582223c4a3077f00740b04219897e05e20c0c57d049d05f625181b902eb005c0b040978366025a04fc2990509025e25f803102f901d604b807504421bba03ac075043201d404f8882817713140bc407590ee15443fc80970302119c225844708d209042a687e90aba0efc43d883f02b207bc0ba8075110e06943f1803102ee015400780c9017505d604b8181097e05ec004800302f2119c234854d0892111c0ad81f109ea145456c84930e0605d21dfc7f90aa2025c3f4846708d209042a687d710360efc3f647d7812e15443f4821d042e215c18288388abb025c3f4846708d209042a6814f0fae15743ee87f5033a085c42c47dd812e119c23482410a9a15740c084bf02f600c43ee819b0feb085c42a47dd842e1f722aec1810aba21ea3f4c1e303ca1fa22aec19d0336221c2ae87e28fd321043ff8181033a066c3ea803102f612fc40347d78302208c40b819d033620ac2ae87d68aa31fe404b846708d21544120854d0fd11fb640a830510491fa63f487ed105a2134107885a8fdb1fb410d821110351fb640c821710851fa60f187e910a2086c4118185102d1fa6426887b030a20fa2a8c7f9012e207c4328847032221ac10d820f10e215444294797806e05da381c44908d211ac2c382fa813f027c234846b0e060ba43cb4719802a0162386c03102ed1bbe0c0887710fe067c0d081890fd22224428855d80620ffe25f817a877f0854109882c82eb0ffc20082a704a2094c0ba41ed835e00c4262817a813f11a423582df05ba1c3204bc09f012e119c23580a118ad025e408809f0442314404b81f70ff2119c23481ed14960efc40d820110310efe1018c4e83db216c101882c812f204404f83bf03da202c3ea846708d211ac52587f5040e1fb40378096877f204404f822118a2119c23281ff00d2302c3f1888b106620b437785530ab6157444383bf11091bbe103884d0442119c235808701161bbc0d985770e3120ce233846b012d0efe1a983be9023027c233846b0416315a3fcc46708d6026a04fc877013e0794408409f90ee027c441846708d211ac10c8241060a026c41d885f042e20ca10cc46908d60bda04fcc5118b2027c0f381e508d208643fc873f05ba2fdc3cb47f985d20866234846b0e1a1bac16f8bf70e05027e62c87f900d2153c4388219108e027c10e881e98b3217c109846708d6315e04d88328aa3119c234850f0972154262ac5d90baa136c56c4c53881611c2628c1510e79313e1038842812f00bc04b4c4d898a298a04fc46708d601bc01b809e989710c42ec4c498a7617aa623c42b028a043a613c013184d3036281851c816f127425285d080db02dc036800e869f30340e64019803212841a7831e8a43142425481eb0a412fae0f48bea988b01e40fa4c43920e07644784c41851202e412d48ef920a07644774c3f800a003406849198006002c06849019232076c4804c3d847a0c1a605c50f1815) (ReplayFast.packedGroup 6 0x183404e8b3f067e04aa662c5b708622ce42ed85d48ccb16fc1554399864e0e641bb46378c6e1992661cae5163d2b3615b82d7045a2b32660c0c307a92e561708a0c895f12bc5074b21964203f25c7cb8f1729009e0678026997f002403c4b8b813a2e2a65ec0c302412cbe085885706a6312a119c233165d32ee02881108caf021c32b4b97978227fc5cb4af3808a2bca65cc0810151311e30b8c46996f10b42ec4c7f89421742415c487097220aa1aec42d06b931ae1c0854c80db039c0364b9b895a2e6a1a4c4090692044a58dc5b318d629121b9c36316360dca5d1c5a70bd922162db84311672175424f888494eb014c51e422b845614cc10f40e581ca03245694049858a030c0248a74967b2cf42394b0f82322c3a033c06700f11a5e34b873c96ef039c09b47f985ba0b5c37d46a388d21fe2074c0e90d4528a62438a288f7f2b0c5bb47718ee21efa503c4090a16281a544c0eb01ce0bca096c0e50259273e09080a9017a2e8a349ca2301d62b4c00a85b7085611945228bb30d2610fc63f495789ee13d42db8a88823b047409b425b85d6096a13bc95704ee273a2c2c2ed0b7e2a7c2c285f88cb70e8c189865a8a7f14fc5dd4cb59896127c3f44a5d886216cc073846b02822c2c21f8443088a10245d58a5d026d32ce0a0893a996304cc04d4caf8b6e0a9a321c2bb0c8520ae2d085d6836710c407585b708ca2fbc0a2882b170a24ec6258a2304fe10fc1a3849f097a0aa40d984f691030354088422f91022d9c4ef413b856e17fa082c22f020901b60a0842b00da04ea656c2c90aa132ae01e817a99532ac42f08baa80db01b409c4ca781d2013451e4c1f81ba0af408045a388b61a9c2d149918b6617f228ac3c9089a113c28a4953932225441368952932309ac13b89a0927710ac24144ff83aa072a0e4c4ff039124d649a8991183e24ea49ac9350416086c4bd4935926e082449a407780ee019c09b4ca58012001402c4ca383d605f2477c009000a0152475c8ef03b623aa650c0f30ada327e22b813c97ff0ad45ff4b85828a2c2a53acb8514e90986130895b04c6272a130c27304c2259a64ec365071d2826005800d013115662ac855b1411326e08c8bd88c4304643104c99872e325e61d80aa80db044c087802f002a01b264ac0171927128c0b14c918b02095a59dc22d16752e6e1408b9a991f01bc0e94c87800a02624e6cc8711e10cfe1f283eb067d03e620d83eb01f20cfa1eec42507b9009e21080268fff0bac184459d870e0e2c198809480b716843ff859c806300c40d5805a9387270c4e6818d136d321e0ee81e1121d2f162648bc4965b16bc14b45118a2207321cbc3a708e90dd61b1839701160dd458dcb2d163531ee1e383c90b412da616f8b6895af0bd409d496980a621da359c3ad18f517fe16b8ad68bcf2eb45a5456d8b7e17fa1f4c37706ea0fa42f344398b6629145b584430ada17da1bcc12b02520fac1f6843908760de435985ee8277039c0a0813a8d6b1ad4423495792d209d44ab4be18b662eca02fc0c300bd0a1e5f0828696cb0a8c24785bb16c913961708c8689bf139426f8ade990f2b2404e8c86991b04ac5fec3e508e12e76330809d173921fe3138bad0cc60f841bb44e789ce17621cac39510fd0f4e20583d294eb10345fe4a73853229cc53a81d295e30af4578434188360d02219c3990865196e206865a8ce310443384aed88222bb25cacb950bf9321613e88858b021682174c2e911092ab61f98aac97bb0ba42988c84910b02744428bdc863301bc18c4885810e2212645c2dd045a021c10f4c8983620922643c129025610ec1f34c858cf2204604e8ac90bd617b421d881097bb2b2404e82e907ce2f72641c2b3060519ce339858c86e317b41f483708d1b0ae43464c81808632025dcc3b108dd1ad65dc86b499030ae40814b97810e2e5a5f0cbe1050512be2578678940f130c2a548c7918e281a63fc0f500b131f61e583c904b52e760448b9c95730b2c55c455f846a157a40dc087103531ee02280ac974701045a84aef8b7e0bb42fe412d87fa03a45774115822a04b21fac3f517452cde2698b3698f3030c1eb45bd8b7a17e263bc02101a931d663789a298e70e442934c7187e60e22637c30113292ba60e28ae903792d162688b4498db0b7456b4c6b888617e232bc2e90251129e25384a507b1190e07182e30c86195a634c01b01a1118e2d484629453123428f469f81b628a409243a187421a7a633c02f001d319606d80e30d9d3146628879c98c70b1c15b873098c30144065810a961f0b640718b0e8ce719cc34c4bc185ba2f025fccbf90251317e5b38c5d82d2260a5a0c22d01592bce1d680ae936726cc542c9ad0b8e268a18cc0370129007e00f8078804f0c64353801f1682009a23cc4790a860edc2208443070e100c2fb437d86fa10221edc3db150a289a2e6c4d1083219d42e683e915e5316e166876c98b30adc16486ce90f308fc0a881c6904321e443180a5104120961f684fc868b11a407585bf104a0d1451f4c5785e617e22e4c427076611ea27ec4fd0b912e5e11680aa94ff107c53f484d884e0cac1d983568d3f13445fe884d14720fa434f8af28b9b19d459f85cd172e0cea628c3130f49313e11d8754988f193c1814c41899a070a5fcc9ff015511e62a183b717f211e423d4c3995aa))) (q (q (ReplayFast.packedGroup 6 0x36c08c80c105822e2c30942c18586308a080cc5b0eda198408087a101160dda080c5f308ae040406c80db027a1c2a080c2c10be217cc2f0845708a62f2c080813d010e1c2a160c4170be217cc2f0845708a62f2c080813d16e21c2a080c41701820fdc202838907222d7c33e861702020b0c16087af09ce1cf2330c08106ee150c1cc8b5f0d0a1eb43088ad087330ec43d643778a520e9c20b80c116be19e433e87950f42198430b839906ee33543ce83eb0f06338408082c30f5d1ace3598688921f001c02c490b8b6610a441c88ff893e176247dc0eb16f20a9a1edc42507b504e607381410271231e52f84ad00b51f7e16e870a8fb7313452547cd83ea23b43af42778952129413b47c382aa31123dec5e10bc6113c23480eb08622ce466c8ca90fae12f466247b384da09ac55f4713869a2dea387c3c700491aae1e485090952124a334c1d518650026004854e8c8b0f2432245f58406204a100c2010fb5170e06186dc8a9312e41e4849d17a113ce00983cb00ca319a224c3c7079631a21f4c83701f61f7a1bfc90f03b623fa17cc48709121522084c133060a23ec099830505e604cc1828147196204240a4842b06fe2c2407584491221070e2068b0282130c1409981470d560fa4279813310f632c4233830505aa05244858479164a10ac123824908f60be4334831d0882110c2fa85f7070a1a8c20485c30212070c0a887710b3e1c3c463871308361ef2387c7b308361c3a334c42f00a619a22fac4030bea0e1a17cc2f90bb10fa635584f302660c1465882d5028e052423c824912d20fa417c8c4a87d30fa43e187cd09a20ebc50047c388361c5a1f4c7230f8604641f447cd8f9a106c392495980de0252461c3a311851aae09986aa92230bcc61b82f686271ed418987ba89e704cc658830509e6052423c82f68eef1ddc189877284ef09dc135826904da2562485c44f07f610fc1828133028e0524215890b0bed13ce1828133028e05242158249036e06ec1238a8319620bcc17b8a8916a216fc154827f107213cc21f844f186e242e584847a89e716fc23386a316ae12f401c84f3012a019403781fc91f7289417942f98b6e16cc17c48598172034218dc859121508d618d8bbf18fd02ae11a80aa910f107444348dd88162dba466c41d183d19960758664917b104466045a3883e168a45cc5b31969099e167875e8303099c0c0453f882231e21b2c3650a7d00c600b8030900f07bc403448587d61212125c0dd049522be11e88dc8743103c1d0404f8006013a21ac5a70869157e1d4855e868b03341a248ad874e3262455c3a9172d068e304860f013a19fc646419d802601f20c7c9b1135e15544d6418d831a063c45581a1033e22ba0c7c18d115a27540d189da831b063c0ce818b031a22f20cec18f116a064c4f7418f831206440c788b88333066446689c3031206444e2419991f606640ca819d13ad23ee4db89b5034226e2466c183030e33a2105c20b0412081c46c420b91f6082c46648f391e6244410d88d0840b261c4c0820512f1261e1048201130d2d662458b5899e710c409f8b9e949f05445274cf18856051a470c3d111c12dbe0618b6e99df14ec16f85ec97fb0b5456d445d85fe11725cec2b508b921fe0618bfe811304641cd808910fe2e745fe4cdf85de2102650c42f0d4520b63ee882d1031327e1788ca098070bc454880f3193d23ae2168bce829f053c4754bad975a2b6a567c4310b6e2b3c6018cdf155533b60cf818f13b10f7e2cb842507bd32560dc8c9499d70bbc1844cdb882a179a30ec1190c3a2b6a224c44f08921022238cc9708e11ace61d86b28a33146c28c4c85895a3212505ca0b03e930860328c211835321e06a8003190d32960178ca501312c460668b10966f06544ec469d8d3a2cda5f8c1bd17e2071a58bc64f0bfd040e06e810288370ea466d4103808a106c15a8c4702050dc611d82db06e22c5a07ac0f50d4e0152674c18513dd339e63c8cc10ce7126c3394ce588522ec62db8bb0820b0b7c0824ce398d626c20b2c00502c9338617685bf19b217e2562c3490bad0f7e06683de8c5718ac5624bc582322e5a314c2b7161d14be071862916590de61ce837887d30e8c5cb437195921984297839d06e10de6170852f07d202241bc432388522bfc1dc84eb1596116c2e9840306452bae20d8aea89570bc4525405f8592017a191c35506ba12ac1914a6994d22f12598c2b51661336e08c808719b5337e075897f84fe0aa24b6c97f033a25b2601c0eb180533762da84db0bb11a3606e868c9017202c14248a391461c344be4afd95fa265a66dc23117f133662d9842d09be17620ccc9db033227525fec1250cf22ff25e9c5b313222f4c2fc4ca98b6632a46254cd788d202ec5b3844f1755017e08c841100bd335620b82ae99a7105c640c0dd1901131e0bc80bb098e17f25ddc3b51775196e023865a88df0e9c2374cd1828e1aa21b9c3b916490c9e116808b064e0dca667c58f15a933360458372999708b4664c53b06e9320e2ce809a98db192426c4bc980f623a20c0c0b30301205600b8814978312442924af183aa01ea551c237190520465e08aa318d9012e02580c91791198e06e8af08c570b8440843e98c561adc3138663011214bc1f44cc7884e0ecc5f38bba867f10b42db8bce82570ebc5ea80870c12) (ReplayFast.packedGroup 6 0x5fa370c08717f11ae60a88b350d6b30940fb46a1827e1ffa348c003197d0ece1d984828d1b0b8c20d45058b6602dc2824681925e076c483466799022f9434645bd85d60c1a176c2ed0b7919966198511175517c62f888328c430aa4310800b02f5137e44284de8cc32ce4276843119ba2b3a0d1c46d02460b74043814903462d040208a228ca702245d5405185e216fc52a80e7027a1434228805101962ea4351411b9736046a318cbdb0cad06f602881bc8c4310c466e8bb30c410ace16b816905662a8c32586530c821a0458f84728c4305ec5478003110117e642883ed157117c622b8a9084670eb411945cf91de1a421c3c2db070d14761d78087103627fc5b944f583fe07d4253851c854329dc4e6429f853e0a84534410d88560504073810c8297052c4ca4387941e1a1432a86790c820ad406e85af165a0c0c10484ae833300746494183830606621bfc417167909ae0c187288337097c1358966832b24540eb89068307066c0ca809706fe27c40c189dc86ff061459b419b93a227240cf81891152025c4dd4197832a27444e4819f115106560cb88bf032a22ea0cbc19b032d07760ee837f03ae077c4df437f938e076c4de41dd83ba07844324375870e2944039838885f3036c29f8667060e02745fe42d3873e2eb213cc2d304f22582169c9eb04f309ac12f895e833b0dfc0eb81df12090356005800301a901de009819d00ed072e0e5883b04e301c409b4165839a072c244816484df140c2b18a8084c70014615425b84b609bc138895a84b725ac13c89d083cf01ec48b41e588622aaa0c7c0a7014223520c3c48716fd04d62d98cb68237046c4b6897c8237046c4cf818512e5046e0c3819112e103b602182b911450036120823d06120b5400682ef0e72106c375400d8612090411e800d05d603b408d86eb0e7e1cdc0438531076217c449e411b86120034175823d0dd608f439f80ed048208f40438531136224f417c83ab18d6063a076c241047a1ce2006c0ed0d52090411e800d0eae1ccc3a7813502361bdc043893d013621ec6358cc7063a301c3a54135875226aa006c241047a1ce44d180ed0612090411e85311362153417c83ab026a063c63583b3001a24f402e8087114e1ae402286ec831f1aa42418b6b1356109c532859b075e26cc3a4400d801a1cb209ac93b161631ac222893d010e2ddc37a40ed86120b54120823d01da1d5c3998753076226ac08d86f7010e188208dc9a304c60c24120823d001a26c408d89830f2e298449e82171311046e4d8883d00ea086c108893d131204d40f381e3191e063c244848d092213dc27a8b930b9e0d1a006c3ab017631ac4c1893d051a083c4cd898904b600342a740ed848208f4076877f0bf214c449e89b10176260c107898903ca23a2076c23d048203b4298873881db0c2411e824113462fdc16989b1075602ec4c1828d1336096c076811b026e31ac4d58375074e1d421bac23d07621cda169c6f30de209d61d886b484e70ec464b8a1084db0b4c31881c884cb14cc1ba4263847a1cac0b1c26302c609d413f827282c7058c131c26304be1984134826d12de2e6c4cc4263932e2bf4131826512a22e6c4d04661932e09ac4a74639973632542e943ab891e29aa139c3ab12e209cc4a843ab84d209ac4a64275875609d4136897087572684134897482c7058c4a98a53000e0eaa0b1c02116f2122c0b145f98efe1cbc39983b10a6217c667189aa8b171cb4172873e8b0716cc04485f8822b0e1c1c48529010204542f7425784ae32442c18a208b0b282464344e7845a0b5c435424b8c2e092c05e88cc89bf29a415444a181a621641424463885a16cc5ad4453876e2daa1edc14101ce2b4a1ecc2b517fe185c58b43ab84fa286a1ccc399118a24e4050898e87330e6405280a711350e6645080a3126d0dde25181b709ed00d620480350c710c362cc8a2685db17842f18ad518390b065cd88c6856305cc15540c7818e030437041ed884603642c985d0824b23fc55540b987ee23fc554408988ae02e40448cdf06ed02260448c5b01721e542218b850f550226044870a81b3128424f83d8811302e4044876d0bc2110c1bb80d9132204942df80eb054e2de41ed846308e619ec51c87af163a1e92092c0d90f060b8c4c8812481b317842f1844f08d20b541768125102e10c445c81ed09be32a424987870efe12f420983ab01b22eb20f6ccd919521e743d684130756179a092c1190f5e1e0c20a8b61013a19e423940b986ee02e43b686dd01820224577870b0f06046406d810105aa26443d788870c2602740928bcd01022e3c3d0410181b6187205ccc5b0f2a1b7423f8c5b0eda02243d58795141e19f430b8cd515de1e0a044c1010dba178422b844308d202243f48817117212e435085a0811317cc1bb82c10eda022405c87830eda0b042f9837708ae2104044870b0f5e0ac4171899c817319942c28a9f061a02e40f6810a81131eac2f984571082114c04480c70f4902263d285290112139c51d87a10a860e62273c58b0f5d118e20a840b0f91114e2f885f30bc2110c1ed88fb020e17c429480890f42150c4a384530e4a1bfc39187170562118a229c7af0732336c3c1408981121c2a1bbcc5b0f290b0662d87950202110c5c286dc820304043d58c5b0f2a11fc38585f30eda0b0438187ae8583)) (q (ReplayFast.packedGroup 6 0x31441cf836c811b285c33d865f072614dc046851d018a181418a8a32821b2a8462a40538e160026024806d079a002402980e702822c1c222813719660edc5cc8585021a2edc652405381ce05045838445026e1a4c5cc843107b633745cf802f0e3202d4133400998b607e43d5800900da11ac024843101ce285c10f85b70d0a184433d8a3905be08b4029873d04e2177c2ee816b0f3a13ac5ae8589157e0f4c26a831107361ab43d0416b942e1a14308867f04ba0eb426a851d0b5a14e419484cf02d612da138c25d0526285c34286110cf22b2423083c5189217ac2f486010f4214a429a85390b560d8428e8bbb04e10a4e50b8679159210ec08f85eb0bd214d429c85ab0a39014e1338a170d0a184421884ed047e05442eb81c70b12014c55f82718f3a0eb426a421f8cf22b2417e82f50f060b7c11682b30b5e099c39e8cef016a08fc3d085b5065e219c20441f980121ec2090c51903f102d611f86ea8093048436e806d016a3394191879d00921cf205ac06d06460024036821f04e2162405a8c5a84e32cc43c1421f8646087a05ac06d04ba2d8c05a878700921cc205ac46108220f1459880dd09b60ad42d782db04e2184c30a86170cde126c3208ac914722cb405a8292843f12143c6412198b61b74004806d0f621eac50b867d0c2e2cfc33d8a390cf22b24205825d018623742c4821f0b6e2d743ce83ad008a2bac59e834107da0bfc25783e70962177c2ee8ce681f316bc5eb40b5896a02d2036c7ad09ce002411680f9045a0f3417e87b10a62316c03685b701d6048438582f70232195c155862702ce18d4645412181d61ec40a083db1446039405e80cb00820ea466480af0f42182c5e38b87001e329c628406d8f621e0c17a85af00da2f5c38540f98852002436e87b1018610441b182df0a621e0c16680f916d217ac2d685ab0876177c090866b19cd03e62db80c30d5e1ac435b8a39167e185c32a853f06060b142c4873d0bae29f426680f90f39047608e800e89930f343bb836c887b10242648caa816b15f42088461078a339c2c685df0d3217bc30c8501049e02d421e436388c20f1406e84110b5e136c309866f05b60ad43208b2d096a2cc4149857d0c2a28e456482cd06c62b1a295c4db056a311a273c00909ce1eb43d58a170cf219fc56486950f620ec4295451d942e19ec51c840b0a3914ae5b48ae70b4a1334625451d957e19cc1ea44e78dba087c2db80c30f5623742c485d5085a2db43ce44df8baa176c2ec44858dd212143e244db882221fa242c0dd056a19c21b1c5df19cd0d1e23c823f01362522004c0090f5d0cce0658cba84e32be455d88bc825306c4028c5bf05e21fd2004c051001204a20ccc54f183209c20afc1f7033207ea004c69b01122eac29e85430b6611a41e680091596312c510843101d6191426f40098b660bf40448bab0a8214f42a1858317c211a45448c4b0ad6158c2718acb144210c4322815f081209ac004833284d707dc60581fa82bf057c1a3826b152a27321a3c1f703ba09aa094c05102520cee62d814b88522d3a094cc5b00a2052c19d81290b122fb436e433b8296014419d86dc829b05344d1433b824616cc17e8bed0b12174c62b85e11561052e17e814d0296087e1b186dc829717c438541298ba6136c2718ab115be161a028c7ad029601440948c5a8347123c2424129834620e42c8834705fa0cec2d984310bb2242c08c852904760bf45e98bcb05aa026c04381291292189c12481b70c1e18d434a821f0f410d1e0d1870a867716cc2fe8bab0f7a0bca0d1c4310b6611a40738a5d19662c1c21f8409068e2ab2028c0510f5905b656f8baa80a31eac0a5805105fa0ec40b681a30e15014662d814b0f5610c42d9823b07620cec3c182f1073a01440408c98873b039c234839c86770ec411d80e7081611cc33f86950d0a184433e8b3f0b6611a4145826705661cf40a8833b0b122afc26ac0bd0dde2e9219dc43117260cec1e48adc8677097420584310bae29ec5c98289099a1e742bd80bd0ac20cec55f852d0a5619ca1cec39d0555125e146898a873b0e745c68c9f089e1324531439d85e2039c2628c4d02f604f401e84510d45087e045839d043e02b42b08167008231020b6c7f902d91176166876487b3114409b433f888a04da0b6c70b19361e0a0a5c14b02da1b7211ac429175d05b617e83cd02da051c1ec82fd046a0cfc1248c7487b3117458d416d87b2030c208816d0efe0ad45ff86170c9e2cea1ecc2f10e0505b6061841107b21e0a0a5c6dd092e052c06182fd029a0f344aa88dd02da24642c48af7085a2e045da87048297125c26a87a7045a0bf40a5870904920cfc28e879889ab125c17e814d05e61fe44d240f995d60ebc07c449785fa05342f883638f560d8c3c142358b6610a411a8c51134d1216248854a88bb0bf417943eb8d821354369436381ba2e7214bc2cd0df10606166877882db036c22e8a0c811f0d8c0478bc307d62e22049cbc70126003a081c22d083a0b2416b80dd0b52040c18184e709fa192c32786410cea185c14b85cb17fe32040b684970c7e060205fca0f0cfa185c33a8679159219042d3841d05ca037415e86a519aa210c4668b7d052610d42be8497017e177c242463f98da18fa2a8c2b70aa11bc630780ae8ddb051418445bb8b760a9a375c4ed02a2) (ReplayFast.packedGroup 6 0x8243c1405381122a44104845c804f0544013885a8097306460d81208093008c3d54027837a30ba011c271045a009c01182e10092012c08c86dd0856021c17486090c36273a025c023004e02343c14027804e012c02f80270046002402986ff0aa21c8a029c0230bca0bf421582cd02822b5c02989a280bf009c02f804b8e160504075842b00460b340048093058e044c087801503861cf4025876c812703ac3b681c3155e2f1c065807911c9017e013870b0856050401185e505fa0bd40e18139076e11f2029c0e700120adc631810f0eca0ccc064809302d5009e013802300121b7465687ac804f017c133802305be009c3d28009081e169c166822d0dba1db406182c9160a014c52485890e7a133411f8151037e027c4f6405f8aa6002436e81030f05012602f8008804708b401187b1009203440f287ac81a3048c043834704cd012608c800900921eb439e82c710210126091800908f2026c043894b058e1cf2011c2710f621c2c116822f004e0024159829701e616fc178826718b61b7406182c905261624132804902a20a9c144825101a2008c00a884d07421e72024c00905921cf42698043162a187c30680491979099613287a08567002414b82f104ce316c3d6847905da1e8454884890a36056c0458443181e2bfc11f86970f390a5e36e878305ae14aa149cabd07da2c12138c0270f4908be21580e702822c1c4748445026e309c5cf4227867e2c1a092c5b70249082656680088173101c05c41f984fa22220f6c3b506c904ee3438008825b10bc1a4412b910608ba08ac4010259009e01386a8820b232447180a11121033622d841f03fe07dc034801e804f04540138c5b019a1f7422d83dd0b321624004812b083e02343c18b510d4e0414163873d08be0c7a046c009056e023208ac02702821c2a082c00905ba21c411683e51049009e0958009004e316c36e841d0592169c0828115045a292413384fd060613342c4864f14fe185c05e805301fa1cf40208878825704143d8408d85c2023208ac2df0f6104160138b2507220dcc23c879d064e1e82013c7ad004e050422d8009022a2c941c8813b047604ac1ee858903da18a43c683790f121724082878683db08ec60287270dfe0adc16d837109fa1c7420c85c90e2d04ee01380eb164a107c62d80cd0fba04441a685a2822b009c0a08115025604ec0f2c119115504ee11d80cd0fba0c4422d83dd0b12002437f85a9056e04ec38b83a905ae17fc27e864d0ca20f8432f860f199a0db450e8a2b0e3904ee15b85a90476162420c82d709f904ae004823b025618a422e412b82820a5a08ac009004e050420f83c70d46316c06687dd17520d14020870b0f3a13443ef812a804f1eb436e8027001232b43d840278f5a1b74004845b083e009c09d8782804f107c22d800905920bf40a38c5b075208ec2df82f101e6291c1928ccd0f42251c198879d022a0ea411d8a1d015e0204022850d004e1e7209dc6630c9e04ea08ac5cd0c1903e658c882c81b3021c045871a811b14bc587820901f1006629d808c80131ebc00480d9022a07943d2801918b5079617e8cd10f4906062d98429016e303208ac0d90012045462d81e500da06020f2c06d0f45060638f83a71789045606c8115052e060416687651432049e04e8679072d045e2d9865308c607b4667411581b20bf40a48009022e0454113871e822f07942f2811702320b846328127013a19e41cb87aa822f045c39041e583f2089c54d86e903ca1f2a113c1190f8e087e1d38b9683f31c9c54d871e822b10c42cb80cd07be042c42b811483db108c2c984e30ba100662cb801883cb2e5450682d90f19045e35f86ff070e1c9a00ccaa900310386107898281b3045c00480d902822b043d240d9822e038422d81e501b22dd41db87b10387332c3d040d983ca03642db80f3148e0c9421481c30dba316c3d68597103228bc18884cd06861e7402283af067a197457341c383ca1ec206cc45b085207b45ba8aff076e1ec40e1859701b22b8a0f6c22d0dba1ec416f87ad0f060ad45a1884681eb0f1c07a41e583ca116c21485b3153607b40448af70b1e30e20f2c45b078e11ac2d98a45153602242c185f7025e04c4285838308b1070e1668ccb0ee905ae665878881b303642e94117822e00243d58c5b0f4a05ac036878282d705ac1c386dc82d7039c00cc597019a0f7c5d280190ba5045e07087b11536316a08ac0190bad038600487a4811b0e4c0468c1281bf08b445640c5878e129c52c408d974211d2036c5b71531014e16280431642089a024c117197204f2004c7af00da002402481f900a603141668297079a037c046876481bf0b842d78a1901c60c8c311865f0c4a046423083c50ee610341d1843307de13243ba8325086e0d841db8114811b3394442808c818b014c0fc8049001201b414b811905c2060450b8bd90cf628e416687630b6e0794565858903861d9a046c43119ba03ac2db862080a7012403680530646023467281e516721624266873d0cb61e72046c06d0012014c3858323011a1e0c3ce8a19046e011c1d186f10c4d0236036800900a61c2c39e832316c616243c1879d14322adc0e1405384ba07e4036805302320b843d5862b142e0f8c33c84370bbe177404e84e515b6038406f8081142e19ec32f8529079a02343d08b130f3a)))) (q (q (q (ReplayFast.packedGroup 6 0x7d44a082eb05de1d64237878c83eb1ba417782ec827b12240ad811d8a36303a078c0f105d6047436e40f180a6250405540918dba1cf41148043012102fe36e87af017e1e0a055c05301e204f411080aa83cf24ac48b85c7126502ae50786850c2202ac39e413d8d8e08cc05786d5076a01ec494413585de0c1a078c0f1026a04f439482cb045227c209ec0f1026a1cf4112821c826b1b1c2de86c104461b32078c0f1026a0bbc3d841358dba03c4175811c81e3014c07887af15c21ec2078c6dd01e2047620b87830cce1cf2078c053060e03c436e4091941e30ec04840ff8d1230ec57940f18442283c342861115e603c4055873a81e3035c3ce40af81160e6c1128c988157010c048c3a7015d014e3d68231023a03c4055823d012205445f986850c2219fc34a86dd07620b1415f805301730a543c14053882e02ac08e8bf30cfa185c05c846d00a502465f9867f0d2a1a143088151047a04f417780f3004e16fc153825302a208f4167821b091214a42998c0f193e1b8c2528a4d012207d43e140f181720ec407880ff16be19f430b82b719a61cf207fc24b0d9d03c609a811c80a705441778a1f10aa02f4294823d08d61e0406e853301fe2bac3cf80410f360cac22a87ed17e232741a884e901e224645808052827b08c41d882bf0a52327c0408272826b0bbc02887db180502e61d8811d15361e94629867f0d2a0bbc1838221015626442948c3d056a1584266813507d502ae08e83b117e61b7405c80ab0f060af40f340ab8d0a18443af80ab0102300a05cc11d0f5e0bbc2d98a9b18120c1c3d284570442102c13a8081027a0fdc05c8bd30bb10b3e2498adf0ada143c28181f6856b283c33f869505de264415a83070a52174c11084cd074e158214aca0f082e16a435285890cfa19d415e8843099a0a520aec01d02b90b1e1fd82c685932d3438941398272295a0b9c5b102e50a2e39482430eb903b614580ec858f0fc42ec416384ba058a15bc78b0bf21cc20fac1590512006c0fa424b8dce214c362421d80860b2c45a85cf1211086e1d88231057d04763d682310f5a0adc3af86dd141e19f4342867f0c221a5410e83b1023a30f411e815105aa0afc16282c912921e3410d8217049627644f187cf14e60ad4142411d823a0b1c398421d941e19fc34a867d0c2e0bac10e8c3d059a1f3c2fc8758859b1ebc39e83b109a62b9a164c3b1141e19fc34a86850c2219e45648531108e0b1c398823d02a20afa163ca0f07621a1430882c8843b0bac2db86dd141e0ad4342867f0c221a5416383b1059a29f411e815114aa1f1414482bf17021acc022821d116d0b361d88a0f0d0a18443ac82c9808602ba163c3b115ce13342eb842d0f3a011405742c581022a9c54542bf8ac2133437781c684cf14c413342b78f5a1b74507867f0d2a1ec4298855e856b16242cb88dd0f4909d61d88470823b047450786791592211c5dc8758823b09d437440e581ce039408e42338da608cc61d868884671b0411986d28567039c03b8a8d02150ac61e3842308790a9615c8c3084470aec11141b3986606ca14bc5d30baa0d4c1fa429387222c943d240c7879a002406180c6852316dc07582a884e3002438a42678bda16bc3c142658822030c07f422f828208ba128c9a91326029c4524247814a223a117c42b173d089e48180a3119d087e243821e80272ecc5658012843f1234292407188d217cc038403380660d5210ccc4b00af23ac02b403d835a128c10c803b897e0ffc01e803a839f07540e740df8ad2037a104c41305a501c622c80710a9d037e25c80de808f011c3da41e5902a05f425685d2837f01cc2a68a9314a206fa063c0c70d95070e0048744807700ec4ab41c18946299a0dfc4c3071106f628885f6836714442fd41a78a1e2e420b9c58f152d05be25c84c10bb10576223815d02c216542e9416b891e20aa0b3c1d50399053625c84a309f1004e00981c682770fec22785f6816305040584139804a0d2c592413380b2017421880e8821f0d4c2b4810e824715945374121895207c440a410f897206e45a94103852205ba07bc2310e21037e1c08a4281a3109c1d940b181ce089a04fc42b01ce2d22049c1d5048d004e009888a811b122c5e0408582860c2a041c0090f29017e0a286610365012e00487928093002436840278b820ac2011c151047e0702004c02305fa009c07b800905920532013c049004e1c2a024c119043e0122013c6dd0096012416f8009027619e45648ba3059e023404185a716d208b400482b7058e1e0c3d6873d0ebe017c11f89f318de009c0998949042e278c0348914810704ec34286110cf6197c33c8ac90012169c04682bf05be33bc5b48ba30ed21dac29485350a7208b406f8ac916fa177421b843b082a0204041808516261d9c1d68a130d1e02bc1b7801109320cdc30280b10869023616f813b0d0a195457d405f8192094451a402782a2009c14c8171054a0a0a029c3c7065a0eec204404b80921ec436e822d00be0bc407385bf055604ec33f86950012012c2558529098a2a4422784570bc604f42a5838519421eb45a2879c8097014c02f808d04ce0bc407385bf055605cc52a8a9f04a6054411f84ab1522150c22b804b0279023617880e70b7e0aac0b3839d085e1cf4116813b0cfa18bc00482c70f3a135c02381a680bf) (ReplayFast.packedGroup 6 0x8a40438b730c4a189c30b860f04ca03240564041801a0164017805f0082010c04f89a305961e02020c04100bf00bc366805f00b22ca401780ab013a1b62055c465148a10a406540a985761b6a04ec09d0dcd027e2328b6b0852268c41e88a716ce01744c18353032226b2040c0870596020204ec6e9057605a442382e50d3a330c358405f80b200bc35487a500be030c0218955114e2464593405f8d9a058c4d182bb0d921b6c214883919ae02bc13e80bc80b302a402c80310ef90166018802f13460ae436b404182d203b2017c00d008202d402f80b500820c245b58a45087e11942188b67013a0bec04f822f01620054017805901560d4c08d40bf82d20e5431b822a815710c414b409d948a10fc232830f08622d9c110830905aa2dac1c884431652242c23f8af7102e2eac55984f7161203445978b9b013a1c1c04580be813b04643704041808202d459486ed05d60b5404e4041801a1ebc05a842b0082039c05580c50f05032663987a4818b0aec6164041818a010437d40c5801a03140648781085611945c280cb887e317a064c0c516521bb416a804108361dfa062c0c500621ea2062c0310efa0464062400d801a0c3a062c5a90c8502fe4a58945030a250a05ec98312ee06144d140bb8912055408e40b98d760b9c36f40b580621eaa054c0310e6d0276385841b0f59021617580848103107434f407788220f5a00fc01f09e9019e03380c4809f05a417189de806300c4009870b0f5e1054027403180261c2c08c803100ee2a6c2c182d501122c342d9876d0f06038c5b082090c4a1e74572811711d61eb439e83a5055a05a458f85e680ef004c38587b100ee1e0c0938a1480ef004c385811900ee004c38587b10f5a0e945ee847480ef035c03b407d8016243a03bc7b10c621e72018c0310f4a102c027c4730cf2027404382e916961ec43c18913044222b2018c70b00270024009879480331ad40ff4013802604fc67580310032004c09f80e700120c3c4d18b290486072c4c4804f1362159c2b580bb135e26b44c181db03220a2a027c211042e260c3cb893c80830aec4d14031802604fc0738031010208f4020807711d101060208013006204fc040823d01ce044c085842504c60acc4744041802600640188081027e0884073823d039626240278a75162231843d28a170d0a184403e8041035e0384054407d942e19ec51c840b0216229c05e8abf07aa02d44c1820f127a01f447440b5835206c44bb89ad150a076419c8760809f04fc4d1823d01ce2ad467981e5017a06ec0d78977009e09a40ec82570eb602be4d1899b051a260a040c013027e0c3a027c43116221e9455f85890bae16c45c940318032004c09f80e708d600c40278245001a20f406489a301021c34057404f809e00c400c8013027e039c05a8113021628f4212825509f603540bb80b8809f00c400c8013027e039c2358b110f4a013c38680bf048a0034064c9a3130620f40c88081135902fe00c8013006204fc0738b110f4a013c05ac70d008202d2027c13f01ce28f427d804f048a00344d180af914e06944d6404f81ce04fc51e84fb021602f42368abf0b12013c13d80af0173063439c82310e5a263424b897a815f1e5c1e08398809f042c06480cb01ce044c1f98b93091e12441d58179009e323c1028682810302bc27d40318026039c09f8019086202ac6798041156a00c404080b5816a1dfc5998738816b004c09f80e717e60ec41188685016a2f7a040c2451346260c31c8977030a0032018c0e7027e10c40558cf3156a005405e846b162200c43d28a17157e1a142c48611172602043bf8c5d0ea902066798041156a0054218813f01ce11ac1d88231015a020409b80e508a2013407485b5016a0ddc2e940b5810225ec49a820f03322612057cb59097604b2027c0e7009d02ae235879707b22d9a048c899122e0694495404f826e208c1af4045891e061c5c94031879216c409984310b2216c456240198d42004e04180130032022436e80af161a013a00cc0b50f62004c36e8a0f0cfa185c20b876d01820abc16887830ebe0bac079824100621ebc04887e305861e945fd80fd099a010402281c5038e1e740b8815308422fd428687a101020062018c6dd141e19f430b8417055e1e0c07982eb0182004c06b85b701561e7415587a501a6011446e889f0062096a05ac7ad0f620ec405786dd141e0b4433f86950cf22b2400980b50ebe14c41188ae7099a02e43d782cd058608f44f840b9941e19f430b8417055e1e0c07980c105a21d7c23585b7195e0aac05c87a508460ac42eb823d14a609fc4b2896318d6287a05cca0f0cfa185c20b82af0f0616dc06088dd0b12175c216879d008a1ecc1bf40b585aa0bac13340af80261db2055c0f305d611ac21185b717620ac4155405380121dbc157877e809f283c33e8617082e0abc3c1402780121cd2009c083015e009c02980ab0486004c05c86dc8027054412184ed016a1fb4027848d0b6a0864009800503a61f3205cc0b90f5d02be02982eb1282009e02980ab048604d43d886dd0ebe02ac0298027017e2d8c27685890b2e2ab43d287830b8603741128a3b15da03fc1c8804106ba1e72013c75f04860bac079802701e2089405780ff0f421e740f681cd0926055c03d88ec81e3094c2dd40ab81e2014c0558241027a)) (q (ReplayFast.packedGroup 6 0x1c07c80d30f4a042c5788305028601140548019095a03c46588005002e025408684770922016a0aac5e302b905361a780668207064408141338266001a093c167000d04360e78006817b160424940af898205aa053c57300e902964e680ae81470024045c08b0f1d01f642e804783ae076c436403f86021cd2011c03f001d006e1d187b4803301f4004801b028e114c1db85270032008c0238171090611046384047828e149c037887b17d621dc18e8046804702f4051806f06322fac011859f0ee20942051c399182e239c46480a511c501f61db801b028e01cc09383f30905006e1db801a80732bc403a4019876e006400dc00700e6049c198895902a900661db80190ad601940b8806f0882320a00cc3b708f200e403e801b00de21ec00c826f02ed006e1db801b02ea0e2200dc405007201f40518019000a02bc60a83f300360edc2418111028d011e3da83130e8e011c46140a3876e11e4137806480fb058c0b240398072128c41f83b70146043400b8c95014e01f4518814c80fb28b403e8366821b20fc1db8094814f0edc21480650a1e0432051c1b9012b028c462815f014d00e61db806f012a00e40b44177990605d6220817188f633c424041699706323a0aac6690715029e0aa889c8147028c053416595e227320b1c509093a02e2032c38d07160fcc5f3403780ca00dc007415f82be063c46241618fa61f5422c415f831e091a04ec4b901390576234850b1755055605288968147028c0aa40a791aa029c468415b84621b620acc46706f9055e24a84b3032613620aac18f121902360ea808c80f7075403d401980321d7a003c0070ebd054e0ea821e82a30754332414f83aa06ca09fc1d5037d04f60ea81bc826f07540ba413583aa0efa099c1d502b9048e0ea812281f3075407c402380461d7a096c15f0ebd04ae135875e824f07541ba412583aa20b208ec1d502c9046e0ea863c822f0754537411383aa2052085c1d5163103fe0ea880a81fb075461a40f583aa1efa079c1d50a2103c60ea8c0081df075454340ed83aa05f2074c1d50895039e0ea8a5081cb075453640e383aa20ea070c1d50ced03760ea851280e7075403940db83e61d7a06bc1f10ebd03560ac875e81a307a43af40cf83de1d7a066c1eb0ebd032e0f1875e819305443af40c583aa0582060c1d5048902f611f875e8177075429140b983aa1492057c1ff0ebd02b60ad875e8157075428f40818102236c109891a81530c6c0ef891d125a0f4446f409f800e2f2204ec50f0925002e003800b0ebd021e4348b55106d021649988e1124102064f4895d07a2279203dca290a3e140c0b6407591e20784497406d8a2e1dfa033c1f703ba1d7a02fc26904be272a02cc48715e9015e0038a86808b06740fd875e807700ec4f181db13ed01060fe814f0ebd00ee0eb81df13cd00be01789d303b62702017c1d903c2279a00fc1db127d005646581e111ad0036003807a80170a840ee4007801a08f40408007001602d4017808517de01b42c487a50dba0be4385400b800e0204006823d007602d41878143187a0bec0a88a9b0016215448c8044800f020403a800d047a02d4003803b187a007c00a83c7083e116c592805915fe0edc353829f10b5005605d8151002a207c5618066803f00340038081187a00ec05a8151047a007c02f8014800f00ec05a800d0102015c0208b2500b2033c0034057810202d402080b5001a015c040c76d001a08f405a8081010a1c2c006823d010e030406d830705aa1872043c03b0db9020601d80b5001a08f43b68081061e050c385408198ca0c1c16a86dd0182187201dc03b0169019e61f81d31415017e006823d02a22b0c5388c0e802b0a2414284a1053a0a6c14c801515d10166592845b02a208f457f80cd0ade22ba02bc23d003f054400f400788b6107c0a888550fba0c340038b2b05921fb2022c23d0b662fc44758b808017001c005823d0b66015c5f84041801a0544022823d061e05140bf8a4f12322fc45c0801509de00340a8823d0d7229045388b92803f116c20f8041000a007a027c19b13f625aa020c45b08ca033403384f48077003411e802f828a0c3a006c73d001a02d40a1802f0082013c5f7858900761e945f6870a807710a409285b70bb22fbc0a28465078e116c036817301ea0b040cb8241060a00ec077404f801a02d40a1870b0082046402180810f5d010600680b5028a1b72017c00d016a050c0a2802f04820c1402c80410852017a020c059005e0c140a18145009e01043868043117e23041658b4680b300bc18284c70e06013e01783050286051402780590efe010c04386fa80b305140a1802f060a0a94027c04f0d9900be0a28059028a00bc3668229015227c202fc05f013a09043bf8043060a050c0a28465010e1c04298809f01561f9c46080ad16ce22c2056c185041a22a40f188b2815701744778beb146230542a68930813f050c0a288bf13fa01744778beb14621532043c0db010e2dcc31286270c2e183c132829317a9027623282b910fa2d9c618405f8d9e05a405c812a80b310a4114846513e221d45b3818319da22ec477801700f22452027cc310576013c35e402f8452010c0a18145005e27c445d82cb11de2fac5de86fc80831b9404e86ce805f0ae44f8400d801a01043ff80b5005e1b7438580db0086) (ReplayFast.packedGroup 6 0x51c08a81108003013441c8019079204ec11a849f0c8a027463d802300fa032400081c0809b10a400c8504808f2a240a3403f8032110c0c08baa806f00642d98429000e00dc05b807a806f001c0a8803a805b0534011c50f0a06019a00fc4690262053425e84a302d9006e3c987350ef61e3c04580be80330cec01184790b6600b40a585830112026c2ae801b000e000c0a88af1003e011400c8438803709c400d87b70232023a016c47f0f29008e2d98aca802300444078af101ad00461e3800106420044628880080232234067801103b62172008c0cf003a191c03481d101c612240898022801f08b411887b880031c3c000800701050006027800104f60a041fc83f1001e00ac1ad8121002100ae25180fe8023013c0008281001e2bc413d83fb07fa20343fd87fd10022024008885d0c8e0aa43f9828d00da2d741b5878b1006171c2ba8804801f2bc4000800f01f2004e40481df0fed003e1f88001001e0fe41ad8af1011a217401083cb164606ac5f48090801f2bc4046885d07f20fc4076835700ae0262000c04f07f20fec1fe83f1010e12b413e801300020d6c51f800f005620fc403813500fa218c0d684f100060fa415486db18b21b42015c0130fee0fc41fc800106ae0d6c2ba81b70182003a008c1db1011003e02780c9000e021c1fe8001147e004c0078aa510c60fa4024400f887e114400383fd000228fc227844d0ffa1fbc0b080fb0091000600980010242003c06d87f6801f021c0098001024212b41fc83fb07e204dc07681ab06aa2114091886f09961aac108885c8003004c04384ad0002044c007807c8003004c000885d0196003e41f87f680030cd402780870026032400b827d0b1209741e1800f154a13cc43188370fa221a4430886d103a02cc008849900c60724319863b0cb20004126824f062e00b4015828f0afe0f3c1b4811f174d003e12e87ef1012047c1e3800700121e441e58a370da20134007806104d9004e0278221006e004c42e809709e6028402380c9007e0d4c027885d0442011c0648007015a0c0441040ad84521cd201fc2210142011c279803f040620a201fc00707f20fec1fe83f1007e080c30140a183ae036a04bc04f010e09f4009885d006e08841e383fb07fa1ff43f78045011a0c0400180c90f221cd4061809703421b441548805009a0ffa009c037010e12b41fc83fb07e220fc3fe801310121aac0668ca3026e0d540d581230995004e400804f03be0324009836b1005004e0ef800706020d4c402855b0342070c1dc87430fe2004c0a44037809e1144227844d07f20ff421f83f106b60d5c51f8037107e1ff43f78161033e0c0407d80571012077c00380c90d85015e2b78520806f113c228804f10ba0ff451f844d087e075c06480370ffa1fbc0b0819f01f61b0201bc04f10ba075c06a80c9000e021c1f883f906ae0d6c25683cb01b6039402b8037040202840eb800702362122050c19f060204e43a24057809e21740eb80c90fce075c00383f907f60ff41f8820300ae180a043c0a1010e042c41f885d10e6013c0eb80db015a032400e83f907e202e41ad83570fca039442e81d7000e0f2c101882f006e046c42740b98142021c085883f10ba21cc27980b88143042c57880ce810f042c050808715e2001c07840a1821620fc42e801d009e0fe41f880a103ae001c06d80c9015a080c41384f301a20d5a09cc23b04721d1a068c3cb07f20fc4279803706b61f8442580e502350286085883f10ba007402781d7000e036c06480ad01a20f4405084f30be902861e583f907e20d6c1ab87d901ca02844098037106a046e0c58c4f0e8d0346085804f01b6034406480ad023613cc42e82031061046e00383c707f20fc41ad835701ca046c11b82390f71046e3a0823b0e99025e3fe81a10312201404b87f282170f1c40687a50fde0f4440040f1878e00243dd40e58ad2137428a404f878e0f2c63b83c907960964027876c8173080c4174099911a077c43a40918fee1fcc10387ea811b075c3fb403f834200fa02bc19f007d00c60db85d88007015c00680070236000c2b381948007001c0068057032a015c0068907000e003402b80f10236027c1828243021630a405c80c50006001404c8507011a15c4090857301f2039404881f903ce001401887a9028621ec2ce80d911b208544694091850e2c9401880910e6d02660a9817b0ae20374090857306b203945f18aad0b2e09f45c182a3013204e40ae821118a2247a0aec227112904e647a88f711f2224c0d2858a8237001c02b809f001a046c18281948237001c085811700ae00344838931042a246a078c05701e1042e00384a900ae0034621402387fa0fe41e58022803f217c0f0801f10bd03e62548021018903ce23283c708b601fa05dc075000e02ec01cc039000d01d603a809e81c300bc00340818a1212a405c40758b8a01d4040800715e2029e07781948103001c5788045010219a42bb4081828a001c57880a5027204943d28045024e2b0c0548c3f09fd01d61218007010203a4040800715e205142e280a700ea142408d80b9187e09dc608876c814f001c57880a7164902061828243000e2bc40a185c501e2037409287a50d02023407284a913c20384062827b10f60202078c00715e2310a03fc07301e601fc27f405b99060edc04d4019828a))) (q (q (ReplayFast.packedGroup 5 0x1554493401583be24ba007c0dd01da005c02e80550772109c019400b8c5a192419c851702ad0006001800f0032100c23f80070002002c070807301c629e4334838f002a02ec06c400f8032001c57885b90002027c0a2800f060e011427f811d01e61a2c011401980321224093801d800e000c5788680803300640038af108fe11e404d800100ea0364001800711ae076c00e88ce8033001c00f8019004e19a401d4027827a00ea011cc3f050d007e05581170bc617da00ec0070cd204f200dc681000d0066001800f800e027c1828af1029e1a02000c4290b660064000800f000e03040a88031121601ec017400f885216cc0008019049200c400780231756151441c854715b2242c2ec8bcb017a32240b9801d16d6006c154876d04c2034c0a08046803b16cc2148001003209240118bab001e242c41c85450a8e2b6463d80bd0062056400d876d00be2bf200dc01f020e09843b6400f803210a4000824900462eac0d18059153a024c41c85b308d2009c084801b0162003c098801d087e116c01f840902de168452d8a4301921a44020401b8492006c179814716a22ce40758c8912fd009e2148483179e0ef2011c5b30bc2178c3eb85d8801f10a4000800f107200642d98469153a2eac098812f00b2068c5038011058e31f463d809d0a920a0c2248040803b000400c82490b6610a45e7401b83761762007c5b302521762000c839003216cc2148469006e0134000843f0886116c54e8bab05aa003c2c88595179600b464285d9034e00f4022801d15e2308403c80c900462a44004801a80470bcc148814711de009c05180490086226a007c00108862eac02688390046003c07e8a1b025600142a7400f885216cc011804f0002116c0268443175602bc54e843f003211a40078045148600d4025404f992a1762025c09508ee0412023c009009609c43468784806b0e140378034801f10a42d985d9004606b4278800108b6008c00e807904c620e46428443153a00dc2c48019009e29740288047001e031c0ad8077082219b4303823100a5013e16a82f30522011c0078009018e056c08080f6808f09e43b64023809a0004221802d175500060268001005a01340008067014a01a45d585e303a5000621485b30002176200fc5830262051a000c839095a0004214847b009a00642348bd3003e13840b68adf0046011400e806b00f1008e0d3837b00e1007e00f8839095a10a423d804d003216cc16080fd025a123c0b684df034e037c518401f907212b42c88429006e0134522847b00020a04011849317a612e400f8469008e12f2011cbd3091a178c0aa816d025e043c04e8045003a) (ReplayFast.packedGroup 3 0x494000801f095a09f42cd8ac3018a00140098305039e2d945a38900802704340224011800e03a4006c00d0022004c18288e88027005c05a8013014e001a00bc0010169004e003804500e6004c232807f061e11dc0a180170f5a04fc01181ad003201bc6414017808a15e401380ed0095004600380b508ca0c241838011036e06d412187ad001a0074071866901de03cc03f8477004a019400b83590f81002e48b8007125e2484495889911fa00a400588e902060c1448d402780e601bc073805a8047008c5028a030aae27d2011c55913ee15542ad89f8803f1db41688006802b005448a4019841623ca00bc9251246)) (q (ReplayFast.packedGroup 2 0x37402280f901ea0212002c09f016a0514003800d01ba0494000808101821e9400380dd000a02a40108c3f018a12240094005800e12b456180c5000a004a005c007001a0304000c0b5013e001c00680dd003e04940a287a5001e000c5788001002a0214340827b0c8e00ac0054001800601d40a1800701ba) (ReplayFast.packedGroup 1 0x90f2a000c01c8011000600040068133003500060038af1016a001c00680dd024a1e9400080050016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16188 : (runProg 6 (evenMask 217) (s16188,get4 s16188 0) p16188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h62 h64 h72 h78 h87 h92 h93 h102 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4545 u29 29) u62 62) u93 93) u126 126)
  have u81 := (R (R (R (R Z4546 u29 29) u62 62) u93 93) u126 126)
  have u33 := (R (R (R (R Z4547 u29 29) u62 62) u93 93) u126 126)
  have u97 := (R (R (R (R Z4548 u29 29) u62 62) u93 93) u126 126)
  have u14 := (R (R (R (R (R Z5146 u29 29) u62 62) u78 78) u93 93) u126 126)
  have u38 := (R (R (R (R (R Z5730 u29 29) u62 62) u93 93) u102 102) u126 126)
  have u6 := (R u38 (R u14 (R u8 Z262 8) 14) 38)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s16188 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6074 u6 6),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u23 Z1149 23),(R (R Z7836 u64 64) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u107 Z2237 107),Z3321⟩,⟨⟨Z300,(R (R Z6626 u64 64) u128 128),Z300,Z300⟩,Z1353,(R Z2485 u128 128),Z3762⟩,⟨⟨(R Z588 u16 16),(R Z6963 u6 6),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u30 Z1636 30),(R u49 Z2693 49),Z5257⟩,⟨⟨Z989,(R Z7317 u16 16),Z989,Z989⟩,Z2032,(R u113 Z2928 113),(R (R Z5660 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6130 u92 92),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1201,(R u107 Z2270 107),Z3460⟩,⟨⟨(R u8 Z359 8),(R Z6767 u16 16),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1404,(R u113 Z2551 113),Z3860⟩,⟨⟨(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R (R (R Z7021 u6 6) u64 64) u128 128),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46)⟩,(R Z1781 u97 97),(R Z2783 u102 102),(R (R Z5305 u62 62) u126 126)⟩,⟨⟨Z1007,(R (R Z7360 u16 16) u92 92),Z1007,Z1007⟩,(R u38 Z2061 38),(R Z2997 u126 126),(R (R (R (R Z5736 u29 29) u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z6348 u64 64) u128 128),Z141,Z141⟩,Z1242,(R u109 Z2315 109),Z3572⟩,⟨⟨(R u14 Z471 14),(R (R Z6862 u64 64) u128 128),(R u14 Z471 14),(R u14 Z471 14)⟩,Z1427,(R u113 Z2612 113),(R (R Z4941 u29 29) u93 93)⟩,⟨⟨Z810,Z7078,Z810,Z810⟩,Z1863,Z2818,Z5376⟩,⟨⟨Z1038,(R (R Z7422 u64 64) u128 128),Z1038,Z1038⟩,(R (R Z2101 u72 72) u102 102),(R u107 Z3045 107),Z5798⟩⟩,⟨⟨⟨Z194,Z6450,Z194,Z194⟩,(R u30 Z1312 30),(R u45 (R u43 Z2394 43) 45),Z3680⟩,⟨⟨(R u43 Z530 43),(R (R (R Z6916 u6 6) u64 64) u128 128),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1582,Z2663,Z5015⟩,⟨⟨(R Z932 u81 81),(R Z7228 u92 92),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1890,(R Z2865 u64 64),Z5478⟩,⟨⟨(R u30 Z1113 30),Z7574,(R u30 Z1113 30),(R u30 Z1113 30)⟩,(R u43 Z2212 43),(R u109 Z3143 109),Z6002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6086 u6 6),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1155 23),(R (R Z7850 u64 64) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u107 Z2241 107),Z3392⟩,⟨⟨(R u8 Z309 8),(R (R Z6688 u64 64) u128 128),(R u8 Z309 8),(R u8 Z309 8)⟩,(R (R Z1359 u92 92) u94 94),(R u113 Z2507 113),Z3771⟩,⟨⟨Z596,(R (R Z6972 u6 6) u92 92),Z596,Z596⟩,(R (R (R Z1674 u92 92) u94 94) u128 128),(R u113 Z2714 113),(R (R Z5263 u29 29) u93 93)⟩,⟨⟨Z994,(R (R (R Z7331 u16 16) u64 64) u128 128),Z994,Z994⟩,Z2044,Z2946,(R (R Z5691 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6150,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u23 (R u8 Z1207 8) 23),(R u107 Z2274 107),Z3465⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R Z6792 u64 64) u128 128),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,(R Z1410 u92 92),(R u113 Z2555 113),Z3875⟩,⟨⟨(R Z748 u16 16),(R (R (R Z7026 u6 6) u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u43 Z1792 43),Z2787,(R (R Z5316 u29 29) u93 93)⟩,⟨⟨Z1016,(R Z7386 u16 16),Z1016,Z1016⟩,(R u38 (R u8 Z2065 8) 38),(R u43 Z3009 43),(R (R Z5744 u29 29) u93 93)⟩⟩,⟨⟨⟨Z161,(R Z6362 u92 92),Z161,Z161⟩,(R (R Z1252 u72 72) u87 87),(R u109 Z2320 109),Z3613⟩,⟨⟨Z488,(R (R Z6885 u6 6) u16 16),Z488,Z488⟩,Z1432,(R u113 Z2617 113),(R (R Z4980 u29 29) u93 93)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z7117 u64 64) u128 128),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,Z1873,(R Z2835 u87 87),Z5387⟩,⟨⟨(R (R Z1067 u17 17) u29 29),(R (R Z7433 u64 64) u128 128),(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,(R u109 (R u107 Z2140 107) 109),(R Z3075 u64 64),(R (R Z5860 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6466,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u30 Z1318 30),(R u109 (R u107 Z2420 107) 109),Z3708⟩,⟨⟨(R u107 Z547 107),(R (R (R (R Z6931 u6 6) u16 16) u64 64) u128 128),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u23 Z1592 23),Z2670,(R (R Z5056 u62 62) u126 126)⟩,⟨⟨(R u23 Z941 23),(R Z7255 u92 92),(R u23 Z941 23),(R u23 Z941 23)⟩,(R u38 Z1949 38),Z2872,(R (R Z5601 u29 29) u93 93)⟩,⟨⟨Z1127,(R (R Z7632 u64 64) u128 128),Z1127,Z1127⟩,(R u43 Z2222 43),(R Z3234 u64 64),(R (R Z6028 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z6100 u6 6) u64 64) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u23 Z1161 23),(R u43 Z2246 43),Z3399⟩,⟨⟨Z341,(R (R Z6715 u6 6) u16 16),Z341,Z341⟩,Z1365,(R u113 Z2515 113),Z3826⟩,⟨⟨(R Z615 u92 92),(R Z6979 u6 6),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1731,(R u113 Z2725 113),Z5273⟩,⟨⟨Z998,(R Z7340 u16 16),Z998,Z998⟩,Z2049,Z2976,(R (R Z5711 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6166 u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 (R u8 Z1211 8) 23),(R u107 Z2278 107),Z3517⟩,⟨⟨(R u1 Z408 1),(R (R Z6805 u64 64) u128 128),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1417,(R u49 Z2576 49),Z3883⟩,⟨⟨Z756,(R (R (R Z7035 u6 6) u64 64) u128 128),Z756,Z756⟩,(R u107 Z1828 107),(R u23 Z2796 23),(R (R Z5361 u62 62) u126 126)⟩,⟨⟨Z1022,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1022,Z1022⟩,(R u8 Z2069 8),(R u107 Z3028 107),(R (R (R (R Z5752 u29 29) u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨Z181,(R (R Z6400 u64 64) u128 128),Z181,Z181⟩,Z1283,(R u109 Z2324 109),Z3617⟩,⟨⟨(R Z507 u78 78),(R Z6889 u6 6),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u30 (R u14 Z1536 14) 30),Z2645,(R (R Z5002 u29 29) u93 93)⟩,⟨⟨Z920,(R (R Z7178 u16 16) u92 92),Z920,Z920⟩,Z1880,(R Z2839 u87 87),Z5408⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R (R (R Z7452 u64 64) u92 92) u128 128),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,Z2175,(R Z3099 u128 128),Z5907⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6484,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1323,(R (R Z2457 u16 16) u46 46),Z3719⟩,⟨⟨(R u107 Z556 107),(R (R (R Z6945 u6 6) u64 64) u128 128),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1617,Z2674,Z5203⟩,⟨⟨Z970,(R (R Z7297 u16 16) u92 92),Z970,Z970⟩,Z2017,Z2879,(R (R Z5615 u62 62) u126 126)⟩,⟨⟨Z1134,(R (R (R Z7651 u64 64) u92 92) u128 128),Z1134,Z1134⟩,(R u107 Z2226 107),Z3248,(R (R Z6038 u6 6) u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6116,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u23 Z1166 23),(R u43 Z2250 43),Z3439⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z6730 u6 6) u64 64) u128 128),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z1397,(R u49 Z2528 49),Z3842⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z7012 u6 6),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1772,Z2764,Z5294⟩,⟨⟨Z1002,(R Z7351 u16 16),Z1002,Z1002⟩,(R u8 Z2056 8),Z2992,(R (R Z5720 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6244 u16 16),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u8 Z1220 8),(R u45 Z2310 45),Z3553⟩,⟨⟨(R u65 Z440 65),Z6824,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1421,(R u113 Z2602 113),Z4921⟩,⟨⟨Z773,(R Z7062 u16 16),Z773,Z773⟩,Z1853,(R u23 Z2805 23),(R (R Z5369 u29 29) u93 93)⟩,⟨⟨Z1031,Z7406,Z1031,Z1031⟩,Z2092,(R u107 Z3037 107),Z5775⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6432,(R Z190 u72 72),(R Z190 u72 72)⟩,(R (R Z1305 u81 81) u93 93),(R u109 Z2328 109),Z3635⟩,⟨⟨Z512,(R Z6898 u6 6),Z512,Z512⟩,Z1578,Z2651,(R (R Z5008 u29 29) u93 93)⟩,⟨⟨Z926,Z7200,Z926,Z926⟩,Z1886,Z2847,(R (R Z5417 u62 62) u126 126)⟩,⟨⟨(R u30 Z1100 30),(R (R Z7511 u64 64) u128 128),(R u30 Z1100 30),(R u30 Z1100 30)⟩,Z2202,(R (R Z3103 u92 92) u128 128),Z5962⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z6546 u92 92),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,Z1327,Z2479,Z3758⟩,⟨⟨Z573,(R Z6954 u6 6),Z573,Z573⟩,(R Z1623 u87 87),Z2678,(R (R Z5245 u62 62) u126 126)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R Z7307 u16 16),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,Z2022,(R Z2892 u128 128),(R (R Z5645 u62 62) u126 126)⟩,⟨⟨Z1144,(R (R Z7686 u64 64) u128 128),Z1144,Z1144⟩,(R u107 Z2232 107),(R Z3260 u128 128),(R Z6056 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6078 u6 6),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1151 23),(R (R Z7845 u64 64) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u107 Z2238 107),Z3324⟩,⟨⟨(R u23 (R u8 Z303 8) 23),(R (R Z6628 u64 64) u128 128),(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,(R (R Z1354 u92 92) u94 94),(R Z2486 u128 128),Z3763⟩,⟨⟨(R Z590 u16 16),(R Z6965 u6 6),(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2708 113),(R (R Z5258 u29 29) u93 93)⟩,⟨⟨Z990,(R (R (R Z7319 u16 16) u64 64) u128 128),Z990,Z990⟩,Z2034,(R u113 Z2934 113),(R (R (R (R Z5661 u29 29) u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6132 u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u23 Z1202 23),(R u107 Z2271 107),Z3462⟩,⟨⟨(R u8 Z360 8),(R (R Z6769 u16 16) u92 92),(R u8 Z360 8),(R u8 Z360 8)⟩,(R Z1407 u92 92),(R u113 Z2552 113),Z3861⟩,⟨⟨Z724,(R Z7022 u6 6),Z724,Z724⟩,(R (R Z1782 u97 97) u102 102),(R (R Z2784 u102 102) u126 126),(R (R Z5308 u62 62) u126 126)⟩,⟨⟨Z1008,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1008,Z1008⟩,(R u38 (R u8 Z2062 8) 38),(R Z2998 u126 126),(R (R Z5738 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z6352,(R u8 Z158 8),(R u8 Z158 8)⟩,Z1245,(R u109 Z2316 109),Z3575⟩,⟨⟨(R u14 Z472 14),Z6863,(R u14 Z472 14),(R u14 Z472 14)⟩,Z1429,(R u113 Z2613 113),Z4942⟩,⟨⟨Z813,(R (R Z7081 u64 64) u128 128),Z813,Z813⟩,Z1866,Z2821,Z5377⟩,⟨⟨(R Z1039 u92 92),(R Z7424 u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z2102,Z3047,(R (R Z5812 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6454 u92 92),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u30 Z1313 30),(R u45 (R u43 Z2395 43) 45),Z3684⟩,⟨⟨(R u43 Z531 43),(R (R Z6920 u6 6) u16 16),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u23 Z1589 23),Z2665,(R (R Z5040 u62 62) u126 126)⟩,⟨⟨(R Z933 u81 81),Z7232,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u45 (R u38 Z1892 38) 45),Z2867,(R (R Z5587 u29 29) u93 93)⟩,⟨⟨Z1122,(R (R Z7577 u64 64) u128 128),Z1122,Z1122⟩,(R u43 Z2213 43),(R u109 Z3145 109),Z6020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6092 u6 6),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z1158 23),(R u43 Z2243 43),Z3393⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z6692,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,Z1360,(R u113 Z2508 113),Z3773⟩,⟨⟨(R Z612 u92 92),(R Z6975 u6 6),(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1675 u94 94) u128 128),(R u113 Z2718 113),(R (R (R (R Z5266 u29 29) u62 62) u93 93) u126 126)⟩,⟨⟨Z995,(R Z7332 u16 16),Z995,Z995⟩,Z2046,Z2962,(R (R Z5705 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6152,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z1208 23),(R u107 Z2275 107),Z3467⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z6794,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,(R Z1411 u92 92),(R u113 Z2556 113),Z3880⟩,⟨⟨(R Z749 u16 16),(R (R (R Z7030 u6 6) u64 64) u128 128),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u107 Z1815 107),(R u23 Z2791 23),(R (R Z5341 u29 29) u93 93)⟩,⟨⟨Z1018,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1018,Z1018⟩,Z2066,(R u43 Z3011 43),(R (R (R (R Z5745 u29 29) u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨Z175,Z6374,Z175,Z175⟩,Z1254,(R u109 Z2321 109),Z3614⟩,⟨⟨Z499,(R Z6886 u6 6),Z499,Z499⟩,Z1433,Z2626,Z4981⟩,⟨⟨(R Z828 u72 72),(R (R (R Z7136 u64 64) u92 92) u128 128),(R Z828 u72 72),(R Z828 u72 72)⟩,Z1875,(R Z2836 u87 87),Z5389⟩,⟨⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R Z7443 u64 64) u128 128),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,(R u109 (R u107 Z2141 107) 109),(R Z3077 u64 64),(R (R Z5868 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6476,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u30 Z1319 30),(R u109 (R u107 Z2421 107) 109),Z3710⟩,⟨⟨(R u107 Z548 107),(R Z6933 u6 6),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1604,Z2671,(R (R Z5197 u29 29) u93 93)⟩,⟨⟨(R u23 Z943 23),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u23 Z943 23),(R u23 Z943 23)⟩,(R u38 Z1955 38),Z2873,(R (R Z5604 u29 29) u93 93)⟩,⟨⟨Z1128,(R Z7633 u92 92),Z1128,Z1128⟩,(R u43 Z2223 43),(R Z3235 u64 64),(R Z6030 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6102,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u23 Z1162 23),(R u43 Z2247 43),Z3432⟩,⟨⟨Z344,(R Z6717 u6 6),Z344,Z344⟩,Z1383,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3828⟩,⟨⟨(R Z616 u92 92),(R Z6980 u6 6),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u38 Z1742 38),(R u113 Z2726 113),Z5274⟩,⟨⟨Z999,(R Z7341 u16 16),Z999,Z999⟩,(R u38 Z2051 38),Z2986,(R (R Z5713 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6168 u64 64) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u8 Z1213 8),(R u45 Z2306 45),Z3521⟩,⟨⟨(R u1 Z414 1),(R (R Z6817 u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1418,(R u49 Z2579 49),Z3884⟩,⟨⟨Z758,(R (R (R Z7036 u6 6) u64 64) u128 128),Z758,Z758⟩,(R Z1833 u97 97),(R u23 Z2797 23),Z5362⟩,⟨⟨Z1025,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1025,Z1025⟩,Z2080,(R u107 Z3031 107),Z5757⟩⟩,⟨⟨⟨Z187,Z6404,Z187,Z187⟩,Z1284,(R u109 Z2325 109),Z3618⟩,⟨⟨(R Z508 u78 78),(R Z6893 u6 6),(R Z508 u78 78),(R Z508 u78 78)⟩,(R (R u30 (R Z1541 u29 29) 30) u62 62),Z2646,(R (R Z5003 u29 29) u93 93)⟩,⟨⟨Z921,(R Z7186 u16 16),Z921,Z921⟩,Z1882,Z2840,Z5411⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z7485 u64 64) u128 128),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,(R Z2176 u46 46),(R (R Z3100 u92 92) u128 128),(R Z5954 u6 6)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6486,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u30 Z1324 30),(R (R (R Z2458 u16 16) u46 46) u64 64),Z3733⟩,⟨⟨(R u107 Z557 107),(R Z6947 u6 6),(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1619 u87 87) u93 93),Z2675,Z5204⟩,⟨⟨Z971,(R Z7302 u16 16),Z971,Z971⟩,Z2018,Z2882,(R (R Z5623 u62 62) u126 126)⟩,⟨⟨Z1140,(R (R Z7666 u64 64) u128 128),Z1140,Z1140⟩,(R u107 Z2228 107),Z3252,(R Z6046 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6120,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u23 Z1167 23),(R u43 Z2251 43),Z3451⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z6732 u16 16),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,Z1398,(R u49 Z2530 49),Z3854⟩,⟨⟨(R u109 Z657 109),(R (R (R Z7015 u6 6) u64 64) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,(R (R Z1778 u97 97) u102 102),Z2773,Z5295⟩,⟨⟨Z1003,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1003,Z1003⟩,(R u8 Z2058 8),(R Z2993 u126 126),(R (R Z5722 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6284 u16 16),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u8 Z1221 8),(R u45 Z2311 45),Z3557⟩,⟨⟨Z455,(R (R Z6828 u64 64) u128 128),Z455,Z455⟩,Z1422,(R u113 Z2603 113),(R (R Z4926 u29 29) u93 93)⟩,⟨⟨Z775,(R Z7065 u16 16),Z775,Z775⟩,Z1858,(R u23 Z2807 23),(R (R Z5370 u29 29) u93 93)⟩,⟨⟨Z1034,(R (R Z7410 u64 64) u128 128),Z1034,Z1034⟩,(R Z2096 u102 102),(R u107 Z3041 107),(R (R Z5777 u62 62) u126 126)⟩⟩,⟨⟨⟨Z191,Z6440,Z191,Z191⟩,(R (R Z1306 u81 81) u93 93),(R u109 Z2356 109),Z3653⟩,⟨⟨(R u43 Z519 43),(R (R (R Z6900 u6 6) u64 64) u128 128),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1579,Z2659,(R (R Z5009 u29 29) u93 93)⟩,⟨⟨Z927,(R (R Z7201 u64 64) u128 128),Z927,Z927⟩,Z1887,Z2853,Z5431⟩,⟨⟨(R u30 Z1104 30),(R Z7526 u92 92),(R u30 Z1104 30),(R u30 Z1104 30)⟩,Z2203,(R (R Z3104 u92 92) u128 128),Z5974⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z6560 u92 92),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,Z1341,(R Z2482 u128 128),Z3759⟩,⟨⟨Z579,(R Z6956 u6 6),Z579,Z579⟩,(R (R Z1624 u87 87) u93 93),Z2679,(R (R Z5247 u29 29) u93 93)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R Z7308 u16 16),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z2025,Z2893,(R (R Z5653 u29 29) u93 93)⟩,⟨⟨(R Z1145 u94 94),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u107 Z2233 107),(R Z3261 u128 128),(R Z6058 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6082 u6 6),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1152 23),(R (R Z7847 u64 64) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u107 Z2239 107),Z3325⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z6664,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,(R (R Z1355 u92 92) u94 94),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3764⟩,⟨⟨(R Z591 u16 16),(R Z6967 u6 6),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1659,(R u113 Z2712 113),(R (R Z5259 u29 29) u93 93)⟩,⟨⟨Z991,(R Z7320 u16 16),Z991,Z991⟩,Z2041,(R u113 Z2937 113),(R (R Z5670 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6140,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u23 (R u8 Z1204 8) 23),(R u107 Z2272 107),Z3463⟩,⟨⟨(R u8 Z363 8),(R Z6777 u16 16),(R u8 Z363 8),(R u8 Z363 8)⟩,(R Z1408 u92 92),(R u113 Z2553 113),Z3863⟩,⟨⟨(R Z746 u16 16),(R Z7023 u6 6),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1784,(R (R Z2785 u102 102) u126 126),(R (R Z5310 u62 62) u126 126)⟩,⟨⟨Z1009,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1009,Z1009⟩,(R u38 Z2063 38),Z2999,(R (R (R (R Z5741 u29 29) u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z6354,(R u8 Z159 8),(R u8 Z159 8)⟩,(R (R Z1250 u72 72) u87 87),(R u109 Z2317 109),Z3578⟩,⟨⟨(R u14 Z477 14),(R (R Z6873 u64 64) u128 128),(R u14 Z477 14),(R u14 Z477 14)⟩,Z1430,(R u113 Z2614 113),(R (R Z4950 u62 62) u126 126)⟩,⟨⟨Z822,(R (R Z7094 u64 64) u128 128),Z822,Z822⟩,Z1867,Z2827,Z5378⟩,⟨⟨(R Z1040 u92 92),Z7429,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u45 (R u43 Z2103 43) 45),Z3052,(R (R Z5816 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6456 u92 92),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u30 Z1314 30),(R u109 (R u107 Z2409 107) 109),Z3688⟩,⟨⟨(R u107 Z542 107),(R (R (R Z6922 u6 6) u16 16) u92 92),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u23 Z1590 23),Z2668,(R (R Z5052 u62 62) u126 126)⟩,⟨⟨(R Z934 u81 81),Z7235,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u109 Z1930 109),Z2869,(R (R Z5596 u62 62) u126 126)⟩,⟨⟨Z1124,(R (R Z7617 u64 64) u128 128),Z1124,Z1124⟩,(R u43 Z2214 43),Z3211,Z6022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6094 u6 6),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1159 23),(R u43 Z2244 43),Z3394⟩,⟨⟨Z315,(R (R Z6698 u64 64) u128 128),Z315,Z315⟩,Z1362,(R u113 Z2511 113),Z3789⟩,⟨⟨Z613,(R Z6976 u6 6),Z613,Z613⟩,(R (R Z1676 u92 92) u128 128),(R u113 Z2719 113),(R (R Z5267 u29 29) u93 93)⟩,⟨⟨Z996,(R (R Z7333 u16 16) u92 92),Z996,Z996⟩,Z2047,(R Z2968 u62 62),(R (R Z5707 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6160,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 (R u8 Z1209 8) 23),(R u107 Z2276 107),Z3506⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z6796 u92 92),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,Z1415,(R u113 Z2557 113),Z3881⟩,⟨⟨Z750,(R Z7032 u6 6),Z750,Z750⟩,(R u107 Z1819 107),(R u23 Z2794 23),(R (R Z5352 u29 29) u93 93)⟩,⟨⟨Z1019,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1019,Z1019⟩,(R u8 Z2067 8),(R u43 Z3016 43),(R (R (R (R Z5748 u29 29) u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨Z176,Z6392,Z176,Z176⟩,(R (R Z1275 u17 17) u29 29),(R u109 Z2322 109),Z3615⟩,⟨⟨Z501,(R Z6887 u6 6),Z501,Z501⟩,(R u30 (R u14 Z1531 14) 30),Z2628,(R (R Z4991 u29 29) u93 93)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z7173 u16 16),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,Z1876,(R Z2837 u87 87),Z5404⟩,⟨⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R Z7448 u92 92),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,Z2155,(R Z3078 u64 64),(R (R Z5869 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6478,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u30 Z1320 30),Z2435,Z3715⟩,⟨⟨(R u107 Z551 107),(R Z6934 u6 6),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1605,Z2672,Z5199⟩,⟨⟨(R u23 Z954 23),(R Z7293 u16 16),(R u23 Z954 23),(R u23 Z954 23)⟩,(R (R u38 (R Z1965 u6 6) 38) u46 46),Z2876,(R (R (R (R Z5606 u29 29) u62 62) u93 93) u126 126)⟩,⟨⟨Z1131,(R Z7644 u92 92),Z1131,Z1131⟩,(R u43 Z2224 43),(R Z3236 u64 64),(R Z6032 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z6108 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u23 Z1163 23),(R u43 Z2248 43),Z3433⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z6718 u6 6),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z1384,(R u49 Z2523 49),Z3829⟩,⟨⟨(R Z617 u92 92),(R (R (R Z6981 u6 6) u64 64) u128 128),(R Z617 u92 92),(R Z617 u92 92)⟩,(R u38 Z1748 38),Z2731,(R (R Z5275 u62 62) u126 126)⟩,⟨⟨Z1000,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1000,Z1000⟩,(R u38 Z2052 38),Z2987,(R (R (R (R Z5715 u29 29) u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6178,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u8 Z1217 8),(R u45 Z2307 45),Z3540⟩,⟨⟨(R u1 Z423 1),(R Z6819 u92 92),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1419,(R u49 Z2591 49),Z3885⟩,⟨⟨Z767,(R Z7054 u16 16),Z767,Z767⟩,Z1837,(R u23 Z2802 23),(R (R Z5363 u29 29) u93 93)⟩,⟨⟨Z1027,Z7399,Z1027,Z1027⟩,Z2081,(R u107 Z3033 107),(R (R Z5759 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6412 u92 92),(R Z188 u72 72),(R Z188 u72 72)⟩,(R (R Z1301 u81 81) u93 93),(R u109 Z2326 109),Z3619⟩,⟨⟨(R Z510 u78 78),(R Z6895 u6 6),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1572,Z2647,(R (R Z5005 u29 29) u93 93)⟩,⟨⟨Z922,(R (R (R Z7187 u16 16) u64 64) u128 128),Z922,Z922⟩,Z1884,Z2841,(R (R Z5413 u62 62) u126 126)⟩,⟨⟨Z1095,(R Z7502 u92 92),Z1095,Z1095⟩,(R Z2177 u46 46),(R (R Z3101 u92 92) u128 128),(R Z5956 u6 6)⟩⟩,⟨⟨⟨Z244,(R (R Z6490 u64 64) u128 128),Z244,Z244⟩,(R u30 Z1325 30),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3737⟩,⟨⟨(R u107 Z558 107),(R (R Z6949 u6 6) u92 92),(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1620 u87 87) u93 93),Z2676,(R (R Z5206 u62 62) u126 126)⟩,⟨⟨Z982,(R Z7305 u16 16),Z982,Z982⟩,Z2020,Z2885,(R (R Z5636 u62 62) u126 126)⟩,⟨⟨(R Z1142 u94 94),(R (R Z7681 u64 64) u128 128),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u107 Z2229 107),Z3255,(R Z6048 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6122,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u23 Z1168 23),(R u43 Z2252 43),Z3452⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z6736,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,Z1399,(R u113 Z2549 113),Z3858⟩,⟨⟨(R u109 Z659 109),(R Z7018 u6 6),(R u109 Z659 109),(R u109 Z659 109)⟩,(R (R Z1779 u97 97) u102 102),(R (R Z2781 u102 102) u126 126),(R (R Z5296 u62 62) u126 126)⟩,⟨⟨Z1004,(R (R Z7354 u16 16) u92 92),Z1004,Z1004⟩,(R u8 Z2059 8),(R Z2994 u126 126),(R (R (R (R Z5723 u29 29) u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1238,(R (R u45 Z2312 45) u46 46),Z3559⟩,⟨⟨Z459,(R Z6843 u92 92),Z459,Z459⟩,Z1423,(R u113 Z2604 113),Z4934⟩,⟨⟨Z776,(R (R (R Z7067 u16 16) u64 64) u128 128),Z776,Z776⟩,Z1860,Z2815,(R (R (R (R Z5371 u29 29) u62 62) u93 93) u126 126)⟩,⟨⟨(R Z1036 u92 92),Z7411,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R (R Z2098 u72 72) u102 102),(R u107 Z3042 107),Z5783⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6446 u64 64) u128 128),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1307,(R u45 (R u43 Z2383 43) 45),Z3654⟩,⟨⟨(R u43 Z522 43),(R Z6905 u6 6),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u23 Z1580 23),Z2660,(R (R (R (R Z5010 u29 29) u62 62) u93 93) u126 126)⟩,⟨⟨(R Z930 u81 81),(R (R Z7226 u64 64) u128 128),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1888,Z2856,(R (R Z5454 u29 29) u93 93)⟩,⟨⟨(R u30 Z1106 30),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z2204,(R u45 Z3117 45),Z5980⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R Z6566 u64 64) u92 92) u128 128),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,Z1342,Z2483,Z3760⟩,⟨⟨(R Z586 u16 16),(R (R (R Z6958 u6 6) u64 64) u128 128),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1625,Z2680,Z5255⟩,⟨⟨(R Z986 u81 81),(R (R Z7310 u16 16) u92 92),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2028,(R u49 Z2902 49),(R (R Z5658 u29 29) u93 93)⟩,⟨⟨(R Z1146 u94 94),(R (R (R Z7767 u64 64) u92 92) u128 128),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u107 Z2234 107),(R Z3262 u128 128),(R (R Z6062 u6 6) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6084 u6 6),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1154 23),(R (R Z7848 u64 64) u128 128),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u107 Z2240 107),Z3339⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z6680,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,(R (R Z1356 u92 92) u94 94),(R u113 Z2506 113),Z3765⟩,⟨⟨Z592,(R (R (R Z6970 u6 6) u64 64) u128 128),Z592,Z592⟩,(R (R (R Z1673 u92 92) u94 94) u128 128),(R u113 Z2713 113),(R (R Z5261 u29 29) u93 93)⟩,⟨⟨Z993,(R Z7329 u16 16),Z993,Z993⟩,Z2043,Z2942,(R (R Z5678 u62 62) u126 126)⟩⟩,⟨⟨⟨Z87,Z6142,Z87,Z87⟩,(R u23 Z1206 23),(R u107 Z2273 107),Z3464⟩,⟨⟨(R u8 Z372 8),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u8 Z372 8),(R u8 Z372 8)⟩,(R Z1409 u92 92),(R u113 Z2554 113),Z3866⟩,⟨⟨(R Z747 u16 16),(R Z7024 u6 6),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u43 Z1789 43),(R (R Z2786 u102 102) u126 126),(R (R Z5312 u62 62) u126 126)⟩,⟨⟨Z1014,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1014,Z1014⟩,(R u38 (R u8 Z2064 8) 38),(R u43 Z3005 43),(R (R Z5743 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z6356,(R u8 Z160 8),(R u8 Z160 8)⟩,(R (R Z1251 u72 72) u87 87),(R u109 Z2319 109),Z3598⟩,⟨⟨(R u14 Z478 14),(R (R Z6883 u64 64) u128 128),(R u14 Z478 14),(R u14 Z478 14)⟩,Z1431,(R u113 Z2616 113),(R (R Z4955 u29 29) u93 93)⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z7103,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,Z1869,Z2830,(R (R Z5380 u62 62) u126 126)⟩,⟨⟨(R Z1041 u92 92),Z7430,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u109 (R u107 Z2129 107) 109),Z3067,(R (R Z5855 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6462,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1317,(R u109 (R u107 Z2419 107) 109),Z3707⟩,⟨⟨(R u107 Z545 107),(R (R Z6926 u6 6) u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1591,Z2669,(R (R Z5054 u62 62) u126 126)⟩,⟨⟨Z936,(R (R Z7247 u64 64) u128 128),Z936,Z936⟩,(R u109 Z1931 109),Z2870,(R (R Z5599 u29 29) u93 93)⟩,⟨⟨Z1125,(R (R Z7629 u64 64) u128 128),Z1125,Z1125⟩,(R u43 Z2221 43),(R Z3232 u64 64),(R (R Z6026 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z6098 u6 6) u64 64) u128 128),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u23 Z1160 23),(R u43 Z2245 43),Z3395⟩,⟨⟨(R u23 Z320 23),(R Z6713 u6 6),(R u23 Z320 23),(R u23 Z320 23)⟩,Z1364,(R u113 Z2512 113),Z3800⟩,⟨⟨(R Z614 u92 92),(R Z6978 u6 6),(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R (R Z1677 u92 92) u94 94) u128 128),(R u113 Z2720 113),Z5268⟩,⟨⟨Z997,(R Z7337 u16 16),Z997,Z997⟩,Z2048,Z2975,(R (R Z5710 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6162,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z1210 23),(R u107 Z2277 107),Z3510⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z6801,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,Z1416,(R u113 Z2558 113),Z3882⟩,⟨⟨Z753,(R (R (R Z7033 u6 6) u64 64) u128 128),Z753,Z753⟩,(R u107 Z1827 107),Z2795,Z5358⟩,⟨⟨Z1021,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1021,Z1021⟩,(R u8 Z2068 8),(R u43 Z3018 43),(R (R (R (R Z5750 u29 29) u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨Z177,Z6394,Z177,Z177⟩,(R (R Z1279 u17 17) u29 29),(R u109 Z2323 109),Z3616⟩,⟨⟨Z505,(R Z6888 u6 6),Z505,Z505⟩,(R u30 (R u14 Z1533 14) 30),Z2638,(R (R Z5000 u62 62) u126 126)⟩,⟨⟨Z883,(R Z7177 u16 16),Z883,Z883⟩,Z1879,(R Z2838 u87 87),Z5407⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R Z7451 u92 92),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,Z2170,Z3080,(R (R Z5872 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6482,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1322,(R (R Z2456 u46 46) u64 64),Z3716⟩,⟨⟨(R u107 Z554 107),(R Z6942 u6 6),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1608,Z2673,Z5201⟩,⟨⟨(R Z960 u17 17),(R Z7296 u16 16),(R Z960 u17 17),(R Z960 u17 17)⟩,(R (R u38 (R Z1967 u6 6) 38) u46 46),Z2878,Z5613⟩,⟨⟨Z1133,(R Z7647 u92 92),Z1133,Z1133⟩,(R u43 Z2225 43),Z3237,(R Z6034 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6112,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u23 Z1164 23),(R u43 Z2249 43),Z3434⟩,⟨⟨(R Z348 u72 72),(R Z6719 u6 6),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1385,(R u49 Z2524 49),Z3830⟩,⟨⟨Z618,(R (R (R (R Z7000 u6 6) u64 64) u92 92) u128 128),Z618,Z618⟩,(R Z1755 u33 33),(R u38 Z2750 38),(R (R Z5283 u62 62) u126 126)⟩,⟨⟨Z1001,(R (R Z7343 u16 16) u92 92),Z1001,Z1001⟩,(R u38 (R u8 Z2053 8) 38),Z2988,(R (R Z5716 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6186,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u8 Z1218 8),(R u45 Z2309 45),Z3543⟩,⟨⟨(R u65 Z437 65),Z6821,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1420,Z2600,Z3886⟩,⟨⟨Z772,(R Z7056 u16 16),Z772,Z772⟩,Z1841,Z2804,(R (R Z5368 u29 29) u93 93)⟩,⟨⟨Z1028,(R Z7401 u92 92),Z1028,Z1028⟩,Z2083,(R u107 Z3035 107),(R (R Z5772 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6420,(R Z189 u72 72),(R Z189 u72 72)⟩,(R (R Z1302 u81 81) u93 93),(R u109 Z2327 109),Z3620⟩,⟨⟨(R Z511 u78 78),(R Z6897 u6 6),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u23 Z1577 23),Z2648,(R (R Z5007 u29 29) u93 93)⟩,⟨⟨Z924,(R Z7192 u92 92),Z924,Z924⟩,Z1885,Z2844,Z5414⟩,⟨⟨(R u30 Z1097 30),Z7507,(R u30 Z1097 30),(R u30 Z1097 30)⟩,(R Z2178 u46 46),(R Z3102 u92 92),Z5960⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z6492 u64 64) u128 128),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u30 Z1326 30),Z2476,Z3756⟩,⟨⟨Z565,(R Z6951 u6 6),Z565,Z565⟩,(R (R Z1622 u87 87) u93 93),Z2677,Z5207⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,Z2021,(R Z2888 u128 128),(R (R Z5641 u62 62) u126 126)⟩,⟨⟨(R Z1143 u94 94),(R (R Z7684 u64 64) u128 128),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u107 Z2230 107),(R Z3258 u128 128),(R Z6054 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6124,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u23 Z1173 23),(R u107 Z2269 107),Z3454⟩,⟨⟨(R Z352 u87 87),(R (R Z6763 u64 64) u128 128),(R Z352 u87 87),(R Z352 u87 87)⟩,Z1403,(R u113 Z2550 113),Z3859⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R Z7019 u6 6),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,(R (R Z1780 u97 97) u102 102),(R Z2782 u126 126),(R (R Z5301 u62 62) u126 126)⟩,⟨⟨Z1006,(R (R Z7357 u16 16) u92 92),Z1006,Z1006⟩,(R u38 Z2060 38),(R Z2995 u126 126),(R (R Z5735 u29 29) u93 93)⟩⟩,⟨⟨⟨Z139,Z6340,Z139,Z139⟩,Z1240,(R u109 Z2314 109),Z3561⟩,⟨⟨(R u14 Z460 14),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u14 Z460 14),(R u14 Z460 14)⟩,Z1426,(R u113 Z2605 113),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z809,Z7069,Z809,Z809⟩,Z1862,Z2816,(R (R Z5372 u29 29) u93 93)⟩,⟨⟨(R Z1037 u92 92),Z7419,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R Z2100 u72 72),(R u107 Z3044 107),(R (R Z5786 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z6448 u64 64) u128 128),(R Z193 u72 72),(R Z193 u72 72)⟩,(R u30 Z1308 30),(R u45 (R u43 Z2393 43) 45),Z3672⟩,⟨⟨(R u43 Z525 43),(R Z6913 u6 6),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u23 Z1581 23),Z2662,(R (R Z5011 u29 29) u93 93)⟩,⟨⟨(R Z931 u81 81),Z7227,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1889,(R Z2864 u64 64),(R (R (R (R Z5462 u29 29) u62 62) u93 93) u126 126)⟩,⟨⟨(R u30 Z1110 30),(R (R Z7545 u64 64) u128 128),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2205,(R u45 Z3119 45),Z5982⟩⟩,⟨⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z6568 u64 64) u92 92) u128 128),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,Z1343,(R Z2484 u128 128),Z3761⟩,⟨⟨(R Z587 u16 16),(R Z6959 u6 6),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u30 Z1626 30),(R u49 Z2688 49),(R (R Z5256 u62 62) u126 126)⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R Z7315 u16 16),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z2029,(R u49 Z2911 49),(R (R Z5659 u29 29) u93 93)⟩,⟨⟨(R Z1147 u94 94),(R (R Z7832 u64 64) u128 128),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u107 Z2236 107),Z3263,(R (R Z6064 u6 6) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16188 ok16188)
