import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s29291 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 864774695835664408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 927836086473162780) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 114358739402766) (lf 114912455614661) (lf 114912455614661)) (lf 16040943819)) (node (node (lf 110510650499207) (lf 954870334661230632) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611234443) (lf 8265042151815214858270) (lf 11611234443) (lf 11611234443)) (node (lf 12322920481182758518798) (lf 8781397866791225835556) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 17114783975)) (node (node (lf 113809185431691) (lf 7526956208386795044880) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288670225) (lf 8265042163909842763828) (lf 3288670225) (lf 3288670225)) (node (lf 1777863) (lf 130857453863016) (lf 1777863) (lf 1777863)) (lf 3522847)) (node (node (lf 117108257235077) (lf 6198817661073102192664) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581247) (lf 6494001586253917896712) (lf 1581247) (lf 1581247)) (lf 1990887) (lf 3359067))) (node (node (node (lf 1089541) (lf 105557411520540) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 1144019866924613660) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560226109437932765320) (lf 129752305074196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1067481769849749676)) (node (node (lf 7379454317793297612932) (lf 1144013269854748707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068532859376786243596) (lf 9371720700947792756776) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750412361) (lf 8560081975002093977638) (lf 53331750412361) (lf 53331750412361)) (lf 1720444884832075838)) (node (node (lf 44531361898509) (lf 6641539514444890226704) (lf 44531361898509) (lf 44531361898509)) (node (lf 12148170899) (lf 8265060184905422045248) (lf 12148170899) (lf 12148170899)) (lf 5973286937) (lf 3277107)) (node (node (lf 188423) (lf 7527046284777389129752) (lf 188423) (lf 188423)) (node (lf 581699) (lf 6493893502061884063756) (lf 581699) (lf 581699)) (lf 7852564549) (lf 3285391))) (node (node (node (lf 11074117765) (lf 116561319460892) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 6346436652957855711262) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 96768432144426) (lf 59928551661581) (lf 59928551661581)) (lf 7449944145)) (node (node (lf 1155085) (lf 1008911876090232867) (lf 1155085) (lf 1155085)) (node (lf 11879669927) (lf 7822347321140702724136) (lf 11879669927) (lf 11879669927)) (node (lf 123709085573325) (lf 134151828045866) (lf 123709085573325) (lf 123709085573325)) (lf 3350935)) (node (node (lf 97316510998665) (lf 7822194185559232315408) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148056213) (lf 8265069198701746569292) (lf 12148056213) (lf 12148056213)) (lf 1810587) (lf 3547567)) (node (node (lf 10268876937) (lf 7822320290746845429784) (lf 10268876937) (lf 10268876937)) (node (lf 117111747289221) (lf 127552744914956) (lf 117111747289221) (lf 117111747289221)) (lf 7449927719) (lf 3539321))) (node (node (node (lf 10134610055) (lf 954852741804097566) (lf 10134610055) (lf 10134610055)) (node (lf 11879653541) (lf 7084360459103108497438) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 1998964) (lf 121510062301325) (lf 121510062301325)) (lf 2007157)) (node (node (lf 112711552868493) (lf 1008919579315667022) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819161231) (lf 7822320301741961707564) (lf 12819161231) (lf 12819161231)) (node (lf 12544308438262711230532) (lf 8707908134668730171440) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3408153)) (node (node (lf 801725406134829203) (lf 9371864802941729341456) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12080971928) (lf 81372987424776) (lf 12080971928) (lf 12080971928)) (lf 1843297) (lf 3490125)) (node (node (lf 10478164980977407000588) (lf 927828389891653660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893165191) (lf 127552744914956) (lf 13893165191) (lf 13893165191)) (lf 7047028777) (lf 878307490117713936)))) (node (node (node (node (lf 1335429) (lf 954870333587488792) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 864790088797028380) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 90169885884436) (lf 128106595147913) (lf 128106595147913)) (lf 1941613)) (node (node (lf 84122371432581) (lf 864785690951942188) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131685) (lf 8265060166213724373022) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967695) (lf 97867541135396) (lf 131405666967695) (lf 131405666967695)) (lf 25233883224)) (node (node (lf 10671497359) (lf 711647907975233552) (lf 10671497359) (lf 10671497359)) (node (lf 12953460909) (lf 8265069185507607035956) (lf 12953460909) (lf 12953460909)) (node (lf 1630359) (lf 8781713133058793504830) (lf 1630359) (lf 1630359)) (lf 3309861)) (node (node (lf 954846693886673028) (lf 7379409281792660979736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2089151) (lf 93467615510536) (lf 2089151) (lf 2089151)) (lf 1925315) (lf 3408225))) (node (node (node (lf 4630585349) (lf 109955994902556) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 1008916274136809500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 1343524) (lf 1663051) (lf 1663051)) (lf 69826438324303)) (node (node (lf 2885787659) (lf 900825483422752832) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 9371756729744811786280) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465169) (lf 129753513033766) (lf 5436465169) (lf 5436465169)) (lf 140204243271870)) (node (node (lf 26939175837705) (lf 7600770206279531741200) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 9371873836529263165504) (lf 1482805) (lf 1482805)) (lf 14564368537) (lf 3522869)) (node (node (lf 10671546515) (lf 9371720692151699734552) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 6051198665889813790732) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3457393))) (node (node (node (lf 13221798021) (lf 139651063988252) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 7527028273677414498334) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947084) (lf 104465416306736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315726385)) (node (node (lf 15944059559941) (lf 1144019869408149568) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819243175) (lf 7084360466799689891884) (lf 12819243175) (lf 12819243175)) (node (lf 123709085573265) (lf 114361021104176) (lf 123709085573265) (lf 123709085573265)) (lf 3211529)) (node (node (lf 792713258540826760) (lf 7379508356586416799760) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1098977826827436180) (lf 8265096221399022469198) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510321749) (lf 3260741)) (node (node (lf 1269787) (lf 8265060162915189489688) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 7231862344203410636812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257863) (lf 3359103))) (node (node (node (lf 13356032135) (lf 1144001175226703902) (lf 13356032135) (lf 13356032135)) (node (lf 15637749925) (lf 7822230222052832739358) (lf 15637749925) (lf 15637749925)) (node (lf 130305886822541) (lf 127556503011396) (lf 130305886822541) (lf 130305886822541)) (lf 7852564533)) (node (node (lf 7527046280383705464964) (lf 1144030862041055267) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176731369638) (lf 9371864818334892130348) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311307415701) (lf 127555295051826) (lf 119311307415701) (lf 119311307415701)) (lf 3522841)) (node (node (lf 46731190509587) (lf 9371954874934276915216) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819194011) (lf 1114120) (lf 12819194011) (lf 12819194011)) (lf 193520556802128) (lf 3457359)) (node (node (lf 1288063580369010710) (lf 774711497837576220) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 40136939708425) (lf 8560226075896518934540) (lf 40136939708425) (lf 40136939708425)) (lf 128108541542600) (lf 1144021517400522768)))) (node (node (node (node (lf 1335431) (lf 89620801110044) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 954862082686615580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107668906181) (lf 90169885884436) (lf 128107668906181) (lf 128107668906181)) (lf 13429720636300764741676)) (node (node (lf 110512261111941) (lf 864790088797028387) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403964965) (lf 9371873817837565493278) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071971074416656526) (lf 129753378816036) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8523833451)) (node (node (lf 13892706443) (lf 900799095143366672) (lf 13892706443) (lf 13892706443)) (node (lf 12953460881) (lf 9371954894725486215220) (lf 12953460881) (lf 12953460881)) (node (lf 6510288981) (lf 8781713142954398154832) (lf 6510288981) (lf 6510288981)) (lf 3227943)) (node (node (lf 1237015) (lf 8264852997332330070040) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 114358336749576) (lf 175926223028272) (lf 175926223028272)) (lf 1597603) (lf 3514795))) (node (node (node (lf 2483200005) (lf 112161125400604) (lf 2483200005) (lf 2483200005)) (node (lf 11342766215) (lf 1008918473160097820) (lf 11342766215) (lf 11342766215)) (node (lf 13893214411) (lf 130852890460196) (lf 13893214411) (lf 13893214411)) (lf 140203773452495)) (node (node (lf 11476770955) (lf 927847081589604387) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 7822284270745919422504) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 8781695105466144456742) (lf 6510223437) (lf 6510223437)) (lf 17047486656)) (node (node (lf 10035389073414974177288) (lf 6346436645261274316816) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 7600977402648716738632) (lf 64324987297813) (lf 64324987297813)) (lf 761931) (lf 3506487)) (node (node (lf 1261021641035644936) (lf 8264952076524132401176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97926681115943859833552900) (lf 90169349013516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676933) (lf 3277173))) (node (node (node (lf 4764803079) (lf 878300893987373086) (lf 4764803079) (lf 4764803079)) (node (lf 11342766245) (lf 6641602572536254922782) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323595) (lf 130853695766576) (lf 130306155323595) (lf 130306155323595)) (lf 1657385143260282928)) (node (node (lf 42334217805837) (lf 1008916280780783688) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583345) (lf 7379562415175108132908) (lf 16040583345) (lf 16040583345)) (node (lf 123709085524113) (lf 134152230699056) (lf 123709085524113) (lf 123709085524113)) (lf 3195149)) (node (node (lf 936845489248256136) (lf 7527136352371890192400) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 170428463366166) (lf 6124949611188743929864) (lf 170428463366166) (lf 170428463366166)) (lf 6241820701) (lf 3375433)) (node (node (lf 10671579275) (lf 9371900836136794882072) (lf 10671579275) (lf 10671579275)) (node (lf 5302198343) (lf 93467883945996) (lf 5302198343) (lf 5302198343)) (lf 16577781927) (lf 3473791))) (node (node (node (lf 22541666230281) (lf 810740302842593320) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749897) (lf 7527136360068471586846) (lf 15637749897) (lf 15637749897)) (node (lf 8707800064226900869260) (lf 129756331606096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662517)) (node (node (lf 1171471) (lf 1144037463741677664) (lf 1171471) (lf 1171471)) (node (lf 1071961176328683662) (lf 9371954890327439704108) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 990910679573102740) (lf 127556503011396) (lf 990910679573102740) (lf 990910679573102740)) (lf 3473693)) (node (node (lf 46730922074117) (lf 810731499300290584) (lf 46730922074117) (lf 46730922074117)) (node (lf 12752076954) (lf 129751499767816) (lf 12752076954) (lf 12752076954)) (lf 123709823844560) (lf 3391829)) (node (node (lf 87421510402190) (lf 918826688060915740) (lf 87421510402190) (lf 87421510402190)) (node (lf 57729259970569) (lf 114358739402766) (lf 57729259970569) (lf 57729259970569)) (lf 128108407095464) (lf 774702701744513048)))) (node (node (node (node (lf 1597579) (lf 94568939094044) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 918839882200645660) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035209) (lf 97866467393556) (lf 128107132035209) (lf 128107132035209)) (lf 15906676941)) (node (node (lf 110512261243017) (lf 954862087988478004) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416781) (lf 7084324435803647606824) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 8707908128071660404772) (lf 44535523156041) (lf 44535523156041)) (lf 2089087)) (node (node (lf 7600770206283894702214) (lf 1008885487810871312) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106114751733905) (lf 8265042170506912530496) (lf 106114751733905) (lf 106114751733905)) (lf 6510288969) (lf 3391789)) (node (node (lf 204823) (lf 7379454317788934766616) (lf 204823) (lf 204823)) (node (lf 21475369008) (lf 8560226073697495678984) (lf 21475369008) (lf 21475369008)) (lf 7047258181) (lf 3309923))) (node (node (node (lf 10000343173) (lf 113262784528412) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 1144027563506122780) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1359910) (lf 13893197963) (lf 13893197963)) (lf 1144045712696983758)) (node (node (lf 13624270987) (lf 954868679756480547) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693907620) (lf 7600959370658021179432) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750363153) (lf 114360618450986) (lf 53331750363153) (lf 53331750363153)) (lf 3260675)) (node (node (lf 79724190736521) (lf 7084324422609508073488) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170901) (lf 8265069196502723313736) (lf 12148170901) (lf 12148170901)) (lf 614427) (lf 3440961)) (node (node (lf 1261056275853262856) (lf 7600923333064909127704) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 125908377215173) (lf 1146892) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845) (lf 3424633))) (node (node (node (lf 9597689991) (lf 900809546275553310) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289447) (lf 7600833264370896437278) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886871693) (lf 1704016) (lf 130305886871693) (lf 130305886871693)) (lf 16577896691)) (node (node (lf 112709673787531) (lf 1008918479804039244) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040419495) (lf 8265006130714777223212) (lf 16040419495) (lf 16040419495)) (node (lf 1008921229322158224) (lf 8781505959779352690736) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3440913)) (node (node (lf 10403094675) (lf 9371810759746200797200) (lf 10403094675) (lf 10403094675)) (node (lf 12148088985) (lf 8559919828922833928200) (lf 12148088985) (lf 12148088985)) (lf 1843421) (lf 3375437)) (node (node (lf 1279038238836817932) (lf 810734797835190300) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 8707655913298387664908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 860263) (lf 107212047613968))) (node (node (node (lf 79791760605864921497911300) (lf 918826693899681832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736873683535806474) (lf 9371810767442782191646) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806735) (lf 6494001601647080685604) (lf 61028331806735) (lf 61028331806735)) (lf 16443416757)) (node (node (lf 43432789794827) (lf 6346364587667236257808) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362477613) (lf 7822284277342989189172) (lf 4362477613) (lf 4362477613)) (node (lf 729159) (lf 129756331606096) (lf 729159) (lf 729159)) (lf 3408159)) (node (node (lf 99516071190675) (lf 927825091356753944) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362592287) (lf 90169080578056) (lf 4362592287) (lf 4362592287)) (lf 1990885) (lf 3359063)) (node (node (lf 855771350710796430) (lf 1144006672784883740) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 99135754491495030974873608) (lf 93468018163726) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 7449960491) (lf 810737553325326360))))) (node (node (node (node (node (lf 1106053) (lf 878307490654584856) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 954857684640038940) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 127552879132686) (lf 128106595147973) (lf 128106595147973)) (lf 16040943787)) (node (node (lf 92919001325703) (lf 1008898686447255592) (lf 92919001325703) (lf 92919001325703)) (node (lf 1400971) (lf 9371846796239801221150) (lf 1400971) (lf 1400971)) (node (lf 12322920480632667160590) (lf 93469494558756) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 139654554599654)) (node (node (lf 87420906365063) (lf 7600743184681767469072) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477585) (lf 9371846808334429126708) (lf 4362477585) (lf 4362477585)) (node (lf 2023641) (lf 130857722298476) (lf 2023641) (lf 2023641)) (lf 3178789)) (node (node (lf 117110136316053) (lf 6346391613663047041048) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953575583) (lf 91268592222216) (lf 12953575583) (lf 12953575583)) (lf 1892547) (lf 3391835))) (node (node (node (lf 872488965) (lf 105564055535644) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 918844280247222300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262138234951729288) (lf 130851816718356) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1957999)) (node (node (lf 7379454317793767399558) (lf 1144013269854871604) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318390292645) (lf 7084360464600666636328) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465225) (lf 107763280150566) (lf 5436465225) (lf 5436465225)) (lf 17114783983)) (node (node (lf 26939175854089) (lf 7084261372214724771856) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308936883) (lf 9371864829330008408128) (lf 16308936883) (lf 16308936883)) (lf 729113) (lf 3309875)) (node (node (lf 10268893331) (lf 7600833261072361553944) (lf 10268893331) (lf 10268893331)) (node (lf 1614019) (lf 78074720927756) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3375473))) (node (node (node (lf 13221601413) (lf 123156241842204) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 6641584558137745408030) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947140) (lf 1392682) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449944113)) (node (node (lf 15944059559947) (lf 1008911880586788928) (lf 15944059559947) (lf 15944059559947)) (node (lf 12819243179) (lf 8265096200508301541416) (lf 12819243179) (lf 12819243179)) (node (lf 114912858316945) (lf 8560172049193664806954) (lf 114912858316945) (lf 114912858316945)) (lf 3514795)) (node (node (lf 114908697043081) (lf 8264916043329066860560) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443154597) (lf 8265096220299510841420) (lf 16443154597) (lf 16443154597)) (lf 1663131) (lf 3178821)) (node (node (lf 14563877013) (lf 8265042148516679974936) (lf 14563877013) (lf 14563877013)) (node (lf 125908377182341) (lf 130851279847436) (lf 125908377182341) (lf 125908377182341)) (lf 6912794663) (lf 3187075))) (node (node (node (lf 11208351879) (lf 954870333990141982) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 7379508364282998194206) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323533) (lf 114361960628286) (lf 130306155323533) (lf 130306155323533)) (lf 7852679253)) (node (node (lf 112711552835717) (lf 1144027568137027662) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583335) (lf 9371846803936382615596) (lf 16040583335) (lf 16040583335)) (node (lf 12544200349672429617172) (lf 8781695110963702595632) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3424537)) (node (node (lf 1220629) (lf 7822347307946563190800) (lf 1220629) (lf 1220629)) (node (lf 12886278296) (lf 90169080578056) (lf 12886278296) (lf 12886278296)) (lf 1585320401323098192) (lf 3359055)) (node (node (lf 1279072873654419468) (lf 954849988058529820) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15503777927) (lf 129751768203276) (lf 15503777927) (lf 15503777927)) (lf 7047028777) (lf 918841536031588368)))) (node (node (node (node (lf 1597573) (lf 1008895936929988632) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 900818886352863260) (lf 1351717) (lf 1351717)) (node (lf 119311039013061) (lf 1212436) (lf 119311039013061) (lf 119311039013061)) (lf 7315742797)) (node (node (lf 92918464454789) (lf 954870334929666092) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055131661) (lf 9371864810638310735902) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532717199) (lf 107763145932836) (lf 131405532717199) (lf 131405532717199)) (lf 25233784920)) (node (node (lf 113810124972175) (lf 774698303697944592) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879686289) (lf 9371873829932193398836) (lf 11879686289) (lf 11879686289)) (node (lf 2023575) (lf 8560226106682844512324) (lf 2023575) (lf 2023575)) (lf 3326245)) (node (node (lf 954862087250813074) (lf 7526983234382605828120) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 17114325151) (lf 96766150443016) (lf 17114325151) (lf 17114325151)) (lf 1925283) (lf 3440993))) (node (node (node (lf 1409392645) (lf 109962102112284) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 1144024264971190300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 107763145932836) (lf 5302231115) (lf 5302231115)) (lf 13503584176538450182222)) (node (node (lf 2885804043) (lf 900827140743299136) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125925) (lf 7379562412976084877352) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 130853024677926) (lf 53331750395977) (lf 53331750395977)) (lf 2089185)) (node (node (lf 44531361882121) (lf 7822131135164449013776) (lf 44531361882121) (lf 44531361882121)) (node (lf 29140480991253) (lf 8265096213702441074752) (lf 29140480991253) (lf 29140480991253)) (lf 15101272265) (lf 3359031)) (node (node (lf 10671546503) (lf 7084360455804573614104) (lf 10671546503) (lf 10671546503)) (node (lf 46734412161093) (lf 81373255860236) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 878294296917508126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 7822176178857304195102) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939107644646129676) (lf 114361021104176) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315529777)) (node (node (lf 24740957921293) (lf 1144021520621748288) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879637135) (lf 7822230229749414133804) (lf 11879637135) (lf 11879637135)) (node (lf 123709085556937) (lf 127555160834096) (lf 123709085556937) (lf 123709085556937)) (lf 3227913)) (node (node (lf 936828446616682632) (lf 8264952072126085890064) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 170428463464486) (lf 9371954912317672259668) (lf 170428463464486) (lf 170428463464486)) (lf 6510321741) (lf 3342661)) (node (node (lf 2080612379) (lf 9371864807339775852568) (lf 2080612379) (lf 2080612379)) (node (lf 8412670170696942895236) (lf 6494001588452941152268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257831) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 1144021518340046878) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 8264952079822667284510) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629901) (lf 129755526299716) (lf 130306960629901) (lf 130306960629901)) (lf 7852433461)) (node (node (lf 918828891648401546) (lf 1144030862041055299) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1071953479747289230) (lf 9371873825534146887724) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 134705007206597) (lf 134152364916786) (lf 134705007206597) (lf 134705007206597)) (lf 3375389)) (node (node (lf 15944596496389) (lf 711652306021744664) (lf 15944596496389) (lf 15944596496389)) (node (lf 12013887643) (lf 104462731952136) (lf 12013887643) (lf 12013887643)) (lf 193520556769360) (lf 3490127)) (node (node (lf 1288063580369010702) (lf 810740295393411100) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 57729259986953) (lf 96766553096206) (lf 57729259986953) (lf 57729259986953)) (lf 128108541542568) (lf 107212584484888)))) (node (node (node (node (lf 1597575) (lf 107212987154460) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1008905279020367900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502109321) (lf 7231862348601457147924) (lf 119310502109321) (lf 119310502109321)) (lf 15906726093)) (node (node (lf 92919001391241) (lf 864790095440904244) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964941) (lf 8265096195010743402526) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071971074416623758) (lf 130852890460196) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2007277)) (node (node (lf 10671480967) (lf 918813493921284112) (lf 10671480967) (lf 10671480967)) (node (lf 106114751766697) (lf 7527172407557188288576) (lf 106114751766697) (lf 106114751766697)) (node (lf 5973385289) (lf 8781713156148537688168) (lf 5973385289) (lf 5973385289)) (lf 3309863)) (node (node (lf 1677910035) (lf 9371657641756916432920) (lf 1677910035) (lf 1677910035)) (node (lf 21475369022) (lf 127552476479496) (lf 21475369022) (lf 21475369022)) (lf 8929278100447367282850) (lf 3539297))) (node (node (node (lf 4630683653) (lf 112163272884252) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774343) (lf 1144026463994478620) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772262603) (lf 134151425392676) (lf 15772262603) (lf 15772262603)) (lf 17114718439)) (node (node (lf 13624254603) (lf 927847087293972544) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 8265006128515753967656) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395921) (lf 96768432144426) (lf 53331750395921) (lf 53331750395921)) (lf 3162371)) (node (node (lf 10035389090457605750796) (lf 7084306408210998558736) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1387137825643986964) (lf 7822338331533634011208) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1007709) (lf 3350935)) (node (node (lf 10330573011789929414664) (lf 9371756720948718764056) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747322053) (lf 91268860657676) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901) (lf 3252619))) (node (node (node (lf 2617368583) (lf 864780749256523806) (lf 2617368583) (lf 2617368583)) (node (lf 92919941079177) (lf 7084324430306089467934) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 1458226) (lf 114912724082829) (lf 114912724082829)) (lf 1657385142991847472)) (node (node (lf 81000834017446539126980612) (lf 1144024269602144328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468623) (lf 7527136367765052981292) (lf 16040468623) (lf 16040468623)) (node (lf 1008921229322191048) (lf 7674701315354766327856) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211535)) (node (node (lf 936845489248239752) (lf 7600923328666862616592) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1396149972701069334) (lf 6493884492663606050824) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 6241755165) (lf 3408201)) (node (node (lf 1302683) (lf 9371954879332323426328) (lf 1302683) (lf 1302683)) (node (lf 6912811079) (lf 96766418878476) (lf 6912811079) (lf 6912811079)) (lf 15503777959) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 864783491727163427) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 7600923336363444011038) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132620) (lf 129757942218856) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134706483601589)) (node (node (lf 17043571204107) (lf 684626310076760080) (lf 17043571204107) (lf 17043571204107)) (node (lf 1450033) (lf 7379562419573154644020) (lf 1450033) (lf 1450033)) (node (lf 1098999269854716052) (lf 129755526299716) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3490077)) (node (node (lf 46732801155093) (lf 864774695634042904) (lf 46732801155093) (lf 46732801155093)) (node (lf 11946770586) (lf 130851011411976) (lf 11946770586) (lf 11946770586)) (lf 106994141370981130044981282) (lf 3424597)) (node (node (lf 104464276209814) (lf 927833887449874460) (lf 104464276209814) (lf 104464276209814)) (node (lf 57729796874249) (lf 130851414065166) (lf 57729796874249) (lf 57729796874249)) (lf 7449976939) (lf 774708756306296856)))) (node (node (node (node (lf 1335443) (lf 107213926793244) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 927847081589604380) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107668906121) (lf 107762072190996) (lf 128107668906121) (lf 128107668906121)) (lf 15906676909)) (node (node (lf 6198790635083801870468) (lf 954870335466537012) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 7379472340983537303592) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 8781695104366632828964) (lf 53331750412365) (lf 53331750412365)) (lf 210015244730478)) (node (node (lf 1187857) (lf 1143993478645252112) (lf 1187857) (lf 1187857)) (node (lf 864788446778294416) (lf 9371846814931498893376) (lf 864788446778294416) (lf 864788446778294416)) (lf 794713) (lf 3211569)) (node (node (lf 2080563219) (lf 9371702677753190219800) (lf 2080563219) (lf 2080563219)) (node (lf 1581247) (lf 8707908112678497615880) (lf 1581247) (lf 1581247)) (lf 7047258149) (lf 3244397))) (node (node (node (lf 11074084997) (lf 116553869975580) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 1008922871206674460) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 114360350015526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449976937)) (node (node (lf 11476885643) (lf 954868685058244672) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907596) (lf 8265042157312772997160) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436416017) (lf 127554758180906) (lf 5436416017) (lf 5436416017)) (lf 3285391)) (node (node (lf 97316511015053) (lf 7379472327789397770256) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443154611) (lf 8265096218100487585864) (lf 16443154611) (lf 16443154611)) (lf 1007643) (lf 3473729)) (node (node (lf 1261056275853246472) (lf 7822284261949826400280) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 117111478853765) (lf 104463000387596) (lf 117111478853765) (lf 117111478853765)) (lf 7449944167) (lf 3449251))) (node (node (node (lf 10134560903) (lf 900806791725080606) (lf 10134560903) (lf 10134560903)) (node (lf 11342766217) (lf 7822194193255813709854) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323589) (lf 1900648) (lf 130306155323589) (lf 130306155323589)) (lf 16443662515)) (node (node (lf 112711552835723) (lf 1144026466477916236) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819193999) (lf 9371810775139363586092) (lf 12819193999) (lf 12819193999)) (node (lf 1008921229187940496) (lf 8560226095687728234544) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3457297)) (node (node (lf 12013707411) (lf 7527172381168909221904) (lf 12013707411) (lf 12013707411)) (node (lf 12953395353) (lf 78074452492296) (lf 12953395353) (lf 12953395353)) (lf 14832804045) (lf 3391821)) (node (node (lf 10478164980977407000588) (lf 864777994168942620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 97865930522636) (lf 13893181639) (lf 13893181639)) (lf 860261) (lf 734173610343907344))) (node (node (node (lf 79791760605869319544422404) (lf 918841537642201128) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417387) (lf 7527172388865490616350) (lf 1417387) (lf 1417387)) (node (lf 12322920481182758551622) (lf 91270471270436) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 134705544077493)) (node (node (lf 9961593089371192508422) (lf 6641512492847125954576) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288702993) (lf 8265006135112823734324) (lf 3288702993) (lf 3288702993)) (node (lf 729111) (lf 130855843250256) (lf 729111) (lf 729111)) (lf 3440927)) (node (node (lf 117108257235091) (lf 954846689523630104) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523358271) (lf 7231862342004387381256) (lf 8523358271) (lf 8523358271)) (lf 1876163) (lf 3408215)) (node (node (lf 303139) (lf 864785690750451740) (lf 303139) (lf 303139)) (node (lf 99135754527523827993837576) (lf 96766553096206) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16040960235) (lf 878300893584719896))))) (node (node (node (node (node (lf 1138821) (lf 918841536568459288) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 1008900880973791260) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 129751902421006) (lf 110514274869385) (lf 110514274869385)) (lf 15772246187)) (node (node (lf 110511187370119) (lf 1144021519011135528) (lf 110511187370119) (lf 110511187370119)) (node (lf 1925291) (lf 7600977379558972555294) (lf 1925291) (lf 1925291)) (node (lf 114912858300615) (lf 96768029491236) (lf 114912858300615) (lf 114912858300615)) (lf 206715971502168)) (node (node (lf 9731956871) (lf 8264825971336519286800) (lf 9731956871) (lf 9731956871)) (node (lf 11215908654132547092496) (lf 8265060178308352278580) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777815) (lf 8707908142365311565886) (lf 1777815) (lf 1777815)) (lf 3195173)) (node (node (lf 117110136283269) (lf 6641539518842936737816) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575583) (lf 8560036922513145774088) (lf 12953575583) (lf 12953575583)) (lf 1892515) (lf 3318163))) (node (node (node (lf 1409359877) (lf 105557613084700) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 927851479636181020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8560262142083443769480) (lf 134150351650836) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523735147)) (node (node (lf 7379454317793767399556) (lf 900825483422728227) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390292621) (lf 7379508369780556333096) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223439) (lf 114360350015526) (lf 6510223439) (lf 6510223439)) (lf 17114783935)) (node (node (lf 44531361898505) (lf 7379409277394614468624) (lf 44531361898505) (lf 44531361898505)) (node (lf 133602810945683) (lf 7822347334334842257472) (lf 133602810945683) (lf 133602810945683)) (lf 15101272277) (lf 3375413)) (node (node (lf 10671562903) (lf 7822194189957278826520) (lf 10671562903) (lf 10671562903)) (node (lf 1630403) (lf 7674485122781442850828) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3408241))) (node (node (node (lf 11074183301) (lf 123158389325852) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 7084306415907579953182) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 127554758180906) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449747505)) (node (node (lf 42332338626571) (lf 1008911876090257472) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879669903) (lf 9371900844932887904296) (lf 11879669903) (lf 11879669903)) (node (lf 123709085573321) (lf 104465416306736) (lf 123709085573321) (lf 123709085573321)) (lf 3547567)) (node (node (lf 114910844559501) (lf 9371720687753653223440) (lf 114910844559501) (lf 114910844559501)) (node (lf 16443154581) (lf 9371900864724097204300) (lf 16443154581) (lf 16443154581)) (lf 14765605018) (lf 3195205)) (node (node (lf 14563877001) (lf 9371846792941266337816) (lf 14563877001) (lf 14563877001)) (node (lf 8412670172896167502018) (lf 134149814779916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040927463) (lf 3219847))) (node (node (node (lf 13355835527) (lf 1008895937332641822) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289445) (lf 7527082316872943042590) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306960629957) (lf 130854635290686) (lf 130306960629957) (lf 130306960629957)) (lf 7852679221)) (node (node (lf 774698310208405636) (lf 1008922875703066708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583311) (lf 7600977387255553949740) (lf 16040583311) (lf 16040583311)) (node (lf 12544308438262711230484) (lf 8781713125362212110384) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3473689)) (node (node (lf 15944596496403) (lf 8265096187314162008080) (lf 15944596496403) (lf 15944596496403)) (node (lf 105565197238424) (lf 91268592222216) (lf 105565197238424) (lf 105565197238424)) (lf 1585320401323098192) (lf 3408207)) (node (node (lf 1302559) (lf 1008893184392282140) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 130851279847436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108608430249) (lf 927848735286345744)))) (node (node (node (node (lf 1138823) (lf 1008913529116033048) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 918833285130780700) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035269) (lf 104463537258516) (lf 128107132035269) (lf 128107132035269)) (lf 7315693645)) (node (node (lf 110510650499205) (lf 1008913530458210348) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416811) (lf 7822347315643144585246) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071971074416656582) (lf 114360215797796) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 206715971502168)) (node (node (lf 13892722831) (lf 810727101253779472) (lf 13892722831) (lf 13892722831)) (node (lf 12953460905) (lf 8265096207105371308084) (lf 12953460905) (lf 12953460905)) (node (lf 135254427353238) (lf 8707908152260916215888) (lf 135254427353238) (lf 135254427353238)) (lf 3162407)) (node (node (lf 954862087049461892) (lf 7600770210677578252312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325151) (lf 8560081958509419560968) (lf 17114325151) (lf 17114325151)) (lf 1990851) (lf 3473761))) (node (node (node (lf 2483134469) (lf 109955995164700) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 927853678659469340) (lf 1368103) (lf 1368103)) (node (lf 5167996939) (lf 114360215797796) (lf 5167996939) (lf 5167996939)) (lf 140203773485263)) (node (node (lf 9597722763) (lf 918839888039215168) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 7527136365566029725736) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448841) (lf 8560226090190170095654) (lf 5436448841) (lf 5436448841)) (lf 2089153)) (node (node (lf 44533509398541) (lf 8264852992934283558928) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987412517) (lf 9371900858127027437632) (lf 64324987412517) (lf 64324987412517)) (lf 15101272217) (lf 3408183)) (node (node (lf 1253401) (lf 7379508360984463310872) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 7231790286609372577804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241445) (lf 3506545))) (node (node (node (lf 1006706695) (lf 878296495940796446) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 8264898036627138740254) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114897932) (lf 127555160834096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7047094321)) (node (node (lf 42333143965709) (lf 918844288233209928) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040468647) (lf 8264952087519248678956) (lf 16040468647) (lf 16040468647)) (node (lf 114912724066449) (lf 129754184122416) (lf 114912724066449) (lf 114912724066449)) (lf 3293449)) (node (node (lf 7674638247921714299016) (lf 9371756716550672252944) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 170428463464470) (lf 5239505895649074839560) (lf 170428463464470) (lf 170428463464470)) (lf 6510321693) (lf 3162439)) (node (node (lf 1946378251) (lf 7822347312344609701912) (lf 1946378251) (lf 1946378251)) (node (lf 8412670172895966150788) (lf 91268860657676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577847527) (lf 3408255))) (node (node (node (lf 1122313) (lf 774711505823563816) (lf 1122313) (lf 1122313)) (node (lf 11879653513) (lf 9371756724247253647390) (lf 11879653513) (lf 11879653513)) (node (lf 8707854109071898132676) (lf 130855037943876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13724904574675183108148)) (node (node (lf 918828891447050372) (lf 1144030866671910996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176731369614) (lf 8265096202707324796972) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 134704470204565) (lf 127556100358206) (lf 134704470204565) (lf 134704470204565)) (lf 3391773)) (node (node (lf 29139004497941) (lf 756688302966538264) (lf 29139004497941) (lf 29139004497941)) (node (lf 12752142506) (lf 114358336749576) (lf 12752142506) (lf 12752142506)) (lf 15101305041) (lf 3539279)) (node (node (lf 1288063580368977934) (lf 864783491727163420) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 57729796874309) (lf 1163278) (lf 57729796874309) (lf 57729796874309)) (lf 1049465172316979368) (lf 734173610880778264)))) (node (node (node (node (lf 1204363) (lf 92369915805724) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 1144013269854748700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595131529) (lf 93468420816916) (lf 128106595131529) (lf 128106595131529)) (lf 15906726061)) (node (node (lf 110511187435657) (lf 864790088998453300) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 9371900839435329765406) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 134151425392676) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1941725)) (node (node (lf 13892706439) (lf 927820693310242832) (lf 13892706439) (lf 13892706439)) (node (lf 97318390276241) (lf 7600959383852160712768) (lf 97318390276241) (lf 97318390276241)) (lf 729173) (lf 3162411)) (node (node (lf 2080579607) (lf 6346436649659320827928) (lf 2080579607) (lf 2080579607)) (node (lf 175926223028272) (lf 129751499767816) (lf 175926223028272) (lf 175926223028272)) (lf 1876069) (lf 3195235))) (node (node (node (lf 4630814725) (lf 113254932439068) (lf 4630814725) (lf 4630814725)) (node (lf 15503515783) (lf 954876376337989660) (lf 15503515783) (lf 15503515783)) (node (lf 13758980235) (lf 93469628776486) (lf 13758980235) (lf 13758980235)) (lf 16040911055)) (node (node (lf 10403045515) (lf 927847081589628992) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 9371810772940340330536) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448785) (lf 97867943788586) (lf 5436448785) (lf 5436448785)) (lf 3195139)) (node (node (lf 10035389090457605750792) (lf 7379454313390888255504) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1387172460461588500) (lf 8265060189303468556360) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 761883) (lf 3375425)) (node (node (lf 1261056275853262868) (lf 7379562404179991855128) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 125907840344261) (lf 93467883945996) (lf 125907840344261) (lf 125907840344261)) (lf 16443547845) (lf 3375481))) (node (node (node (lf 4764852231) (lf 878307491057238046) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 7379472335485979164702) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 1556542) (lf 130305886871749) (lf 130305886871749)) (lf 1657384043480219696)) (node (node (lf 81000834017453136196747268) (lf 927853686511222860) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819194023) (lf 7600923344060025405484) (lf 12819194023) (lf 12819194023)) (node (lf 941365585509941392) (lf 8560145030894435418160) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244303)) (node (node (lf 3422724115) (lf 7822284257551779889168) (lf 3422724115) (lf 3422724115)) (node (lf 12953493673) (lf 76974940848136) (lf 12953493673) (lf 12953493673)) (lf 15101305045) (lf 3424585)) (node (node (lf 1269907) (lf 756691601501437980) (lf 1269907) (lf 1269907)) (node (lf 6912860231) (lf 7674638245168773726220) (lf 6912860231) (lf 6912860231)) (lf 9076870068535266164902) (lf 3539327))) (node (node (node (lf 40134926016521) (lf 864783498371137576) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 7822284265248361283614) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 130857453863016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547861)) (node (node (lf 17043571204103) (lf 5829855753602429288464) (lf 17043571204103) (lf 17043571204103)) (node (lf 3288703017) (lf 7527136372163099492404) (lf 3288703017) (lf 3288703017)) (node (lf 1098997070629994644) (lf 130855037943876) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3522845)) (node (node (lf 46731190509573) (lf 900803493189877784) (lf 46731190509573) (lf 46731190509573)) (node (lf 104465551409306) (lf 6125057697579801018376) (lf 104465551409306) (lf 104465551409306)) (lf 1892581) (lf 3473749)) (node (node (lf 104464276209806) (lf 954855485616750620) (lf 104464276209806) (lf 104464276209806)) (node (lf 99135754527527676485877828) (lf 90169483231246) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8255283307) (lf 774702703288090648)))) (node (node (node (node (lf 1597587) (lf 98959536447516) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 954868679756480540) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 114359142055956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 130307497500845)) (node (node (lf 7379382255801213173892) (lf 1008905283517022260) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532859376786292772) (lf 7822194198753371848744) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465229) (lf 93469628776486) (lf 5436465229) (lf 5436465229)) (lf 210015244730430)) (node (node (lf 9346855575561) (lf 6198817656675055681552) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 7600977398250670227520) (lf 1466419) (lf 1466419)) (lf 6510288921) (lf 3244337)) (node (node (lf 2080563207) (lf 7084324427007554584600) (lf 2080563207) (lf 2080563207)) (node (lf 1581233) (lf 8781695088973470040072) (lf 1581233) (lf 1581233)) (lf 7315693637) (lf 3342701))) (node (node (node (lf 13221568645) (lf 116559171977244) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1144030862041055260) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 127554489745446) (lf 1679437) (lf 1679437)) (lf 7449976913)) (node (node (lf 13624500363) (lf 954868679756505152) (lf 13624500363) (lf 13624500363)) (node (lf 1062944631225090188) (lf 9371846801737359360040) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223377) (lf 129753781469226) (lf 6510223377) (lf 6510223377)) (lf 3293443)) (node (node (lf 114908697059469) (lf 7527046280379342618640) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573477) (lf 9371954905720602493000) (lf 134702322573477) (lf 134702322573477)) (lf 1558312547454107674) (lf 3506497)) (node (node (lf 10268893333) (lf 8265006119719660945432) (lf 10268893333) (lf 10268893333)) (node (lf 125907571875973) (lf 107761535320076) (lf 125907571875973) (lf 125907571875973)) (lf 7047274567) (lf 3473785))) (node (node (node (lf 11208302727) (lf 900827138461597726) (lf 11208302727) (lf 11208302727)) (node (lf 15637749927) (lf 8264916051025648255006) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 1933420) (lf 114912724033677) (lf 114912724033677)) (lf 16577880243)) (node (node (lf 95117487743109) (lf 1144026468625399884) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583339) (lf 7527172396562072010796) (lf 16040583339) (lf 16040583339)) (node (lf 1744981) (lf 8707800048277673082928) (lf 1744981) (lf 1744981)) (lf 3522833)) (node (node (lf 12013723795) (lf 7822338300747308433424) (lf 12013723795) (lf 12013723795)) (node (lf 12886376616) (lf 6493893499862860808200) (lf 12886376616) (lf 12886376616)) (lf 1810645) (lf 3440973)) (node (node (lf 1279072873654468628) (lf 900806791724777500) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15503794375) (lf 107761535320076) (lf 15503794375) (lf 15503794375)) (lf 860233) (lf 878288798419763216))) (node (node (node (lf 84122371432583) (lf 927833893154439208) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 7600959365160463040542) (lf 11611234443) (lf 11611234443)) (node (lf 12322785372643846045710) (lf 7674593222366639472676) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 1103514964915290292)) (node (node (lf 87420906365067) (lf 7084234350616960499728) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416572945) (lf 9371810779537410097204) (lf 35737416572945) (lf 35737416572945)) (node (lf 581655) (lf 134154378182736) (lf 581655) (lf 581655)) (lf 3473695)) (node (node (lf 117110136283283) (lf 1008889885857382424) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956063) (lf 8560027915313891016712) (lf 69823350956063) (lf 69823350956063)) (lf 1876131) (lf 3424599)) (node (node (lf 319523) (lf 900814488306286620) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 7674638246268285353998) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726091) (lf 864774695634100248))))) (node (node (node (node (node (lf 1204357) (lf 927848735823216664) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 1144008871808172060) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 8560226076996030562318) (lf 128107132035271) (lf 128107132035271)) (lf 1071986469458493610)) (node (node (lf 110512261111943) (lf 864785690750451747) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417261) (lf 7822338308443889827870) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 8560081973902582349860) (lf 114912858300559) (lf 114912858300559)) (lf 25233883240)) (node (node (lf 113809185431687) (lf 9371630615761105649680) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879686313) (lf 9371864822732938641460) (lf 11879686313) (lf 11879686313)) (node (lf 2023623) (lf 8781695118660283990078) (lf 2023623) (lf 2023623)) (lf 3227941)) (node (node (lf 810731505810817156) (lf 7084261376612771282968) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564831) (lf 8781397851398063046664) (lf 1564831) (lf 1564831)) (lf 1990891) (lf 3375457))) (node (node (node (lf 2483101701) (lf 107215269134364) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 954873077803057180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443753096) (lf 93469494558756) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8523735119)) (node (node (lf 1006739467) (lf 900825489529700416) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 8264952085320225423400) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412305) (lf 127554489745446) (lf 53331750412305) (lf 53331750412305)) (lf 17114718399)) (node (node (lf 44533509398543) (lf 7526983229984559317008) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089970077883973778) (lf 8265069192104676802624) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 14564368585) (lf 3391797)) (node (node (lf 10268893319) (lf 8264916047727113371672) (lf 10268893319) (lf 10268893319)) (node (lf 1663171) (lf 81373255860236) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3441009))) (node (node (node (lf 13221666949) (lf 139648916504604) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 7379454321087469649950) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827885064449117683724) (lf 1441840) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315726417)) (node (node (lf 42333143932939) (lf 1008913531800387648) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040468651) (lf 9371954888128416448552) (lf 16040468651) (lf 16040468651)) (node (lf 114912858284177) (lf 107763951239216) (lf 114912858284177) (lf 114912858284177)) (lf 3178761)) (node (node (lf 114910844559497) (lf 7084360451406527102992) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702322458773) (lf 9371954907919625748556) (lf 134702322458773) (lf 134702322458773)) (lf 1810525) (lf 3227973)) (node (node (lf 972861642219094152) (lf 7822338305145354944536) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7822338331541218279556) (lf 90169349013516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577798375) (lf 3416479))) (node (node (node (lf 11208417415) (lf 1008913529518686238) (lf 11208417415) (lf 11208417415)) (node (lf 11342749833) (lf 7600869293167915466782) (lf 11342749833) (lf 11342749833)) (node (lf 121509793800333) (lf 114362363281476) (lf 121509793800333) (lf 121509793800333)) (lf 7852564565)) (node (node (lf 918813498284261508) (lf 1008922877850550356) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 855780697633505422) (lf 7822338316140471222316) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 134704738771141) (lf 114361155321906) (lf 134704738771141) (lf 134704738771141)) (lf 3490073)) (node (node (lf 46730922074131) (lf 9371900831738748370960) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819259547) (lf 96766150443016) (lf 12819259547) (lf 12819259547)) (lf 193520556802136) (lf 3440975)) (node (node (lf 1288046537603203086) (lf 1144001175226662940) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1646665) (lf 134149814779916) (lf 1646665) (lf 1646665)) (lf 128108474212521) (lf 1008913528579162128)))) (node (node (node (node (lf 1204359) (lf 1144021517937393688) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 927840484519739420) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455598217) (lf 114359142055956) (lf 114912455598217) (lf 114912455598217)) (lf 7315497005)) (node (node (lf 110511187370117) (lf 1144021519279570988) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741897609229) (lf 8265069173412979130398) (lf 24741897609229) (lf 24741897609229)) (node (lf 936862535504150670) (lf 127554355527716) (lf 936862535504150670) (lf 936862535504150670)) (lf 8523833459)) (node (node (lf 10671480971) (lf 864770297587531792) (lf 10671480971) (lf 10671480971)) (node (lf 11879653521) (lf 9371900851529957670964) (lf 11879653521) (lf 11879653521)) (node (lf 1777753) (lf 8781695128555888640080) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 954862087250813060) (lf 7822131139562495524888) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1581121) (lf 107761266884616) (lf 1581121) (lf 1581121)) (lf 1990819) (lf 3490145))) (node (node (node (lf 4630618117) (lf 109964249595932) (lf 4630618117) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 954875276826345500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214667) (lf 127554355527716) (lf 5302214667) (lf 5302214667)) (lf 17114718443)) (node (node (lf 10403029131) (lf 918841539252813888) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 7600923341861002149928) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388905489) (lf 8707908129171172032550) (lf 44535388905489) (lf 44535388905489)) (lf 1843393)) (node (node (lf 44533509398537) (lf 9371657637358869921808) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412501) (lf 9371954901322555981888) (lf 64324987412501) (lf 64324987412501)) (lf 14564270233) (lf 3424567)) (node (node (lf 13745439023113) (lf 7822230218754297856024) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115941660810297348) (lf 7674512144379207122956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443613413) (lf 3195253))) (node (node (node (lf 2617319431) (lf 810737553727979550) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824421) (lf 9371702681051725103134) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082885) (lf 129754184122416) (lf 114912724082885) (lf 114912724082885)) (lf 1657385143260479568)) (node (node (lf 42334217707533) (lf 927851487487967304) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819243151) (lf 9371756731943835041836) (lf 12819243151) (lf 12819243151)) (node (lf 123709085556881) (lf 130853695766576) (lf 123709085556881) (lf 123709085556881)) (lf 3178765)) (node (node (lf 936845489248256140) (lf 7379562399781945344016) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 170427658059798) (lf 76974940848136) (lf 170427658059798) (lf 170427658059798)) (lf 6241820749) (lf 3293511)) (node (node (lf 10671579283) (lf 8265096191712208519192) (lf 10671579283) (lf 10671579283)) (node (lf 1630279) (lf 8560036924712169029644) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 3441023))) (node (node (node (lf 40133852209157) (lf 878296496611885096) (lf 40133852209157) (lf 40133852209157)) (node (lf 15637815465) (lf 7379562407478526738462) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 127557308317776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662549)) (node (node (lf 918828891648401540) (lf 1144037461594194016) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071961176731336846) (lf 9371900847131911159852) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1098999269854716100) (lf 114362363281476) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3440925)) (node (node (lf 46731190542357) (lf 774702701744455704) (lf 46731190542357) (lf 46731190542357)) (node (lf 12752142490) (lf 127552476479496) (lf 12752142490) (lf 12752142490)) (lf 15101272273) (lf 3375445)) (node (node (lf 10551816850382935736334) (lf 900812289282998300) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 44535120437257) (lf 104463134605326) (lf 44535120437257) (lf 44535120437257)) (lf 128108541313192) (lf 878288798956634136)))) (node (node (node (node (lf 1335435) (lf 107213658325020) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 900825483422728220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668971721) (lf 96766955749396) (lf 128107668971721) (lf 128107668971721)) (lf 130307900154029)) (node (node (lf 110512261177481) (lf 927848737702264884) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926672416805) (lf 9371954882630858309662) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 8560226089090658467876) (lf 1712209) (lf 1712209)) (lf 16376496348)) (node (node (lf 13892837519) (lf 954842291477118992) (lf 13892837519) (lf 13892837519)) (node (lf 106114751766673) (lf 7822320312737077985344) (lf 106114751766673) (lf 106114751766673)) (lf 5973385241) (lf 3244331)) (node (node (lf 1677910023) (lf 7084306412609045069848) (lf 1677910023) (lf 1677910023)) (node (lf 175926223028272) (lf 130851011411976) (lf 175926223028272) (lf 175926223028272)) (lf 7852597349) (lf 3260771))) (node (node (node (lf 9463472261) (lf 113260637044764) (lf 9463472261) (lf 9463472261)) (node (lf 1035920284480454790) (lf 1008919572671741980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772278987) (lf 96768163708966) (lf 15772278987) (lf 15772278987)) (lf 17114718415)) (node (node (lf 11476787339) (lf 927848738507571264) (lf 11476787339) (lf 11476787339)) (node (lf 792728653582860428) (lf 7527172394363048755240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223433) (lf 107763548586026) (lf 6510223433) (lf 6510223433)) (lf 3252619)) (node (node (lf 10035389090457605734408) (lf 7822176171160722800656) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12148170917) (lf 9371864833728054919240) (lf 12148170917) (lf 12148170917)) (lf 1007691) (lf 3408193)) (node (node (lf 10330573011789929414664) (lf 7527136356769936703512) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 112713432342661) (lf 96766418878476) (lf 112713432342661) (lf 112713432342661)) (lf 16443547813) (lf 3408249))) (node (node (node (lf 4765048839) (lf 900806791724818462) (lf 4765048839) (lf 4765048839)) (node (lf 11879653543) (lf 7527046288075924013086) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 1605700) (lf 112713566560397) (lf 112713566560397)) (lf 7852679219)) (node (node (lf 95117487743115) (lf 954875284275494988) (lf 95117487743115) (lf 95117487743115)) (node (lf 11476983951) (lf 7822284272944942678060) (lf 11476983951) (lf 11476983951)) (node (lf 1008921229322190992) (lf 8707718983484380266544) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3375377)) (node (node (lf 10134659219) (lf 8265006115321614434320) (lf 10134659219) (lf 10134659219)) (node (lf 12953493657) (lf 7231754255613330292744) (lf 12953493657) (lf 12953493657)) (lf 15101305037) (lf 3457353)) (node (node (lf 1269899) (lf 774706000279355420) (lf 1269899) (lf 1269899)) (node (lf 5302181895) (lf 8560081960708442816524) (lf 5302181895) (lf 5302181895)) (lf 1908841) (lf 878285499884830736))) (node (node (node (lf 40134926082057) (lf 864783491928686632) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736873683535806474) (lf 8265006123018195828766) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898083468) (lf 130857722298476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443547829)) (node (node (lf 43432789811215) (lf 6198790635077291409424) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416605713) (lf 7600923348458071916596) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098999269653250196) (lf 127557308317776) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3359007)) (node (node (lf 46732801187861) (lf 918817891967795224) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 6493992579054663139336) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 3539285)) (node (node (lf 104464276177038) (lf 1008898681950502940) (lf 104464276177038) (lf 104464276177038)) (node (lf 99135164195684672269221896) (lf 91268994875406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7315742763) (lf 878296495538143256)))) (node (node (node (node (lf 7158066364012550996100) (lf 98966985670684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 1008911876090232860) (lf 125906229469349) (lf 125906229469349)) (node (lf 7969930299079227113608) (lf 127553281785876) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906480301)) (node (node (lf 7379454313395251101828) (lf 1008913530995081268) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068532859376786292748) (lf 8264916056523206393896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523155985) (lf 96768163708966) (lf 44535523155985) (lf 44535523155985)) (lf 210015244632126)) (node (node (lf 26939175854093) (lf 6346391609265000529936) (lf 26939175854093) (lf 26939175854093)) (node (lf 11289920812058490978322) (lf 7822338327135587500096) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 729161) (lf 3195187)) (node (node (lf 253975) (lf 7379472332187444281368) (lf 253975) (lf 253975)) (node (lf 565315) (lf 78074720927756) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3211631))) (node (node (node (lf 10000375941) (lf 116553870237724) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 1144037459110920220) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 129753513033766) (lf 44535388872717) (lf 44535388872717)) (lf 7449976881)) (node (node (lf 7453250302387237781643) (lf 954870336271843392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693858444) (lf 7822338313941447966760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858317001) (lf 130853293113386) (lf 114912858317001) (lf 114912858317001)) (lf 3326211)) (node (node (lf 114910844559503) (lf 7600833256674315042832) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322573461) (lf 7822347340931912024140) (lf 134702322573461) (lf 134702322573461)) (lf 1810635) (lf 3522881)) (node (node (lf 10268893321) (lf 9371810764144247308312) (lf 10268893321) (lf 10268893321)) (node (lf 125908377247941) (lf 114358605185036) (lf 125908377247941) (lf 125908377247941)) (lf 7047274535) (lf 3506553))) (node (node (node (lf 13355786375) (lf 927848736225869854) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 9371720695450234617886) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960662733) (lf 1949806) (lf 130306960662733) (lf 130306960662733)) (lf 135256306770098)) (node (node (lf 112709673787525) (lf 954876383787122766) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040419471) (lf 7600959372857044434988) (lf 16040419471) (lf 16040419471)) (node (lf 64327135043605) (lf 8781587024572645507120) (lf 64327135043605) (lf 64327135043605)) (lf 3375385)) (node (node (lf 12013756563) (lf 8265060158517142978576) (lf 12013756563) (lf 12013756563)) (node (lf 12886376600) (lf 78074452492296) (lf 12886376600) (lf 12886376600)) (lf 1810637) (lf 3457357)) (node (node (lf 1279072873654468620) (lf 918821190502694940) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13490512007) (lf 114358605185036) (lf 13490512007) (lf 13490512007)) (lf 860201) (lf 864780748316999696))) (node (node (node (lf 92918464454791) (lf 927848736896958504) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 7822320294045380313118) (lf 15772000427) (lf 15772000427)) (node (lf 12322920481182758551566) (lf 8560036937906308562980) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 17114783987)) (node (node (lf 9731956875) (lf 7379382255796850196496) (lf 9731956875) (lf 9731956875)) (node (lf 4362477609) (lf 7822320306140008218676) (lf 4362477609) (lf 4362477609)) (node (lf 188022394503190) (lf 129757942218856) (lf 188022394503190) (lf 188022394503190)) (lf 3490079)) (node (node (lf 99516071190661) (lf 1143997876691763224) (lf 99516071190661) (lf 99516071190661)) (node (lf 8523341855) (lf 8781388844198808289288) (lf 8523341855) (lf 8523341855)) (lf 1925351) (lf 3490135)) (node (node (lf 352291) (lf 918828887084204060) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 107761669537806) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726059) (lf 864780748853870616))))))
set_option maxRecDepth 524288 in
private def p29291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c29b847e9d0f10c42a24e858a8611d2741c6090d2d3a0628d8d210cd6372273fc1b51b6a1a2273ec6eb03bd1dce0bb85510cd61dca73dc62718bd39e62a8816f032a374a69dcd3b03d139de2f78c5a9ceb15041b74e738cf213ca738c10502a137ee6fd81e89b8337041ca4e6f8f121f1c376854d1cdb058c0ee4e6b81e23822734cd570f6d399e044807d003d399633586889cc700dc0744e618f961caa72fcd7b0e5539766f287b49cb70f443bcc7cb0ef213fa72cc67f0d02164a6f3cde7072d347629d8ddc954314a42794a9f8cc21a2239fc7410e7d2a763e887698f561da254ccd1d0a72077a520c73910df0c0c1cc486d90da21bc52049e982de06d2437c9e91b8a2a6443789e91b8a2a640e5851b0a9a159c3c387cb0dee347c1bf86ad15412a6e28d89958a9a159a436c9e910da14144ca8a9f0a5a38e41b149958a0a38e454c8e51132a2a82436c86d13d126561c589319b7a0d8a436ce5310da21be3578a9e90db21b4437851b0a9a159c3c3878f0f161f2c3c887bb0e561efc3718e5906ee074c71c8dbd03ea06440d581a9132a04240878e291a4e06e4498801f02c605bc3308073153a2a6c1dd84f49cb3074c71c83830322395e1b78e55863a0d32729c1d31ca60e1c0f94e53834a0d8a728c37b1c07146c2a68e029c9f074c726c383021207d2725c38b1a5539260c184f29c8f147c722c5dd0d15158e28c84b70ac5390e0858d4a9c83172c2f64e3f9a32007a71ec5ad044938ee2858e39870634aa71bc10d1a9538d63e587c91bc138ce2a68dda9c63376c0ca8e2f8f2607a4380c7410e0138b62ab84cf0ae138ae37d834d0e5f1eec3974e298a9a389e28e8ddb036a38963c58e238f761b8a6f6c7cb1bd9388618e836e9c3f1cd439e87cb0f221bdc3c781e90a6a159a6e1cdc303d138761bd8dd99bb237826e0cdc10f91386e1c38d2a9c330e1c6de4def9bde1bda70bc03f030e00540764e158f961bdc6974e1387161aa2708c55b09e5383e1d984ee9c1b130c218846e9c1703c40ef8e0981820522703c7910f1d38162fd80ee9c0737a42b34e01833206d26ffc1dd1bfb372c37040a59a7a06d2051c0a3000602926fdc6f71bf31f2c6fbc735072937d62e28df38b4e17b2317c62f0c66164a6f8cd210f0e1f2c37b8d1e9bdf1f2c3c34ded8f921a726f5c1d101fa07c26e9c5171ba537a61c98de78f1e1e4439e4de58f961f226f1c7cb0f9237726f0c37b0d39377e0e98d2b06de06a41934ddd86fe1a726edc51d0acd37663e487cb1baf1cd41c94dd587b610923b8c3ff0ea71dc43e387529ba713940da8dd18ee21f1c370477389ca1dcc3dd8dcf8dde077237fc7910dfd37366a681dc9b971f1c3764dc98d12371e3c787910f7d37161bc8d2f1b870e4c37b8dc18f961cd26dfc6f70f961baa6dec1a51a55084e01a82129b77156c1d984f09b73148c0dc4d4188723502386c0790e1a1f0c36345d18ba617442864069840a174c0344db7807e03b26dac7bf1b671e443734db18b963652077c5a70c4103ae075800501dd36be2d385cb04b217aa030c0610a1909de05582769b5b15542794dab8b92107a22bc5451a32115c0764da984120cec32d83269b4f36243814da581da368e22c846b0a8936860ad803f030d367e2fb86109b3b0f7c00f4d9b873e137c1d74d178412345a6ccc15b0319365e293850c9b2b169c2f54d938b5217aa034c069046d356e0238d5a9b23075c0ea801e9b1f0e041b646d18f8a1b426bdc7cb0f691ade38b86b71af51ace35980009b1b07541b746b58d6a00023cdc7b30f350f361d184690799119629384f288ab119422a85448dd306e4362c6c50dd1362e1d183cc8f6301a428647a1873e0ec43a4c66d0e921e843d8479d8ae61c3c3e287948d831b043ce4d898f861c32390c203009216e411447118b8a17aa35bc6b70e211c562fe85448d771aec39046cf8e2a1b3a6c3c3a3009216e41e446a78d4e1ac26c2c3a3009216e41e547158f861c526c1c5ff0c411c7e38784778f8a1c7a238c4770a7e11c26c0c7b30e8d35fe10180490b72089a383c7b30e0d35f62aa85250ae135ee0ff8053045d35e63e586f69aef17142f44d7589fe1bec3dd877c9ae7196c19e867c9ae3013c2df822e9adf02f42a24d6d8d1635ae1cb8d698f721eec39c4a478bba177c5234d678f7a35963d587569ac714ac26885708be3177453145ef8be215d42f74b7d848608ec5be4d618982357e218848e9abb02c415280e488071044201850c884f074400f4421884e14042104d5b874613b42da83cc8d4b1a9435846018c0215126acc7891aaf1f1c3b84d558aa2138c0ed8d538ee635463dd86ee9a9f15340ed85651a9b1bb43e38788976310ac222476b976209845db46c38d861daa6a5c3db086212fc2474d4984f60c1c1764d4784f60dc26a2c4c51a870f6c2494d4187b613142474d3f85be0dc269ec6f70f961b7a69dc69d1a731bfc3c887d29a6f18142a24d358352073c0fc4d338c2618642c94d31860612d406681329a5f072c6924d2d8c2a186c2c94d2b83a607ca694c5070a0602642114d278a461a22692c3791a3d348e320863d19fd348628885490acd347e0cf81e89a3b152c25984449a3714742b14d19815e02cc2a24d1782b60c9a5bdc1fb04252d5e5bd802d004e2d5a5bdcbc900462dea68ac03f01cd) (ReplayFast.packedGroup 6 0x3d7e2d583c89eb31f0c3c58e230ef61e243a587871d9a15342918e9f036a13f4344868b0cc2175c2ee8f5915a20ea42938e0f1e822b4c56a842b08863d7631d847a9d3f1574291816302da1f1c5648e9f15a13d6e3bd8f1c9eb3175c2ee842115a13d5e05880ec8f2f1b7c3708d791b961e5a7aac6611a4d3d4e33084f69ea301242dc822a9ae3371c2b54d1b8bba1a325bec78b0ad51f2e3c3856a8f8f1dec72247c5885611ea3e1c54d1a351eee766847a8f7313bc279818507911ece02383c88f5f3744271479783ce076c07880c10f2d1eae22885448f43189c23d47998b560f123cbc30f02991ad6012816700f21ad436447958f9227ea3c8c039007a13c23c2c05f0a191e0e2d087a084271694109427783fa09da3a0c24116f90c7e1228d7084f3080418f422f83fa08ba0ffc1ff04f10eb61cf83ac875f0e7c1d743b1873e0ec210bc1fb042d08560fd8214842307ec10847298e821ca23a7c7910e9d1bce3c886f28d971ecc365477d8f8a1df235ac7c50d691e063e287ae8e8b1f143a247058f8a1c123afc7ab0ebd1b6e3d586da89ff1eec27f477b8f761ee23adc7c70ef51d2e3e3875a8e4f1f1c39347198f8e1c6229ec7cb0a791cce399874a8d7f1e1435f46cd8f0a1b321ecc7c307b11ace3e186b28ae71e5c2b9477f8f3215ca3bec7950ae514f63c0853c8ef71e0c29e44ff8efa13fa3a7c77f09fd1d363bd84fe87b31d341ec46bf8e9e0f62000c6bf00011ae635c80009e9f0cec32d815d064d383e293855b1c1d3d360d281f29cfb157473e4d738b6e35ca115c203045508a61018228878b0e8c1e243cb87460f2a112c2030449089e10182268447080c1114237840a08da21dc3a708750f1e1d183c687930e8c1e443e5874a0f92193c209064d3cae2958f2a9e9719fc32f4f498346071a7a3c10d1ac13d1601e809a9e8714e423e4f4187b6131c2124ee3894a3b8c0868ad49e7f10ac2214f3d83323cee28e81b91c4a346a374c51d0dd2348279cc43108e51ba637487929e6f1a4c2384f35899a107a756c5810bd539f633a8eac926305cc49846f78dee1f2c73e4f338c46189c56a83db098a3cc6246853f0ae11e6e18086528e8f1e6c3a347618f221d82797c1cb03b91d4e3a983f48dcf01dc37340fd81fa040c00f4f2d9c96294a795c557099615c23abc421083e16a42e485ea8dcf148c2f18f250d1613f43de87bf0f561e443ab86e707f606c4794c3a91e4f058c2784f258a4601dc2f18f239dda06e2790c557098211b278fc7b70d093c76291868a9e3706540f44f198bbe0bfc7674e3d840638f278bc51f0d153c560b184f29af70dec6b647639af61d8a789c4c308d93c462a086968eab1eec3aa4f0f8e720e4a37ac7410de93c360e58ed69e1704240a84f098d1637b43da4f07819a2efa6fcc5230bbe38cc3c7cdf90f1d39262948e489e0b03042244f039d9a1d42780c0df003d0ee62778e0f07721882760c16d1d573b041cc46e39d561b8a77fc16d0aa224c63358dd28f9324c46e287c89dfb154477dc16f1ba538561bc8e151bed3be61bc8d6c9def1eec3dc868a9deb372c39b4ef385fe3b22752c7550f761b623e4c93110da1f244ce85df0a463a94776cdf90dcd3a562a88e949dd30f441fe4ea79d9a1b5a3e4cea71dde24c475385591dd2147c5688d631272145456b81cb10da0c6c1808ef31ac624e429681cb1c1e3bb456980eb0dd6033425a87cb0f922f52779c86d0bbe198434387b51de31f2c37b8ed69dd33a9c7748eef8d562b6a774c86d1262072c7744eed8a5a13cc0b18e0f1ac62b4c49c8e8d8aa63a32775c6550f721eec3d347c9892e13143e48ad49dd3177c76b86f70f961ed43454ee787560fd2772c17703b93b8e25884b7094a2b4c5688d4b15a93a9e4988dc51d4d1af600087850d793b862a681cb1c61392633c8e489dbf06540da4aa18aba2a8276ec4350a893b6e54d8e150f0d3b6603881b89daf0dfc68f46ed8f121f1c37681de9d4f3a9c56c4ed58bc61a2a752c1951d493b4e297809502a6054405680ed008600fc20f8ed18a12071a729cd650dc924c67298a5310da0bfc2ef89311306148c767c68b1d6b1ee4755c7bb1d5524c64988e5310da177c52982ff0d56297c2ac852d1d6a0c6c48f886d0bbe15c462685ef0996295c07580cd176d3ad62968d630ae2295424b84c90a3e29645c3c68b0c4e3ad43de46dd8e821b725bfcb9d16fe08fc5c34ecd8f961d8a765c5c50c713b262ef8d6c837700dc07241b1837613ec0d84ec78a7614cc0ee4ec5869a3b0e19781dc9d8306d475fce230e713af628a81770cd615442724ebb819a127c0994eb98086039275bc37b07253ad632987a98f561ea2759cad3019a078a758c38b1d5f074c1b88d2b0a16384c16f81f49d5b0ee42774eab8e720e62754c6770d2d3a9e74d886c9d4b06d40dc816302da05bc03b8ac915ae2b44751c55d1d3f19e42324e9d871636f26fcc7910f7e1a2a395cdf90e5527a628b89e89c931574724493190da3a7474f89311d362972750c78f0f221cf41cc4e9f86ee0e1c7018a5c9bcf379c54d4e9d95b23a6e2a68e998a36159c3c787910f7e146c74bc5df0d153a560b781dc9cff148c73f4d518aa603343718d5103b53a4e73486889d2306140be801e9d1f157434b4e8d819a076a3e4c7c90ec63a2e31380f71d13)) (q (ReplayFast.packedGroup 6 0x151209ac07502693cf62a485649bdf37bc6904d399a721a7a799c50b03f13bde398872f0dfe3bbe3e78d1c95b716cc56cc04104552b5e0438091003d179e2f285e70b252b566908dc71a4d2b4e142837095a303dc0984ac981ee079a529cd81075927ee0cc8f92933b01c479e49398e661c2a318c1db1e522ec2316c6310c5a164a3e1c5b1079118962ee851f08560f443138ef708f5121e56c8625159215543e18ad10bba147c3558adb15ae27ec6be81bd0d161ed46bc8de5133a2b547868a5303a6151424381f08f87189456c852d15921aac56d8ff915a635f424b84c51e662b5421587c309f23bbc4ce47c39ff22b4c3128ac913f62b642aa8d63127203346be84c515aa14b43558adb0aa6125c4ce87cd0f9e1d2c3bd8bb10f861a2277bcef70ecd3fe656c86ab15b63cac5688ac91afa177428f84c115aa1a2c7fc87b495af189456c852d1592155427884f30cc216d456b89fb0d562b6c7fd8ad10792147c2ee87911f96071c37d8191034a294c1bf8ffd839607a27fdc62515b214b456485550d562b6c56b89fb15a6154c27883a91afa125c6b184c512722b540668bb10eb23fe66f2899c9feb0f942864ad78c4a2b6456485550a5a13cc6be84f11e562b442608ad507a219841d484970a3e17741fa8d650f7a1a12564cad713f614547fa8ac89fef3c7c2704ff58c4a27ec1ac87c89fe717743138ef70ece1f3c7cd4ff189ca3c7e6ab8f1e8e9f1d3c3df4fef8dd635e47668fbd9f7a079a68dc51f1a353fb61f081151ac13fae75d863f08912b267cf8ac89fd3067c0f34fe78cc23f7a7eec54d0a363f727f2c7010f813f8e7978fe19a9a159a7efc6891fbb1efc7ecce070acd3cb605680e496fb141c2124ad98c4a2df44fd8ad902c6153428d85670f12372c0de86b113f615347978f2c9f1f0f6c2464b7d8c4a3e3c2ae852915b213cc330851b1fb22b4425b85dd1f962df27edc083034e071a7eccad91f1e146c2ae86250a5213cc3308dbb15a612c42a58dc99b9215927ebc77b0d111a362ef868c9fab14dc2244fd38a06142c0e34fd18b6a0f2a7e7c3d10f89044e0878113003d3f363c58fcb8ef61a127e4c23100d5120624081230ca53f1e31b84949f8316e46c54c2d98de30ec11f8c2c9f7b13f423e4fa789361f127c7c62515b22b5c2a4851113f61f242b387891aae3af41ac8ac89f0f107c1d484e28bf717ec310499d8c4a189c34f837706fe36f452946258c4a26723e1c3a90cc213ba312c7c313f6189449c8f2b15a603ac0668bb89d673e9c370499d95a22674312893900e63f047c74e9f8a0e12523e1cfc715ae267456c851d0c4a24e44fd84bd0f861e2c3bd87551c4615747c38ad91f8e2b5c2ae899d13f6189449c84bd0f861e246e5854d0a4e3a7c7598ad9133a27ec3128939097a1f0c3c5877b1f8e2b5c28e8fbc9f4f03347d34fc7933a27ec312893915b212f43e18fc58f16388c7e1c19913d13f06291899c9f733ee434f4fbf8ed21f4434f47718756153c3b884e29f0f2b440398f869f7b2a7c7074fbb80860f227dcc0f106ee07d27dbc47b153a1a6a7c4c5210cc213dc1d48f8907ed3ed654f84f29f6714ec0ed4fb1801e061a7d7c7690df93eb6313869a9f5711b402183ca9d7311b40568eb89f5301cc7c74fa78aa6372c3a581db1f4b14e42224fa3807e03927d0c4330b253e7e75e866b1d253e76699843308d93e6e23d8f998a6e1a6a7cbc28306e103a668c80e89f2b35e46f28d1d9a3a3b5a7c9c66b02e639fa3a6c42508420f3c1d4874d1aae13827c8c0730a423e3e2ee8f8d9dda3e027c5c015030d3e2627e81b89f0f177478ac3ff07fa0ea427e81b30d0a058c7a946018cc23c52245c601091610ea7c2c3db091d3e0e21a846e9f0306640dc4f7f87a211f27bdc03d078d3b8e21985448c4b18947718f7b15a615646b184ad15a13df605680ec9ef73b8c3128e2d0a023cac56884a31e8e2b527bcc10d09213cde70783b31e6d3dde08681509eeb06540e581e69ee735642704f718a9a159c0e587871af2079a771cad91dc618926dfcdbf03cd3bbe54e847a9ce70eac27184430eeb1d7c3ba4887845a09ca3a9c54f0ea518967398625099e2b4c2688ad109922b544ce85211dde221c700475387561d4c2714eef87a210ac36f8ecd08f6189c7774f6f88f6193c361c6c30f5939ae23e8e6b0891221e0b1855913f605bc0b68ad7110e2b22739c99d033226744fd8e7315b13db60d4801e9ed7150c24a4f598cf213da444c5b507911e56078814a8c4b1e5431288889e1710c4246462580da1e547ac89fb0c4a15645298d6315a21774637826f1e153d9e74984e49eb33d643ca888996da09c404b888918dd3d664ce8f6715ae01b456c8f5913f53da618781509ecf2b644ce89fb02de15244ce851d1ecb15943c58f639c463802778c1a902c13a7e0b1816d09e619e456447af8aa605bc4f483ab0f5d39ce3e1878b1c46148c4f481b51d3e2b5a444c5dd15a11dfe35e877e910f14947394797821a124a312cf6315ae1aac56d899d032a072c03685230f2a22244438ef1159205b40da8e7f0dbe36cc3cb86690cca35e46f287bf0a66079c345869b0ef201342ec85dd0c4e189435f877e9de314944ce81950ab219e42798163036a3bc436f4f63933a065403687950aa205bc4f4879783961e5a7b0c3eb0ef1) (ReplayFast.packedGroup 6 0x18040da430d89de4224279408b81160d541868c471f52075481082fb15993ea61aa860306b626c4186838101163ea462382fb159a09ec1b690871b52422e27984ef02b6422602381869f53148c2938fa91601421e2a0837081170d541c08603113a227c4a5808b14d6421c3568b10a10f0dfc62a508386fe34e4786408b811603f2826c439003d40c62938dbaa00f12d40668bd48bfb17f421d4f9f8a4e10926f7c6210afe17a2045c319070a042482e81f5011614142a08dd3807e010c2784c0d80fe04140a440fda10203f2213c23105cd03f607e81d1a10207dc0fa81ab084d022e840905d021206ac0fa814903a2022c00f49af81fe041400f49ad811601fc00f4665808240c2301c6650d5e0d6c1aa8603136226bc4b889ad130a072c69087871af23b5c57fc6ad136526b61aa835b0cca180c35789b1135e105c1cd839d21020d541ad87fb0ff234843c3878b1cc21dec0e98e391c8a1a2c1b7837103ea14140c88509035626b42eb831d016e0d3c00f822d012209cc02484228c53067c0e5837f1bde07a2301c6650d5e0d5431486031425226e0e9836e8c071abc33283550c522c340b7855103320d6c20b86030752138c3bb86c513d1221e0e981f48c070d5431486af0cca2c340b7855103320d6c20b8887160a3f0c3d786e11602372c3a5900714d6180c4a584b5019a076c0e485390892183c1c18d471599180e18c8097070a4174084889902a21ab412e85e5098e0bbc17386030c71226628285090845221e1aa86290d5e1994586816f0aa206648268dd30abe05bc1cd86ad16221a5c443837f14d6074c0fa811702121514584894b08a212a4607488782de303240ecd271b8e38ca314c3550cca18a43568b0f103a29a41bf8ee1142120761aa86290cca0e741cd81991132226c28e9081142238cc3c3878b1cc21dec71181d31c720dbc1b8868b1c8a06e40fa85050a1206ac18e80b70bae2bfc0368423003e0d3c02488868dd3065480a46d3875a1d14369462995aa199c331866506aa08e435686288d7f0f84083848e8c533e7c0cc90150a3a348437487870f1635e47308de50ef21dec68e83a100a21a2c2de83eb103a27640e9838306de0c741a7822f0e1e1c4c3be86bf0d2218a434d4f9f8332405450a4ec58b362dec6d3822e8ccb3e7c7408664907f161c33e46658736199241dcc5318160cac614466586b61abc20b8f9f1d8a08e441f883b12f6066484186ad147a074c1b7831d210e0d3c18686650f9e1f4c3bd8e231c0e1a2c7c081b50ad616fc012831f009e0fcc38984ff0d9a1afc25380788ccb06640e9836f063a421c1a7822d107620fc84485670f161dec71186890d163e0433286690b7e0c7c387877d0d221a6c311862905de045c51a50898a661a6c31182ef022e189c51a50878e6239843978e070f6a1f3c2b3856b0d1614cc320869aa1073b141ad86af12f6105c4f19083210b1ab451e508383320dfc77b834d063a0dbc0e48ed7014a1bec1978fd6a103073c0d481f29de3073c778507d835238e27cfcec50d5e0d6c4be8ec50d5e27ec51d4ec58d5e0d6c7cf81cb082e41f4356819f1d8a05b40da80a50dc20dfc6ab8ebd16953b160cf89d3139e15440bb8ec4a0fb41f47cf854d06b61abc20b85670f0e1e246bc8d571d7a3c3483fc6ad13a141f67cf907b832a1cca762c1cb06fe3c3437c86fb1b96355c3978ec509c9000606480009f3f1abc826835b20ce3e7c4c786ad06b61abc1cd8f9f13a2074c0fa837105be045c73d89cca0f3066439950778912135a83ac03701cd41ce24d9071885611fa7cfc4171f3d41be3358c249cff198473f47738a2a1dca836c27b06d941ae313869ea0d30754193506782da302a7b6c16f18153d760d58f6c8f4312b421583d10f4139ce256842b1eba39ca832c16f0a2e418e0e580a4a0c305dc807c5510a2a403a82fc5151ecd396e0cf8e5a9383145428f89c0a0bb0e1482dc10903ed1d3e3a7868aa0b314ac26884249ba719846e94efb8aa2066477d505781e2030437b81e6a0ab072c78d5053819a154c0ef5051822e07d2749ce9309c1413e1a687310dfe347a826c35b06aa062a823d047209e4134659504f85120a545e8504d851e2f4a823cc85208e320a825c289052e32f2824c2911999411e1458bc6a08b160433e5043808a41062db822aa07f025c21044178a36105a052c195014a3c6a81ec0471b1540ee2998566882f145429189ce880f105c203850ca07317242e3850ca06f40dc2474771895a1dc281bc2e5091940d63a584488eeb153c224877509c940ce8128c60a06316cc15a822aa05f15247b3502d87363152815c54f201d40a61d584e2a04f371c2b2502598a60cb461450238a6a14cc69d50218702351a80fc27b056d40760cc8e7ea0372e7c5ad812917d5406625e8568a02f146c7f04f2f8a9a3cba70fc379033e387c1c94ff99ff210726ffc16d036935666ff81b2831f356475e418b831e001c0c5501582de38a2809c1171a9540460cc8e28a00b15448028d20a01f19ac7b34d3d9f8634f4786473382da38a2000c0cd01860eb43998000a01b0104072500b816e007a804c087003d3f167e28d20a00f372c2a8816f1e5d37360b785511b9940163c48dcb1e5d37366e68e32a00712cc4ce50019c4606ca7ffc17303693fee7ca87869ff300f46c54f93874e))) (q (q (ReplayFast.packedGroup 6 0x4476292911ca0870d1c8214e7d8a4e39f2826c3231e9540160bb90048943124c24883e12099122e25083d108f50f962a280b90915017e02f840507c944ce0e990d0a263074c0f8512f82a644b60a4810d09a544ae1888152971b0e8c1d285830af6149c5c651298b0615ec2f54f2187460e9c79050ab8a4a15542774d0f874e0e942648c81821a123a5c6c41d083e025c2f54b7f971a2dfc122824b190134362668ca0996302648934c9b9a1a336c31f8d0e98ff098c1134b9d81e201b40a44b8d973a32c411e8c9a970b152c8554b0b8aba15123a0cb0b171a1d0463f82471709449e1d183a50a5e108a84dd09b197144961b48544a247448c24d84ab119d448e46a84a1119940d62a5849b085640d45bd4ca187460e94643c0950a5e107a5c6cb0b171a321c11e8ca08ddb15243768b7aa2430994880511f81a20762153c2a70c4139ce45783ab117d10e60808439091d1d4e1e885530a420eac0b784e30ea61dbc7668e72a23b1554278511b81ee3fa288cc7871af23fa288bc3e709b144567fd85689c6314cc29d8e30a227408c55a43cd808616c41e651119196231c8118854a21f2cb4595902314e944363138a72a2170b042ea51098412081c1b9431f83fa0c7a883c141063543de87b836ea20b050c0725103801203b25d6c041175944062d690ff8082089a87ec2db06e543ee32b8278a1f316b413590e98076089a12fc25f21d143de1618372a1eb01e43668708a1e715fc31050f186f2275a2e7c5cf046d43be2c18235003d43b62e58236a1d7172c2f550e98b96439e02e8236a1cb1d547744f23832a3c8a871d02313a943861f384d2a1bf369c02945c1809e17022fcc5f903fd437608d80e680a7014c2e0c5c1045d185e30b8592a1b702b408c50d9839615340ed4f3d8ad215ac29884f908f92dee2888f3c86a7067c1bf8ef706a5009e0138b7aa1af14b471650d5894a11fa869c65b064d425601b813921292cc62588b30966b12742518b349663129425b8b30a1a3157c2a250cf882a16ac01e83ca95a3127c56850cd8a3215aa865c9b51c1e26da717c4f909fa38bc2b250c98c4e3efc3d050c797a6321414d8ccca18b00f42d584150791430e2ff85b30556188255dc5df0bba2aea860cc7718eb31443248c74a17f0aa402080eca17b177441750918a3615ac848878ca17715742af8d8aa173157c0764b8187ce17a25bbc009002e03925bac5df13dd2a962ee8aa496172c2c1248243049a2dd2585cb0b049608fc5c04b0b96162dda85bc5b7068619f285accbb191e0a2466550b3991e2f8414a8cca985f2dbc61e823d185d42c62ef886c996b322465a828f17b5426e646828f17bd2f46858909b17a20a445e3509b8526426a858cbe319220a3c65e50af852633e2856c003001e0622855c51b09623722854c23f04863212468c5dd11a1429e00880131cb12eb62d98226805b00c401a802d175942961028237002634b2851c6dd0f2542860668136a13f16dc11247298cd61ca284ecc8d17be0a54664509b8536320a84cc60306c1424e0458360a04f34647d147299d7a05dc3bb8729066931e6813868a9617091463c4aff85ea31223fdcd191ba603923fcc5b3044916f601f818c83c7154c06881e083b3076429a81e287d7171c34141cd897a12c4480408b87360d541ad808b15fe26143fd87f90c06157484081d306de0dc471c81f51b5202dc28281ab09e613bc023801e81170fac357808b0c060d540e6890d1c9e06645858a0b0b7a1e2a6ddc54b0ac92a662a584b10ac925262ae84f687d71abc0458e330f1607341aa8a990a3a180c1f585270f8e25221f5c6af01160664719878b07d6180a54cc6af01162bfc30183552126207428e8e330f16388c0cc81b900e638a40b187890e96372c53185271b762a6453250978086425605680e6a1270664719878b0aba18042828e38a11f02c40734a99819a153433084f507522a62727c51d097201cc2b58e251f012c2e28e8e330ace15ac486854b097228346dd8a0a9147081410182728f03011427b41cd8d5a0732336c045009213c20e6c6af0116147457f860306aa08e44518781039a3e04711878b1c6619b23c0c1991c5219b20e6c11b09ba0734336ce4f13b116f629383eb8aba18020e6c025033214742a6881d1c6605943c387890f1639843bd90930d16165c27f83a10b7a01441f580790d8e1b241ec86b30f020734217875b0d1e19b2451c1990d5e022c28e860306aa08e450a854d103a38a471981650cc2058c0b587890f161d2c3bd8e230d1606e427f806d0bae2284451811b079e01441f58b0300f2149c6dd8f410d8e13d42128b0716161acc1d48497018e2ec2811c19f0a360dfc8118d1d9ff6159a57fc39d07361abc045860306aa2bfc6b88c47211e3472710c15108ba052268ec19f0aba1ab468e8b0306fe3bdc76b834d0392388268ec19f0a36149c6dd86010f9e1e2c68e85670a962c1a300c77b1c4618026b8c51b096e35c47224dbb8a4e383c6dd866102c64072849c1fd04020d3a848c7a90ca12bfe1ce839b0d5e022c1ad835521220dfc57f5091833e146c624908f03d2072429a85670f0e395e7308e56a11f146c37d8d790ef61e1c345864d0ad540d681a87889c17382c0f3508d8df60f4427f50898a4606d2300c5230c02349a7d4c77b1c8d1d8e3b18e468c03) (ReplayFast.packedGroup 6 0x182814c54f0a2a067c2f191931daa1d3c3da87b707a639846f28d57069a1a74814869122a118362ef9193237a0f448f386630c1946f628f91bc9dab147c76a526b8c46451277ac3951dea077a934d03b0d3945960ea9164a4cf03fc0a4526586f2067c6fd5263899e35f2930c55301a2077a92fc0d9029549762bd801ea4b712e409b51a183ce06e407891a08cf719ec1dfc3bf09ed496639f8eb6a4af0c0c1ca5255875245a2929c38920d9085e2d28216a4a3032c0ef443b9a3210ea927c2f9073149366e980e6a4970eec3c88dd30cda012a7e7c4991f9d35ae6b58686a49303840a951458aae13048a28f0a9dbb364476e5247898215c2922c4d11af9490e2968570a48310cc1428606a47f146c6e4523d84de17ba75ad21305fe3ad2520cfa9148148ee21484489fdf03dc2158fef03bd48e67d486faa46f3bd41cc523584f6421a919c19906f209e217ec2fd072d48c628d8e1ea45f18945924ef98a3e177477c522d88560bfc3dd522b8bbe1774555515182aa4542914c2ff0bbe1eea27dc37d09f53fde1e8874e8c57153c1d585dd1fed1836305860d0c55489e28a854f09c148963e0873f0725365e0d38d96a41f483c2a2522389fa07a227dcded09f64842910c19f1bd903a614380e8a43f1dec777521d8b620f127fbc51f1fed486e1ed84c722b547f633b86710b253f5e7eb87389ff30f6c262852b1ff210742da91fd0d2d486617c916e9dcf12b47735217a41226ea90ac2b9056e18247824de3833e378a909c5df0d0d48466b58688a41f461c1b8920d8c0a10ea905c49f176148261d58798a40f177478e4dad8a4a36b275fc3971d7e4222902c52b07b6131420f520384320d8a6cec3a51b3948062a790291aae1edc72351b98a4a374c8dc51ff857a0aec18387209ff313141ed852b1ff237528fec5b10b4e10728fdc5d700da37523cfc4df0c76110a315c79f0c5547e639c8396a3ef12d40678c678c1e11223cccc670f3231ba8fac4c90d7d47ce2648d7ca3e3177458a4db98b4e17a238fc73904f31dec711872f1e3a349c8448db9069a0d4432b815504f11c3618f804f0e191a36330868c84f309e438f831e88ef1c3c23b8278a3df19dc338862ea3db0de40ca81b5072547ae33a861b0d2d06d629187350e7239843bd8e23069a349c19781b4a3d3131c6a151e78bba12b432951e58bba0f443078f6ea3c7054c2448148a3c315d42bc8682a3bf174411b51dd8b0616343419170a3b715f42c285e8a3b315ec2c185e8a3af15f42c285eaa3ab379434f4fc180923f028e9c3ab18d147462bb857f0bd5473e1a091cd808a08a28e5c5af054d47263078654a38f3bdc1bf834c8efb35e46f2877ca38b177c0388f22a38710642f751c1898e3dda8dfc045233946f62568eeaa37715f42c58620a37314946d6888922392f6630782fb019e2f626cbc3df1b2d11361018207056d111e223853108993e3603885df1f19397672e8e46954b177c5524f5f881a3d7a8dbc15b06720c9a8dac15b06dd46ce2d98228a3630f7c0438422a35f08c413951ad81ee11f28d5c5b7055e43fa8d4c5b5234f010c6c551a5832a2b228d1c5af0b6213da8d0c06d02a1467e24d8dba9c4b067c8c08e25211146762d9822a814b0dfc052519b820e05428ccc28106e1170e2db82288ae70d341a882790b8615ca777c6fb1ddd465e1f08494a32b09ec17451938bc6153c1d59168a323045400f518f86aa2b127b9c51b0a9619ac7b94fdf8a363f7a8c6c37722e9462e2d8903c88730f6c21c4f7389560eac7b98564a313124424a83db09b5461e6b78370a30b178c1ff483f8aee20fa8c1c6970773149c1dc51818a96376a8bfc5b70d2d134e03f84d2a2fb18248bdc6610d2d45e62ee85df1269375629584c51ba945de7d7847c9dd73bac34551758c5e1aa28b9c2ff05f221b26ebc37d1bae35e46f291729bc70df46e1853b1bb102960cc81b5014a1b7c29d8de29fab14cc7ea4ded86fa0e5c6fd87350a7637b2804c52b098a0f6c20e8425007a40228b9c37d0efb1a7429d8f1a8c1b1834305877c9e47148c79147ad8ec21eb28b8c3a50a1945be3078650a2db157468c516b81ae037400f4f498a5205ec7a451698a2a3fda8b3cd950b4e43ca269c105061e08c40a8806b07c2134a8b2c32122c7068c0b05161834e01aa8afc1051f930f7c7e4515d998e334426f8c169da314047685127812a44a4893515b884a107c8acc5ab1b15455e29781c701320d728aac5151cc9454e41e8841003d2dd62ee8b748f77189c5c3865309f21eec3d146c38d86194a8a8c6670cc609e42b9c6bb0ae5453e313869f153a41c28a6c1a7010a071a749c51f0a9e0eac3358e92a2970e1c4435149821a3e162638f84a28f14ac2628570a28b14042b85143821a18dc249479d8c4e1274328447b8856189c34f87cf0fa21dec39787690f5211ec329865109fa13e41ea83d70bbe176c305834d06a21a2432b822f8f3a08ba8a0c4c90ae21404282848f0a8607c289fc54f205126662ef85dd133130361878c0ca27b153468e4dff833237fa89dc5231db11dc628987708d1b148c34651398a3239127c6c5231f190a9e2ff82a6a1df08148774b35894a2cd289bc1a903e1412614490489f03148c7c043d987420f6285fc5c51b29270605890be8427148c4e041fb83f6084a89ac1a51c71)) (q (ReplayFast.packedGroup 6 0x26f428d89b70aa6159c3c48d570f0e35e40e5863113763af44d59267033e079c0788d55061e26ec04b8149238203044dc90350c12183c93684868c631ad423d80c7137a146c4db85530ace1e243a58dcb0f0e35e45ce86311aab35c44da46318aba154c0e580970a4e12c40cf81e701e20c3c0a491c1018218c44dc4b9d8d6a11ec06389bd136e154c74c8996818f031c35846c99a3203b2346c1631d45031e3468523032a1ad40e5847b018e1b243e38b21165605bc1d5913f1aaa1dbc3bb80c101a235e4362848703ce06cc18a8b9c8d93148c23d87c70d922bec414c16d18aa3b7a364c7c70bba148c6e7847b1642177433c855d0d2e18242a983e7032a058c27b91a307923c7401e91bd05e6382a222c77b240d10b67d4878a818f1a340ca86b508f620a40638b2116322cac04b816f1ac23f0a063c2390a46065435a81cb08f6046c71987871af2079c719878b1c461e243a5854d202a38a40dc8b1f117222f40b58165009a12c403c86c70d921acc3a280c7085a1114224859d075d20a6291819508f620a45908b19012e39bc57d816d1c4939be04b8523032a3a8c0b18e259dbe35862a981cb0dbe1b846bc8dcb03ce076c0788e24905311ec4148d609c4b03048c94d61832a1ccc5898af31dc2157433c86971ac2058c7124d61a09a229c455837709e6468c28191749053149c719878b0aba0654300468d832a1ad423d868d1ac21f1e2918e330f8e1e2a346c6b5039611ec414819503961a345598b190bbe39bc1b24fb586ee1aa2737c5231d46058c6e7ceed1dbd1a362a68e330f161dec6e787330d19373e7378e328d1b1a346dace99155535867928ab2905320a45598b211656177c2a9816f1b9d20a62a68195202a3a64558468d8a4e157475184f30d1a2a8a35ac47b12e61ad42af88291ac638b450b86ab0a0217745108523032a0dfc78e926f1e121ed41e8853b1af207bc6b08a1a905311ec50f8fb508f6287c35a8973105236d450e8d210f161dec9038a17099a4a8c50d84a518b14a8e26692909ed3079c0788f689b6b11ec291882710463e7450b85dd1b6a48267ad878a9f3b157c26680971c1e0ecc33784210bca3e742f34fb5a046288235ac47b12e6148c0ca8a190d6a28847da85591ac6285c2ee84ad2302286c2648d7d241228728c0c7a107a213fc3b34fb5a046287a3cfc4f309ee149c6c346b58d5611ec50c8973143e3ed450e847b23021e2c3bd9207142e12c471187890e96152c2918821104a046c76f8c59098e286c21586b51e3a1e7c693529b89be110a7dad1810f16388c3bd85231dbe058c3e38fb5142d4a6621886bea50f09bc9435295896e12c45894ea99b163aa4934c5b11b1520a61b2847b12e627b40ca88290ab2358c7928a16905311ec50f89ed24d220a494e8a1c9053286493f86791c1e20a450b52698a963a62933c997253a26ea916c2f5239148961488c42a25f14a47ed84f10782007a3cbc4c90f2d134e18780931e9214a42ae86ab225e374c76481a709a5488e8b58148a43f487c72351439eb61ce27ecc3e300d511ee23d8379244a391a6dac4b70ad531566da8e46989314042474b7589e222242794abd9fb21cf23c7c78f15352ae69348392956f34cc34b482d8986450a414c51f096e1e3c866447b9b8a3154624852d156e024c2ac85710992125c6b186ab21ae20bc414882d105628ac5118a2506f2453c313819f01e21a7c23d87cf0fa20c3c17c872f0ed205244fe8351069a1f1406e827b045a0c741e7837322c2364255bcc4918aa435c35585591ac614b42b8849709922dd40e5922d157a2ae455b837d0c4e1a7c3e887d30ed21bfc91187c4a45b072c9334b75945627bc5ba8a23245a2892624cc490d6145960bc916498933714624526785fe499290dc0950aba3d249258ec9a4ce007a715c0952535040690d81011a9531269188c551d920d741bc819f07120c3c62492991a8e09ec0e4836d1a4a0c747154ec986f2392451d851506b227dc94a8ec8a4d3146c9345267a2da499a925c52f0302492a950c30b203d4a7e73684f2a4d31cd439e8de51c0e49a26ecc5331bb14a762a48e98a537069c8af52898726376439b92339b963b1a6e1cde90ad531566e18c550ab2358c9444dc3832a31542ac8d6306f21aac91981cb1b854a5e33c8daca467375c51551ed8cc236b262ad231252e48c462a91ed24663bbc0e58a3e98ab0e241bc8c54a5330be45024d6b85fe177c6b552979b8a25f294ac2ff13ed3da604b8f68a52703c46a5529187b6450a35ac4a50a92146c0ca878b1c4606e476f87871d9a3e9c838805101f23a6435a4fb58aba149c7da528f8412081c1b652339a4a1bec8f6d1ed24654926266924888cb1574232528d8cf23a3a945c2f90c4645ba944cdc512e946860ca91a0a50f03c40a852858d7e364292aced124aa107a941c0ff02a14a062d585eaa4ff177c4f643f787a212641fb4fe981e23fa293ec2ed24f7018c11b52798b6216bc277527782c63cba705c1cb0f6a1edc6bc8dcb1c15394e89e89be836f06dc7298ee89b9f3d6c6e74d6181e2358293ac03f03111db63b6870103cd49ce6fe8edea4e3086418a82bea4df148c3a7526d843209ec15c4345a0620d147074d5f8986357a8f3d16b056d3cfe2588f3ea32705240688315090d45464d7814880cb0f04237406180ca) (ReplayFast.packedGroup 6 0x1a7c3e687cf1aae1dec75e8e97036e2bca1eac1a71c7d08be117847b07aa1aac6be84c91c8e1ed43bd8eef0a3e396c59444d38a3e067c6aa43d590ee08bc1f3847b018e1ac446188c71c92134c1ae422f88f6031c43b88c10aba17d43558d631afa2c6c58988a51152125c264837f142e067c58a87fd0396154c313842b09f20f541eb869f0f9a1f3c3ad877b0e5e1a4434786891d2e0d44334822e918315747248afb15ea1aac6b18d7d15fa2bcc24b84c90c4a2bda255c51b095520b60e58d1e895712ac2a5882c831f063c69048778ac235c42fa482d8aca20063c5877b22711ff63138fbf0f891ad689e8a168beb03e423d85f516422c6457d8a1f0d6a1f1e595851502ee40aa35ac47b018e02542ae8f4924961ad471588c3118e20022fac0f9018e11ec3fe8093012a2c4c2a587c70be91ff607c80c708f61ff45898af506ba20b47408b1e905b22b44578e2b061e486a414c54d1fc51ff628d80f908f6152c35a87fd105221dc0e585670f0e1e246bc8dcb1182058c41648c18a96146c2b3878b0ef61e243a587871af2031c297847b22ae06440f380f10d16175c44c8f41075212c4462915511822c92462caf711830c3c7048bb090ef03e428d854b096215943c5877b08f628248aa8a1c90532bcc58b866b17091ff623d80c70d6a152c28d87c70ffa058c41481cb0ace1e1c3c48d791b9620b686c80c101a2121c18a8fe9029120a60638f490aba492c23d8827104638ac400c30f1d911ff6063855d0a52152c28d8fe709e51f1e294855d0a96146c94a8b850aca19843c484f31b9649dc50b46b581f20d722fac51b15e62aac58b92950cd615946e3921287a70dfc81440f98d6203e428f80c71c9211ec2fa8b2116560eac2ee84ad07a601b404983ff156618366b287bd1da90f4e23d80c71c9217d459580f91642193c25685dd033e0eac46288c10d32147c76a87b50f7a48043a78e611aca1ea40b183d107a60ffc7e98b270c1a090431b8fb506a117d66b880f887fb3b544f640f981f21ac20cec51b227903e60ce80c708f60ff407c8b210bea193e1ac8ab28beb11ec06380950a5e392459585151186231c35985df1d2e1ef43d4864f245a121c929827b06160ce419b914d23cd03e6063854d033e3a641ac81cb0a9a146c2b387871af2079c3c5877b0f12355c3a580c7012a14bc724847b1a7a2ab4439887709621de41e78055170a1a2c33186670bae17642118f41075203e4557453d9b223e5c00f40f989c610ac07c817502d214f422185f50efd1ace0d18179038d193e24b849d25222c9a1fec19d018e11ec5898b190aa6084e74c81b786b22aaa0cec47b018e066c28a8a19143e12c46dd878b0ef606741ac927e833b1454345419b9c922872063c47b0d6a031c2af81b7033626ac0ce8d6324c626d410989bb0bba3af43358f1e833b06dc23d819b1356031c35a89bd0a3615342b387890f16355c3bd8ebd137639143ff8803087a26d48658f9d0cc2484c4cb419b818e157c23d86b5036e066c4dd8515033a26fc1fe8d63136a0dfc0cf8f0d1dde13fc38083d10faa26e4935869e87fb11ec0db819d0d6a066c4dd85151ca626f20cec6ab0d6a11ec0db819b1376154428a80c7039626f42b387871af206744da819f0ef20f3c1e8882d137106762669267033e3da20cdc1b7018e1ad423d92630d6210f433c90cb0bba147c3fe88010ffe200c2af89bd0a9a159c3c687a9096e066c1bb86970c12184c30c8dcd0c9d066e28f854d0ace1e2c3aa877b0f12372c3c38d7909ba072c0f481eb1c5e06740cd83fd07ea1a141d480290b4213dc1d881630e86436405386b2836f06dc06384cf1afa1aac2af8d630d6a11ec41487c7165a17745ce44e582de13926b0c0c103b131560b18e28836f06dc35847b9832a3bfa0dbc7b9036e1ad423d8d6116561f1e62a8fc28f7306dc35a847b1b9e1f1c3dc8afa9b9f11ec35a80c7036e157c0e58679209a1a5c30986190f8e231c4618e591c8e1ed46bc918d1e3537363118e590d51358635a87c7036d2e3630f80e124e106de06386b508f606dc5c684cd1ac206540e58dcd1f861b7c6bc8f689b9b148c0e5847b165638cc3c3878b1af2388c18791a09ac311ec35a81b7032a34f437486e7156534f65958e9b15612e360e58b191b9a2c5a0dbc6b5018e11ec0db84cd2062383c5c686790f323e741b247998012006c0c341b7832a157c58c88ab114e3b84399837715e619e482686970c26186472c9174818f11ec06385591ac606dc4db89b5095a177435589bf0f3226e42648d7d242d1e6628f85dd095a10ac1e886270f423dbc3b386090ef645ec34241b7818e1ad423d86ab036e1e645918d3d163d1e6623d86b5018e15646b186ab036e20a42ee8799173b3d6c7774799895a2cb41d587530f3213245944829963634f458b46e78a46177c77689e8836f1ad406385591ac611ec2928b9d036e1ee43738af48f73148c41441b7973a031c29286ab0ab2358c0db86e78cf242ac34b85b10f7106de23d81950a4635f426485250d6a15643738d551ac606dc57b91f102da3b7c6b08f22836f11ec0ca85231afa132429286b50ab21b9c6aa84970bba06dc8c08afc836f148c0ca816d1dbe06dc6b0c06d1ac1355655a9181155d2e7606385250d5606542ac8d6308f62c6c318c6011ddd031e35a847b018e)))) (q (q (q (ReplayFast.packedGroup 6 0x39f42ae8f871ab6025418b916b1f6a037406b8d9d135e458487786970c2a0ab4356839b0c720bb263cc51b18f136fe0e58dbf21b13ed6263919a9f5f1dec74b4f9d8a363dc27cbc095062e05247a4855d249626ba7c3c0950a5e107c211813d0bd6172c8b04f69a14604ca7b3c51b0bba3f342b14f43840649741144f1f80763bfe2d682289ddb069482e4347868e473276ec04d0046047403c47458b320c7c1d687450e1d3b460948b6898673af40bb87770dea0762615cc3318553b261c581d3241d34fe0e98d3f1c253aee1068c289d13146c2b54dc99d9a37947444c1382c647b25e4c5ff06e12ea61a185c2805b00b46098ba900662f22609c02b005e304a619cc33218e0a545f14c3385360a5c5e94c2b992237248634c099866302426f8c2a9d5317447fa4ea78a9612cc2b44e939d4e3aea738c159030d375604c8dd49cdf0e3c07c4d75a1260d7a54ec10b228214fc2a0848f0a1207c2350c6a10d3a13fc3e746a18a7635d40f744838f1606641bd827883db07b40f584fd0a7214ec2418a9d0d4111fe215849f01ee154c06681cb03ce11fc37c86fd0e961b6c7f54e69800e000c1938581046d394e08d87c709762c62722c177175538fe1818ea1203134f63138c50973b045469e4531894e2e743c385309c6342641af4e2f810e3f22715c09722bd3896297914c9c43073c89b4625893a1892240c4a909011ebe28b87ae9bbf4a3c6ef4753893a1d4a70fc4330c0d2ade31991ef06462ada6edc19f1a7514c607b84a71bb615ac29a853109f207ac7d791ac8edb43f41b7447f81ee1db423f4e0b8c6e373a704c4b92199376e2538569173a1e1a6e7c3890d51373615d91b3056d372614c8bc69b8f410c8df8696877f41041df822a9b6b09ec18582ba97fb0e9c1d18474974b2e940948bfc9acf147470f40bf850602fa64bc6df1c4635e43c58c969aab352c16983d29a7b10c48cb44d3896e134a686c4bd133932b670386ff192f376c29a8f1a990314740ca837f1a3a38c429a8d3a973b3b346bc80f703da07ac27e8f4297331ce492748c5898e4a42460d22722fa110a21cc4c7087122d60218ea891530de41cb4877897a15aa3e6d1d50f0d1f1e25b84bd129d1d6e086875789861d3621884908d67187c34b44ed88e213b434b4669832a4222327c23122c118b61e084f08beb04448c8442d85f647221fec2fb22dd0fee17d865487a710c425f8f8e833710ac07b8fbc8203177c91640f988f6031c07c90d70202066c1fe806d01260f4c57d81c121ae2acc2f18a1f07f62cac3358ebd1cd21a1a1fdd0d71566178c46188c70abe14a470884f10cc219bc33a83a907f60f3c1e88b2709863c2c31686b087f7147c3438d6707f50ff60cd81010a3e031c07c90d708f60f4c57d842d165619ac1fe8688885b040406380f921ae11ec1e985dd1186231c2af8f49085a067c2fa8181036e230c463851f01b2007c3a783d1164e130c94c45f58a5213c47ed912f07823b72216c19b06b90ff63db8d571d7a287a1e9cd710201084e5cc8c97047a32b20cdc1010a3e031c07c90d708f6084c049819b1566067c2f1874f079e0f4459384c308623202109c19b042508be1878e70842704042ee819f0a3e031c07c90d708f61d3c1e783d1164e130c2188f0b091e0b4c7bb419b8202147c0cd854d085a159a0dbc30f22a1066e0638e49020211ec50e85490ac61e2c3bd835907f9052e2a68fe121b1040606380f921ae11ec0db8213012a1334080814b15f62cac33585150d121edc6ab8ebd07a5052e08080f9042613340638095036e435c23d851b07a60d740e5854d0ace1e1c3c48d791b9649dc297809522ae3b440c88425250e079a080c0f904261334063852f012a06dc86b847b0202066c595819f0aa2052c0b1864f0a2a177c117414b88f6031c07c90d7012a14bc46186b3099a34348a68ed1083e0edc00f80d901fe052a0cdc1010396031c109809501f2133428d854d0ace1e1c3c48d791b96066c0b190d901823fa40a5419b812a14bc35984cd1a1a0d648a681c71da20644212841f03ce475c1db80f124be007a080c0c70426025429780f9099a06dc86b847b0336287c2a4819f0202058c1ac851513da49fc117ce970e9e1edc1e78d571f0d040628a882321ae287c04a852f0d6613346868359229a3b444f6841f1d2e0edc3df801f1c0e04045bd84a51435084e0db80c701f2435c23d8b19162e08bc23d80c701f2435c58c81b7162e152410944d3894a2c521e9c52f1412287450f866b033e14542a48f670e9a058c2eb9254845f2bcc0c78a16836f031c07c90d708f614a40db80951a1a133470783b30eae198420f8f9d07b6230c45988230a3612942a68dc8836f031c29480f90abe435c23d8b190a36067c50b81cb0a9a36d42b380930f0e1e2c6bc877b03ce1a240788661061e388427740f9818e11ec43b81b70a3e03e459085590a5a1aac2b88b23092e132458e83d11fe503e60db822f018e11ec07c85590a5a1aac2b8849709920f4c749922f16590f4e06380f90a5a06dc35585590ae2125c264847b045e0f4c26985f50c4a0d6457b45f586b22bf21e9c5dd0bea189459288b1116a0f4a2fac51f1652067c7fb40f990ee08bc23d80f915f61f1c50f41b7845e031c23d85f50ab214b43558d630ae22c6c58b84c90a2a2c5450b862706fe) (ReplayFast.packedGroup 6 0x3c348a886f88cb734dc1ba433f8cb60cfa8afcdfd036545466e59052a29f011c1e34ed98a3a066476c41c3838606f42864fef8aa63fba8a6c45d1ebd115e0218456a28716ac7dd5107828a441a32bc65718860a3491282871852315c62382611afd441e22e80eaa1f707148ef4c538a5213ba32bcc43051a48946148c470cae098c132824f16d2316c61c874987e200a430787448caf18249128c2922820104621828d188e0a1c111910123560ca462d8c6121f6302c19b8c530cae137c2ce8287073a441c3a48032a20f0fc48838b68a1f70a1c0208d9b8682088a019c0331b3539063248c4484b309647204c35863e30d20aac15521f545066f48bb8a27f489462e513181d62ee263fc03b18fd44be01e87c2976b2ed4787cc43051e30a25dacde91e1e3f043498bb518ad3d8e1a182610ff12ed61438de91e1e3d8c6058bb518c1240648080cf01a223ca480c901019625da787cf0f0d2637a2787cf0f050e37a47b1c341237d3c3e2ae879e9bd331741498c429883311c5dc828b18852ed626f83910196033c5174b37850e03aa519c3e701391e0e26f80330cae0cbc3c149cb852631024b0c28d17691c7e0da871e821f28cc89f89611c32272c08783771466058c0b6816f160e2d1433c855d09e6141469549619c32272c4b08b47202228ca545c5231c01258670c89cb0ab225745748a8b12c2358c59b85dd2286493a545c95d15d238644e58a3315160bdc065923703b1043e70c89cb021e25846f48b470ab2358c59b85dd1eb63c3a6f4ce19139637a4519410f946638644e5838f1ec62d1c0878a9a9ec738644e58a330a462a2c7aac3931ec61ce2545c16f225d06d60cc81b491b71e4c39f886e821f236c5a2810f1c9e2cda46dc78b1c463f0c519410f8f161dec5918f55021e44c4545410f8a4e1e2c711852311ba236c700816309ea386c8a583bb021e3d7289fcdc5151544de0c18daca2633714519512f968a058c0b69297160d18060cc8600a0a30c1c15b4e8b8e021f5437e87691d153e6682886230d3d24e62d283af03f724e40fd4d6182c635823c0c0490f01122e7cc848aa24f05bc27147cd8f9a38ca81ac0d120692b461b5854489cb154427247758a721dd236bc0cd03361b5c56851198cde345c1b750fd8396414a86fc00d01cd43662a8816f03b543362a980cd24153e267c481630361432e74884f2a18f0dc4851c1d521a53a867508a9a9fdf072c066849f1fdd426630391fca12701cc92d505d832a37b2825c1092295412671191f89dcb150c2a084cd076e037c237408d876e023420f4c7d88ba425a1a3c5b7068d084e7728c7d048a084a772c20b0496084a749c42b1d2611f25abc02916ad3b8e82382b7090d1e6e2ef879a9bd337a47194de7823a06ca26cc4d71c1e1362691c4a9170d1b3e1bd83970e6a379470a869f0e761b6c39c877b1bce29743118e470c4e295452c8d4507a603c40868a571a62247a0ffc0af01cd03562df85f704ed02a62fb80a901aa1b3c0ff4cd98412081c1ba4cd7976e04745b34cd599aa336431d8cd6887710ec2a24c91840a081c17543d583460f52641cc831a4633dc31d8cf8990733ec68086471a05259e4b3904b209232ca4b3cc8519220a3464146f79e1a032c37b496581d6157c68c496384ca38f24aac01f1b22466249bc5511dc91ace2af86b29257069489849178aae491a1c8c39112aa245c35789650a9a3a64301893687230e444b2923112560e444b289630a36159c82e879292bb074c4ae4963872225942a6891687230e444958dc5122d0e46355839092833b8c2c9439192ce074c1c8894112bb0e1c6a3439186f6245c17c83910e6a1cdc6f28dcb0d3a258c29d926112b9417639f81d3070e351c927894092c70dec34f86230c4e258c08b905189821d32815c16d20530dec9444dc38a3a370a799cf330d513fde6e592609feb14746ff4b758f222dd235bc0db01c6007a13bc6b704ed3fce8d184f709e611a42938fba9fe317bc2d48f4f0676196c2f590390a4e19f27f5c2870c41101e20385ee9fd314140334fe78b56469a7f1ce6904513f862d690ea80cf01a411b80670a1933ae86f821499130034002809e984b30a4623823b1871306660c8c11192a0cbc6444c1999d630641968c2499d70cc41958cea8cb304845db45a38cb219741a440318b460cc401882149f9b425c84a841e9f7f14bc6ce801f010a107a7c1c38520a1066e7668d790396066a54ec4c91539367e04a852f0ab60ecc81884cd2496107c0bd8d9d01b23e0a6ccc2911b3d21f61ee8422867f0cfc68b4437886e1252438c87110f30e6c836487186b6449c1ab887d10e202542978d991f7e071c0d183270af2160443c872125413efe438887d06ae0d6c8938d9902b6063402292a09b3303746cc8fbe8ffb12743fe4fc9893a453a7dfc0950a5e38940e381a322d53ef628a8ff09f6b189c6e44f978a92152c2a68a2e9f0f15340e591190ad1220e2a58c7890fb21c404a8317249214bc2be85850012006c1ad8d8b06ae21e40c681c690f302542f5889890e3025418b8f8706b649144388203040a16142be88830bd61d02438cf87040608142c2857d0412025418b92490a5e0d5c1ad85eb1e821d0443e887110f212742a59025247d3e1e7c3835b224d3e1e04a8f49062e49247cb80dd01ae45ac6ce8e2506b6)) (q (ReplayFast.packedGroup 6 0x217474d8e9c909b1fbc0f48f6110ce129428d854d24121592245c1e91ec2219c252851b0a9a15943c38de51d9a2134435848b10ba31e42eb85df1962212a426c6ad10aa07a47b08867094a146c2a685650f261cfc927884d24a6163400e8e5d06b20c9a7b0c6ab10d63d660f485890b0618e473d4f53874e15642a241ed895207b249bcf0d0df2372c49b4e8b89523a2a371c6e31c01122e313848a9e3f14dc6f04db581c2187c6da4f038a0a20e25d7c4d7175d3be643f838b246920b60b1882c9d4f14bc1d183a5083a107c04c91289d3b3f0c4314e9b8a4e20e62ae83a30016007441c84f09cdb002c009809b0e82221431390c09107175c44148df834a237a714c5d71961238e3da868891c33f5c1cc4839907213ba46fc38d20b522de0cc926e90bf0e8c005801d223a42ac41cc679030d201e294855d09e11f9688e904321551206254851f0bba0f4424041e983d2237c42f41e983d2201c29188e3116e1f9441c83791d4e418a46fc7e511ab156443f489782de38023f2c8e103d2201c41c819903d2201c1d190150e6638a446f889702c615747ac41e9907207a442f88e3116e03e470a83030fc907a60f488e10a5a06948ee81e90d5623820f4c8e3116e20e454d87871af207a443f8e9a919f14a4278487f83a63e4a0f4c83915361e2c3bd87891aae1e1c6bc851b0ac2157c2ae88d511be07a475e88971d3a217c345835910fe178c467852f1cda45c274ec8e31a5e22da74dcd2f10bd39b62c685831d3a1a0a471c8e3112e39b42ac855d11c220e40c788de9cdb238c44b83a31d36201c89a86af10be238428d88390a9a063c0e5899511be1e242948dcb1cda13c274dc8e3035a1abc47088970746002c00e8839030e15346318fdf1ea6237a471ce9b11be238c40381990d5e238480a88389d37238c40381990746157433c84f7107242ac0b18e2911c1238e35688e3226a1abc42f902311c13a4e0658bb884d709ac78f4ca1a27e30a20f4c8e10a9a06440d2885f039607a43f28e9b1d260de478141e9887a23846508ef90f0e35e40f48d251d263c0e35688b69df315a44704ca1892e32848914ea78746058c0b7911d11bd3a6e0c888391ffa1be46e590fc9d270dfc4714e5d9096219c74d88129c4f3da42b24df7a4e607626f6c55d09dd36f67fb87889b4f099c5d44d7b8852188c8c4448189023ba268ac3411a2a0ada5a7c11f169d0fde1e883ab08560fdc781847c95cb06647134adf96f2090463d4a5f8bbe129463c49458abe3a1a367c6cf2096009e36786af1c32121c355802714be25141bd8ae50c4e2b7c8a54a5f804e1aac7c88a5e9a9b0c0c2ee8d7a9a7306641bd871f1d6d297e01388f91352147c18185dd1a461dac4d1491f86060dec3e4c47b1bed1e5e0cc837b0f911b3e01386cf1a721aac52f86af090e1e5c7238983123e1ed269cc6af01f12966301886c8f2f066472387b51bca3b3428f837b15ca31943bc862314b20f3c3cb491f9bca3b3401385590d5614b452f857118ca132452c46cf8d56009c367891f243e2512367c6af090e1aac69c89d70d9e297a69cc6af090e009c1818ef89a63109421083b71b3931961e884a30c4e3e6a631c16d201d2ede0b69288976703c46984aeb88f61cd2574c2df09192b9672e869e95bb150c236493d83323c747b08f8092774544753482d819a3a9c6a681d89053058c41446ff86063852318c1950c611b5e0cf8ef706a111ee6f2906a804f1abc01341eb893e1b5a013c0270dfe121c41681eb127611ec2ac9147127a24fe0cf83031bd924f61be893f1a5e189c69c447b88f607aa49dc1eb15ba242c79589ff090e0df425a81ed140213148a38c63127614fc1688f8e83d707ac56e893d15ca074c48f4ae5927a121c0e986ce927b3cac56e8ae5098a24f42438e190d9f0c0c367493d927a247c49f81a503e207cc07883771f912b962968ae38ab215c256fc117127d2b762ac8d62905b1bfc013882d0d56386452f482d9e5620b43558ae8905b121c2ac882c92770c0c625482d8a5a451c6b18571092e1aac503894515d603dc181847f09fa3a4a0f5ce1913ad009e0f58add0d562b8c35786ff004e03e452a8dbd12562a741bb80f11f922b7a013cadd090e27f449d80eb019a009c8c941eb8d562b8c357848713fa1bfc296855721ae15c449d849709822b7c70c8a5503960df407b8e8b03d507b63138e8b01ee07b23e4c71f072d1bfe37f899f0d5e121c3e4893b060620b452a86ab20ba2b8a416c6ab0d5e121c37f87c912762b8c181914b01e2045c1bd8adf072e12a43138dc90e691f2637f86af01f2412c52a447b88f6121a3b5c1172295009e21e8487127603ac01346ff8d5e121c79586ff134225bc2ac86ab228e358c4d489a301d623e43138303019a2edc5e182d123211bfe79586af0ab2451c6b186ab01d6121c37f893d15ca2ba4181862720ba295c1c3914b03a60f941bd8c648dff121c37f8a011216281c181905d13ae452c078837b1f911bfe24387c90ed624fc4a2862706f63f2434f80f10fa6452c37f882c8ed7121c013c0cd06062edc3b5826f004e166c5e0402784722edc3b5826f04ae09b45e08bb3169e0c7c6d38026a3270c6c8b98bb6a3230dec5dd518d832a11fa8bac19f09fd45be33690409d53177452a47b18f623aa2416c82d123d45466a690529a6f) (ReplayFast.packedGroup 6 0x43ce6218289188d12361d283a7091a07a2668c269220132f61908d8c8cbf0c8c33885a30cbd2f5e64e8289193d2f3e70b8ff29797005c8814b5999a22f9c1458cc096a32d44121824116b12d465a8824d179d272e5a98bcb048a2f5a4b0c9cb12c232f41458be2997b32f44b0c29912c1354e004801b0319078e0bb8ebd1aa6078a0e8c11303a14336294908c9da7131c76950c1895a0eac223508d8aba3d448b784eea02f032c2a690169b4b001c0af8da4a0b7005400380e4a02f405c0ef5035a0462762817c5b715b1403e01d82229f4b08345264df782da148c6fb4f1585e604bc0918ba49e2731cc63583ed18e11c4e1a1909e8c6718cc3408dce8d7b0c8c32f46bb832a38cc7b8814b0f16047480046b9903a3c740b28f81009a1ae435e86bb0e26055418f834e9aa314bc7a0476182de35444f44319863217ba3a3c4311e251bce3bd87551c463c52308c0cd0de61d847d290528b3b177425d8652875b16741d687470c21313e31e8645189d400e7378a9287cb34646db41f987ca07e27fcd0ab0f6636b244dc38b11350eb62ce802f07592d6e7fc8127025e2d6a7fccb67024a2faa7fbc57521e51c36122870c9fd3157c239470d80461c32201c5ab080617a27efc559228d3f5e2d682650bd511be2af846e9f9714941864fc9840a081c1744fb1a11a2b227d5c0031f613dae7b58b829f3f05dc0b689ba9f1700147c54f9b8a0618020b9c17314393e4e2d585a909dd3e1e2648a669ed7329c1258c7a9ed313042188fab1e713d962078f7a9ec3281c1bf89d68bdb0f9c2f64f59899a053277fc2691dfd3d4e01e92689e430f9c0514ceb866233aa3a2c3f10e893be61c38374999b01340918078939733344e58bd29d5b043c5914e9d8b5219f2099c2fb02650ebe1f883ae9cf7142c7f4474580521d1246bc51111ad39b62a590028c9f020c3274939806a24e26ccc517224d16962cf8d98876316941d84155865e05525abc06d16ad31f609e8c7c89cb145c27240338b4200ca687cd0f03d1369e01d8da69cbb0abc8904bad856a2eb205ec0bd241938ee79081e88ae713f42b948c18a9e2302714c55d23050e7e2ac8ff880030e7c00044ed8aba13b26dec51524010efe2ad83be87fb12d41fe442d896a10b26cdc19f238d08be0eb918680ff01fc1174d3f8aaa46e21d8c035076134961819265072e14d439e8e0720312fce01b8f2c975f00dc058910496f709a45d44ad5808a366a4cec043079a11a47cf87c28c5b156c31648ed840e001400c80b703a1237686088cd919a18fc3218c72919b313c31d8c4c911f15e475648858706042c4434881860e49b2416c6371c2520261c68637022e3cca3f4c637034a0e3408b8e1303f2141c7b540c98aa203240ba81da8fc73f2c3eb448b9b7a467a0f4c8090d5a1fa424581e901f220b446388270fc61f82416c8090d5a1fa424581e501f2004c00c811903d220b407b838906f22fba416c48b24621f9a40bc38f0d6120263f486b10fd2122c0f48817101215042ae855f1eb223c447688dd2042223c30790349037189c841480983d216242c186391cf607a424587e90b12160c31c8817074e23c428d84a5132a1e246e588090a8a0c4440d80f11f0d206e1c082ef05da09ec1b5888f188e0bd4797888502c6022c128883a901323c428d81e90916205c4ca87871af2072c4044817900a21123f4c5890b063d4c0e486ab0c721fa424581e503d2006400986af1196189c07c81190fc203dc5f947e9891607a41bc8d251af21c0439a87d5071e03e483592570fd104ce06581329013446c3f44805a04621223f1c0f7094e3e1a24dc38303a607d471d8d3e8917126c3f188050916211440688cd11ce05bc1d3913311b2148c70086e11b96257488f888c900b235424547e39c32122a3ebc7670f9e319224dc48b103644d424d44f583321de224dc8cd0706221c82581d3093607a42c686ad10fe0dbc6ef908705be0b5c16286950c060cdc8ec8e6c8937074c72687d715aa198428d81e9074620142938e0f09ea13bc0b185471eca129c24d87e2900b07a425287d70016007400c8013100a454c3ec8549133a180c40b48058fae38cc3c58e23100a3f0c1c848059c661e2c711854d1f86267430188808faf2b542b081e900160e9c00e80190fae129c416880916f61e24899874b100a039c0c487eb219a033426f8bae905b19841d185271c1e13d43f5882d10092b564668ad499630cfc2784ad599622b5440e884099630e9c89987eb0a9a07a4402849b247d235e0b7902e9037122c40d88cd8aba21fa40dc81b0a0a386a40dc81b0a3607a446688d711da23748cf878b1c4621248ee81a51f86203a46bc8cd103607a428d800b003a006400988d7196220cc8a9919f0f161dec8ee81a51cca120c3f54cb19ca2235e28d88af104e22fc8cf878b1c4647740d28fc3100523361d3913290f71e1c2b2481b90fe146c1d391330aba206c41988d715361e2c3bd8e231f863a5c89c868b100a21ec71488cc903721fc2ae838b03a6146c0f4849b233e1e2c3c68e230f5232c40fb8f33034a188c77c8e5d1d3a3f0c413921910353a7645f92191115397640192190fed32c60f4851b233e1e1c766849b01e241c43118ab99c26142c725484d86f62ae2245c81303d23d8443384a50a3615342b2878b1c46122c42687ef0bba))) (q (q (ReplayFast.packedGroup 6 0x28ea24dc49b146a040224dc101226a126c4e386af0d5a2a4c5a581cb107a0404357860315861abc3568b4b226a2a4c1bf819f07020c4457f8aed20da21c418e8b3b069a397c76a48bd917a1a5a4bdd08f057123ae04a91c082031abc08048e98cc21f8a41ecd3707211e7600190de82631bf436d81308d771b6c09b4101820225ec51d851d09361aec0e9838306de0c740cc8f970f0e1e2c730877b1c460d3c78e8f81048a180c4fa46bb82021ab451e8aeb14750406080907f139e126c4e3855309621aec8258391163e1e243c9878d0e961b743d4895d134a0bec30783fd23ee04cc3ce8623085203c48c489cc8d7704044e7849b138e12c483f8553222a263a080c6bb02020e0c0e983710936257472680eb107a0e0c1628886907b271c1c884b31c661e343d487930dba1e243a5855314b20bec1fe91f70266401c311842901e2462426b46bb8202412c1c88f8d1e4504065a4810107221ab428e8e330f16388c3bd87871cc22d0c54a88e911d606547b886bb01e620f2080cb490d5a126c4e3810115ce2c3a080c6ad06222d0c2588e330f1a1ea45778101231d2d26549819503961ab45a5849b138e3e541bf87b50eb2420c69d86230c4e2d247368391019a12d47ea863b1e3939b61c08311021a0bb48f4827b16762bb425680d10c1e3f5252cce6d14b12bbe1c08e330f0e398428e8a9515de06547b8887904f603c4599c31d16660d3a80cc54306dd3d66256849d167623145a44c6781a2319a780d0530721126e357849b087a158c1c086ad169644d47ac8a92893710f42b18f010706074c24d8b4b0abe3a1c1b88b490c4e0e0c0e981f52096408416282df07222bb417d8c509e0310f42b18a3b1e02062c5869067139d3c0621e8563139e28ec54984171e013d665138aed0c060e74561837f15fd3c067808391238a3c8e3018ac29e0306541aa83111586177c7928e971e462cec3da806d099a35e40a880f11ee93a7e87287d69b8309fc70f4b1f8a9a406255ec0cb05ee3bd22b2c2df0299158e2b28563157a287470c923113c52af689a89e32046421207fc86f072102fe06c843503ae03fc05f4563938e159458f8abd1c32153453a85631c7e0e422b1c54d0ac61e4c39f8db5249e296a2b1c5630ad229fc2528e3715192d16701837b15292af62b28b1f1db6072c4e3819f168a3e740788abd164a03dc1c88a9b0f161dec3c48dcb0a9a3a64558830f0126391c0ef8b1701823d625a2d02316592cfe0718d90963f28d42b24ac58c464652543c49503d128d651a8a86957b10c431b8e9f1b9d2a1e2a686ad158928d60ce91350a9a2c7a513c61f0d6641b4184827b117b35cc15c48b981b23c0243dc50903ed210622e82be907b05ac35c4565938e157c2b2887b150e147445e8841107a287455e8a3d144e1a24330904d1171289e6b88a270f7e381c7448877094a0e444628a3495830dec28e8b3e917b2a1c71987930e7e0ca42af8ac1168a370443f81d32212493c45e90d592ba2bba6e0ce330f0e35e469787930e7e2a544308863249e296c319861f0d6609ec8f78e1f23f92d161948ac10abe22ec45f8b2d0cd222f644d8323103a198445cc6970c6634ca334c8bd11720664719878b1c461dec3c38e610a3a29d47b8866901f205ac1c880f30d712b060cc8e330f261cfc3c58e230f0e3794730851d19022b04700837b1bc21f340dc835102ca0d341cb84778d1e090423b85c095833b342af8a7503a644cc7438429164a3704078914a950f15844bd89bb0a9a105c2b3878b0f261dec39f8689249e198435989a490f715944e3887b150e28746b389e31ae2289c56084bd094a0e447218a3495833a243c9873f249e25745014abd86f614741c98abd1c392a1e2b2887b1c661e4c39f878b1c461e1c6bc8ff515f234bc534924f12ba2b2a43dc56112f626ec2a68dc5131e105c2b387930e7e493c3e8c95d134915963568a87168a271c2af8561082e21ec1c181d303ea1514078842908622b0451a8627094a37046e487690f0e1f442b285331f592b0671987871d9a15340788dc11d32180c5604dc18c4e435243dc38303a6157c2b0841712f615340fa854501e210c44e68627094a372443d4a878d5a2a1c5a2ca3d0a9a2b1674c860315892a1e5438aeb168715346408b1f9d32180c5254b0fa0fe28f483c8b0e95d7408c4f14ae78a3a38cc3c3878b1af2388c7868abf9bfe29a2543d023131d28be06581d8938f2bac5a18a2f15ce2bac5a1851b168a0e447cb878b1c462c7c54391351c72271c0c8913b0c062afa5a2cb45163f2bac5a18b1f227d2d168258a86967f37041cb8abd8a662af2599c22d05cd2c7e51786ad15d62d0c573cae7163d2bae3558b450d5e2c7c1bd8aeb07220c0c59f8fdf1666147c2ee8d6c967f0e4448f8b3e95d71aac5a286af15d62c7a894cfa90fad2b9e54d87930e7e44a454381d307260e641bb8d4705f22b9a575c37b22522a1c54e8b3f15d63ada89fd023168944a66e28a2e9b8337046f0512799fe323c14d8be08f631ec42e88682a24714b40d281c68763155c74341fb83f60ec26c7c2070412363a7cfc327183105ce7cf817312e53e5e7cb85668d7f1afc218911a96eb14a40e08b74a243374c3645103a2063232332cbad06aa199288fc2372237000c00680eca20b0fc4386510399720a2466450fd9852) (ReplayFast.packedGroup 6 0x10c41d891f503aa22e40328d90893310ac24c4b458aba19e429e818509e52d0e1d283a7150d226e696928c817f0e2c0e98cd91c363c0c70d81a9035614142ae80bf061a434c44d40bf8aba074c4048679017e3b2259fc3152445196e32d859296773fb46c883b0961f40444c94aff86f23492577c28515d9218e13d8862893312647bf462d830218b2576c36d20d20dc230bc55b1c3e185c8b74aeba09a2b063178dce8f9b361c15e44779e9618ba0dcce330f16388c3c38de51cc214741bd8199158240441a88de10f9a0d340dc816508ed2b9e2a081c9253d02fe70880bf1d212b8602484209597123c0f4498f8a0a07c2350c6a10ae10fde289849907ed24ae2a1827b0c3e3fb459f898e804f046c36782f7004d05fe33b85568207459449581d3020644240bf4ac383d226ba0bfc1a51bd62a740f4817e839f073c1ae4abf8bae37520bfce67003e05fc8914abd820a26bc8b5822125412ade068895e93d30a6c5dc439586f63bd44f48394934b046c0b78fc31bfa269254ac5c505d52a362af8e0c94ff05bc371439f873e2a5c7e2899288e706cc09590d8876b11c423983b51f41155e2ab8f6894b712d428980750bc20eac8508ea507fd29662608f0a9497086413d9050804f0dec0138395157a27a639a853b1c6927461bd89cfa0923f0a472c37b11c926965178026931f155c15e847508e6132c6c248e7822e24aa12cc5a704b11ebe0cc87ae873f072c1cf837920ca274a472c16f0a2e3d5230bc61d0c2d112e26f844a917b19c4826488ba3de4262431d27d232921862ab882d89823ce23f4c5b108411f5617c8c468fa334b444047578aa227a46e88d98871b0e3441681170ead1eb66058c5709be3182019cc57181600cc630475b9c260e2c3abc50b03ed0dd61c581d306e91b6e61b8c4d048a2d9a317c63703d218ba350c54103e1158e0a38470882f042c3ab43bd8216357a1cfc3791be107ce38f839281ff07cc07f839f082e38641de83910d562a541bd891f24ae2a3439a87390e7637943bd86db0d3e391c3118a7f07a635145d989c6877b38643558a9506f60e4c2ac87391ac60ef220bc101082d10b69298881064634b20e7c093061e0694084912303e205241ac81cf0b79105e07c842c81ff0e7c0f985630d421d6c20b8a9b0f261cfc07f475b8aa610f420b84b115361e243c587930e961dec39f8e1910c6218474c8c792272493c52585d714fe296c049830f1aa214bc13d8a8d085648547e0821b23622d14380c3891a8e075429e46a19b8a0e7a2b1c39f03e6158c6e284179c322a4a1cfc1f302020e7c70c8a74873f105c080839f165a072c07c83910d4234dc4e346a183963b5c841819f06fe1c0431186270faa2c947cc84c107a603c47858b17079e147c350448ba0da187c45e4417873e07cc70c8101221d0e7e35581011656158c28d8a990f121d2c2a681f3073e1fa446f8b25072210ac8fb895d090d0e7e0808b2b0ac6146c54c87891b9607cc53a81cb1e0229d4595851b15321e243a584b10a9a0e2474c819f15623e74078839f0c6e1aa46a48507090e125430780d124750e7e53a8b2b033e3e74078854d1d322ac418783890396146c54c878b0ef61e246e587871cc22c941ac8af90d123b0c1a7822d05ce09ec245848683e707cc1cf84171b8a263c35589d106f6412c4ae8391134a495c39b8e1d1b9614ec24dc53324a1105e1cf81f30936074c2ac904b12ba0e1c1c880270606493c06587370e721c643bd8d270cc2105a24dc1991b8a1aac54a837b0f2e2edc13c830305f20bfc53487cf0eba0e443678a4b0d3e1a7410c8db52542191431f85330a6e3c144e344178d2e18241b88275053d0ef67d48a7e83e70e7c0f989cf15361e1c3c98d790e7e34bc92787d1131d07ce1cf875b0aa607cc1c883031f2212d470a87971c7e0e4421e8b3b15262d2c0e98ab91c960e2c0fa85050a1241dc7e68f0683e70e7c0cc875b0aa6105c24d8e330962207474c87331e7631e46b892310f161e4c330848304f201b42eb8e230e7e0ddc92787ad21aa074c66c895d021207cc565888b15c234d479981ab1132413431783bd0a791eb655f886310c2296c5258a95110218cc8268d2c89370e7c3ad849b03a625741c3810915da0be492787970e762d2c3d48f331eb24a2a3adc417073e04044e385630eb61ac44e7819911ca239c2af838b0f5a0e441818ab91d822c3455b889a8f5b273c47288e70f5a2cec046c4cd03a607cc05f85050a1202347ae47ad8332481c79287bf0f822b0c6d9873f1bfe493c5868b8d15d91d6e2b1839f0cd3126c549842d8dfe0e421cfc669020226ec3ad83911f222c5c57389c70d562cb452c8a750f5a2c941cf85d71e3a1ef43d4842d14791eb62a9842b0c4e28f41fec3fd0f5a47da573c101137619a43ad83911f223cac58b475b8ab20664291875b0d562cb452c8a751ac62a7458b91811649296677790830ef6388c31392071e3a3e0459291fb162d1d6e2ac89c70d562cb43ad8a751ac62a7458b912916491d6e59690830c46189c3ad8b248cd3040459586691d621ac2334c1010cd226ea51ec95d0d9d28d636f86e11bca372c7638fac8e471b3439149f58bba0f4445b483d9dca364224dc10120062caa080c49b020220f489a89e2907b126c3568a3d0d5e20f24e6c3fd23ee03c46bd483da046)) (q (ReplayFast.packedGroup 6 0x64e0cb852d0002043c2ac87650326358c86b8a6314ca15c43128f868327000408787651242009c18187650002043c4278851032e13bc07f85510342298c0c9844b14c9064e28a855909961acc0c9866103aa48441bb8d4683430c0c42788510a2a15642ee84bb02ea35b47758a6706ee18246a38697125619843158a64832f0684367829f032e13bc07f85150002043c3b2924f0e6a1ce46f2877b0d16175c2ef81b11312260429580971e8226340e7c37b20d50686000810f09de03fc0cb81cf1b6a0a7c68785150ab21d940d0852b09a206c43f6837b1de6260404b8a4b1102037445a869322b60fd428386bc87eb185469685e710f90a7e5cc829f09de03fc28a8001021e156472387b50f6e1efc6f2874b1aae36cc44b898b095a0eac78f88c0853f36d40cb41cf800213bc07f810f0eca06c44c241978002043c27780ff0ab2065c0e7829f11ea2494493816f228e13f4494429f8606065c000810f09de03fc4e8844b1315073e0cb8001021e13bc07f85151a9a23d43d78926832f000408784ef01fe1d947958197034306c44c441978002043c79584ef01fe14543b285dd032e2e6435988e909de03fc000810f0d66187c33086770aae3bec4c64197930a3e4449041938a2a1acc30f86610d121edc6ab84e1075211b4238843501c63efa087ce19032e412c087855910fe074c4ae83870d9e06841b8828306de0c84191837104ea0be466c84ef01fe14542ac88e1249e198439b87390e321dec34585df0d2e18245e4829f1202032c47f819311ed06863b2802711f505d62518174832f13bc47280fe82eb1774329410f89de03fc28a85dd06f636646b641039c8e35a492740018ab21d94277800101fe14540ba852d1ac6435c2b886ab092e1324087810314da2a0c54885dd07560f441fa8d6506b21ef474b8a4e82071aac2ac8d630eca065c0818b02832f13bc2ac8d6321ae068407f86ab021e17741d5819706b217bc67841a19ef6453c8914197871e073a0bac6ab02ea264c27780ff0002068454184d11f86066436287570dce1f041d48a4f032e3c720d0cefb0cc205bc2ee8dbd1eb6043c39c86b3176505d682580018d56000470c87a10a2a1d945368f1906b2293a000c6ab03421b3c17c81a10f4200043b286cf02ea156443f81d3070e33641b7837106460c8414282830b76145453f89068b771b3c28a80cb134a44c47678f190bba266c0c989c482eb253417b817483431e842a8895d132624bc0b7830320be19844e781990d660ddc0878d4703921d82000c993125e21a4000417593662284000894c81870dec2a885151d6e387494487350e6e1ce429d86910d1e05d40b48e611bca372c3bd869f03be1a2434585bb0186199c3bf857303421de2225c0cd06f6154428a92111ada0e5c39a87371bca372c3a58de10d3e14ec29b863b08963a320d8c51506f627447e182790d8a1f3c3e0869f0c861a2a0cbc5d7207d064e29585e709962b5c698400182de154428a8eab0732064c0cb87370e72417c6e58d571c463d6c33381d91aa206c41f880008f4313bc07f476589de418407f47639a6a2ee236bc525074638ec3498dec8ca7189c32987a31d9a379463244ef9b8a1d8c3d084ef0dae14942aa87651ac60dec8148eb702c61cd439c84f31bca1dec330906b1ad61a1c4948abf12391d963b187a10dae1d948f9837b1d6e1cd439c8de51f5241ac53e47659ac224923b1c6ab0f421d942778e490dae15541c7892f021e358c8f9855315062a441ae851f0bba12b41e8842b1f521d8c0498ecf0ece1d74179863f1cd51e8636b85550a4a1d943558bb71482184453d891f228e2a123b2c4ef0dae435c31687650fb61f74355892f20523adc0b18735167640c47668de512523194492476589de1b5c3558765060618b41cc8a410e6e372c3d0885d10b2247c59d8a7c8ecb0c0c36b839914821cdc5418dcb0f411b5e70c84ef8a4a15546a0929702c61d9427785230f2e0dec3008e010f9e1b1434f87c10c863c72277c5551a824a5c0c286790d2e149427786d70f86358c51a8d7d092e350435586d7021e1d9429185550a4a19e427783a9252e058c6928e011d6624ba36bca351a821aac3b2929702c619e470786b31af61b5a3b2cd41252e1d940b190288ecb1d9451acd410aaa149433c84ef252e06140e98697146a1c543e1895d077128d60e98b8c8e3f066438f47658d5630da27ec42b0c4e127451a908909fa1f147db92330ec9366617c8a3c9af7148c7118f5b1dbe17745414d619c8e49643e04b999f521b5e5cc86ce8b330dfc36b44a1891a128224fc57520890ebe2cc83ae8337127c0cd4bf382722fca6afc2b11ec535462a88d98943b040450e462d8a5218b26a2c043229909e60cc8278927b148c49e4cd78cf2446229ed28f0a7913d629184f4969f406c66b8123169d35061c7835e9a7f36742124d3b9b2e364269acd19249934962aa85250c021bec697402786f637640134c4d83aa36444d7823105dd30de6e28992976f0e3c3088eac8fcb3d443f24bb3a49e1b3a3b1c7631f9d2e3633c928d08aa42aa5b3d11d0aaa14949268d3f212e35023d0c4cb0f412d2e34984ee8427084c5b64b498aaa0ecc92584cb1e6e34647df47a1a062358479b4611819a12d42a9886f0e6e1cf46e586111e520762361c6270d861e82032c4cf0aaa) (ReplayFast.packedGroup 6 0x6443578a3d14f200043578a610342418453a41a18a5a15643678571092e137400086af04f6214c42a81a114de358c9258fdf1e56248c5398a71085606c4522830701323d240d481a707aa364477183731e9e06f43cf41a98002298421581b114de455c0b181a88363177c18087ba835303342a9800114de215452281a90e4a1bac3ac81e11762072449c8373063a0cca0d4c6271b9211ec07883771c5e14f20d0c52d0ab215c400086af04f60f9c28f85dd22523ea453986ef122e132453889230aa603340d081e102c62a8488e8b670d261f320d0c1c90a76351c1bb8f0883231abc0c8419783aa36a20c8c00112ba261a0bfc22d1589043e83081008127000457e90611659009e0668aac800337140008a9b0f261cfc9278001004e2a6c3c58e230ef605fc0d0809320223c747e181631d523a8c07f4001800205fc4328867012629740c88027035a06840c9810f0faa2a2418780d1226106460c8802703420ca40dc819115361e2c711877b0f0e05fc0d08027035a00041cf8b0f127a03fc0b18ea315050646000802702fe34e454b417f8342009c70d8191035240540bf819701fd06a61c381d31c3606a40d585051d6233640d88cd9004e148c00081f306f623c45a2827883630ca40498027000222345788b45036203fa0d0c09303422a6c3c9873f053e3ac41ca924f14a10a7e0d08027053e0e540dc8a6c872b009c83c81a0853f2a6c3c5877b004e386c0c890151a4e03fc33081978aba065a0d0c29f000206847588a6a84f3066407f816f05f23aaa0d0c093000209e475881a0853f009c000829f1a722c4214fc02702da000463180ff0aba0a7c8158a96853f06b470d8505032206a473f830c84f3009c0b685230dc505fe01381098cc219e446b80fe812705fc0138523033237140498a9b103a1ccc80a878b0cc203fc3bd82790aba1a2c1bb86010a06149c4ae8697251e17c430d8aea812737140bf800104f60e244ae908706e24a3c4338543012622f408441f3833207ca0cbc0270a0a064462a84f28127009c0d68d40804f009c0cb835907ca024a084c63304f634b414f4093821245cc750809282130e541bb819701262a6c3c5877b0a9a0424000906d246a4a3c19188170c66146c34486610d2e34b474c884a87cb3b6c04943959c06024a0cbc09315361e1c6bc8d2f01262a6c3c9873f1d6e024c54d87930e7e04241c9837707321e2c3bd87890e96372c2a6851b004e1a243458661072a29b42f88e3f05f21934324852f1242294446281971a8e299c53281c915ce10ac0ee929b14d10e5604981090a362a6c3c5877b0d161a2433087930e7e0e4c1bb83990f12355c3a58dcb0a9a009c75e80ff0a522a846f68ae702c60ea46a381dd0a72493c754864d0c92383c2218a568127024c0008699102d064e45e86330abe34cc34b91ef248247f2049cdc5004e024c1ac8192836f18ec34541a185f229720c9c0010212293401380931c922a4c28a8f18812700040848a97032624b40d08a6b10ce2194013906115260e2431981b7072a024a0dbc6750cde2bbc2c940938aba14a4049830f1bda13cc023817b135e06dc0a8845d07c90e562ae85290712494c6da827b1a8e07545768da90af237b427980470f6606f4715870083430e3c1ae41939b8a009c0c98e4902120004549851503410a7e445869683433c641ac8a4c83271bfc0c941978712494c13d90c70d65064e0008109004e219454b8a6b20c219a443785290aba1ce4308877b1512391c5408e7d1c1e0ecc330866f1d6a1a1c5608a4d0bae34a2084ce19004d040e6e091fc817f0a1c144828b18522b6c5dc408d81962ada02ac0eb0ab61fea015c7c3057d009e013838f0056015407c8193072a260a02ac001071e00ac01380f9132100ae0158e5100020e1c01380550056202c4068eb71c3a1cdc29d8dcb24c227240468103138501560158193000239444d3402b80560e540d0402b832600044d38a9b0f161dec3c48d570e961e1c766854d0a361fc43fa87f70fe626a401386890d16165c2eb81d307163a6472385d910da267c08488091c3602fc04680970eb6268c44c80ff1342188c25283a90cc641cc3e2842b1762110c27180550056029c30581690efd009e0cb802715361e4c39f924f004e2a6c3c38d79053e064c6978982804f0a7c013439595361e4c39f924e853f068454d87930e7e15340c9924f1c7e23e20d0c0010326274c4d3914b15720b4c3ea41979ca200040c989a7120a032c17b8e1d0a660e52013c1930002269c48280271321064e0bf81931cde3b6c00086ff1209064e000895d132215343f687ef071e3a644c08633085a0d7a0bfc001102d043e1c78362818715442a989c6804f0bdc70a40019b8a065c000810f0ab2064c0138d6306b2291c73b4027800213bc07f810f0eca05fc013892510b6215c061402783421b3c27780ff0a2a493c39c877b0d16177c2eb87351bca065c000810f06f6009c835891d1baa24a20d0c197032613bc07f8001021e06841ac851506f63bcc524891d0606112a0d0c5150d66187c33088810d121f0439f83f482ff064c27780ff0002043c1f38e4702061edc3e0877b0d9e1d2c39f87d7053e05fc21a88811496182406090c10342249a21ace470f821cfc28a83f586f6495c779891c82ff1acc30f817e853f24a40d0c37b24ad))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7e0498055011a0c341a941dd850e15741a98c1703ba0a1c14b829918222eac7a8902f12910d4e18886b0861b06b414385590d5e419c0c5817f061a05dc199d2631c2d0c360d6830c865b0a1c610829705323044722902f0d2d0c361878364811b01540d6808d0316419a046c09300aa06b4143855d20ce3e2c7d1808d02ee46fc13ccc4717720a546144177850e371c615408d812601540bb81ad02da0e7404641dd98421a4c4a48ff31ea22eac14a8c1083631a4c837419198ba27a4614417f8a4a1564349927921563f2c0ac845503b905de35781b0821f270460a408d850e00044ab80cb18162ee4032cf8b1f450156032808d02ee26c489a8a6b00aa05fc0498191021e2a9a0c8c065011a05dc1ad89b0821f0dfc17a831107363312046c05502ee01940bf8093050e0234087820b219a1ca4080410f821e14a42ae828703220c4489081f3850e0cb20c8c55d226a0d6c0c88381251e367c2f7837f15760e7a0c8c62d10ca219c5268d9f03c60bd45408175151d02368308101011a0f944c8408d8aba07ca02ac05502ee0f940bf405580ca024c02a808d050e03ac0c88177061a29ac83081010aba09e41ad8fa5178d01560c8817700ca015489a892c80ab06440bb806500aa44d45354055812601940bb81910196157c143830d20c20404294827906b629341068055178d0c360c8913502ed09e62948f5122de314a0c8c06501260a1c48280cb22620194482817f0126064403289910126019448280cb136205dc13c8c33020109e62af817703e70e0c83e8e391bbe1414337830c82ef0194000817714ee03e4032800102ee29dc0bf80930322255a0f1c4c308624a1474341bd8ede1ddc6f286f51f661a720bbc065000238644de40658d5e05fc049817700ca03e418c82872261019603281cb01fe154400082790dee0cca032c1bd0002435c3ff86d700ca206c4dc41bd8a4a00040c88f2b122e06f20c8c1cb1f2a0e54375849a82ef05fc0498001032214b40f985590ae203fc24b8353086a298453881770a2a19ac06881e30c1e1dd221ac09302fe38640c8442d95ea0eac579431980020c621a9c1f301fe14b448b80011e56418457b912915e50c6606580d112a107ce000831923e649140f9433599262f941478cbe863314b4143855500020c640758e19124629c4065860f17c61a4c93c85fb1ff22f947ef910c865b30ac82392791b050c6629680011e56245c0f9ce1914e644a453741918002261c4d5819120c226ea0c8c559000235f424b8191153a498c6b189b9136e26d4313842b23c906460008525050e42342ac89ab11fa06a406582fb178e2f4c0c889b70c1e2f8c3499279054e422c5f3832d196906467958917032226d20eec7150c4106a62928054832305d44dc417f812605fc0c889d316220004597810f01262c440d4896900022cbc14385290aba42340f98b4701a22c4414381dd24960c6407680af01620e041b84319978e08341ad8ac683e70a1c294908d11de2c446cf81dd86b62cf42ee8ac70bde083464741b998560c6489341a980022cbc0e5811b01961dcc08085290aba0a1c3fd8bb883231abc00089bf00022bf400080f9039625643b98b2d0a5a0a1c02a8e9282ff05fc0008b2f152e44d44e9417f8d5e00044df80011c3229e2049c191012605fc0dc81a90d9e2b320dcc6cf15e105fe0c881b902fe06e40ee86af162107760c8809303721abc0b6819503961ee46fb908902020304370855d1b961c9c18481dd0aa62d1c30f82bf041645ec19a41b98362024a0d4c16d03e505fe184838104f60db418e908302fe0d4a049c1a9012606440dc83f587ca2bc20dcc1a90372024c0c8810120c22c441f2c37f20590e7e1cd8cec837306a41cf838104f6363c0dc858d15d90e7e0d480930322274c6cd831d10f107ce0e583951f2a1bac76341a98126000457d8191039606a40c8809300022cbc4de8afb0a52157400081cb072a3e548418d9b0a6614dc3da86eb0eb23b1c761816303e61a1c278851f0c760ea458c903116421904221432f865e0d32049c1910d5e024a1cac37f1bb5024e04986ce866703e44a34093812615640e5800106660dfc07c89471a6e3e546ed8af50dd614cc30f81df03da03044168af68667024c13c835f01260dfc0e58f951bb61bac2998ec703be058c13d80c11542447434991fe84f309e407f41f39f2a238a049c001137e00040cf852d0ab2072c07c809312b207cc75680cd0ec507ce29688cb11920ccc48b8b1b03e62ca2199cb4902f640c213cc1cb126d07ce28f8fb0832307cc357819114d625745664191832207cc357827914ba2a5c0cc886710ca05b40d6852318c604042ae839b06c20e74199892d04f640846da8aed03ae075454485790b0219bc4d6830d0a4e2a042f485dd2302307c5478fab021a2cfa199c16d0666302c0ac902084f306440f981ad0706074c1b78e310aba09e2199c1ad1816311c0c3803f00720a7e7688bb884f338e483e85051e9e0c320f9c1b1032101de0f9893300ee253a0f9c07300e22aaa0dec94f2252254a0d8c1ad06bd068630087ce832306440d081b1226a29744338a6b10ca418408081b98a52157413d838120da351c57685790cba19bc35984f31bda060469d87b283630644000848712ba29da0d4c773165506860c8899112ba269a0c8c6cf0002) (ReplayFast.packedGroup 6 0x2b4c3fa47e38cc219e43f147f59c661e2c711877b1bf2481c7e18d27126a04043f9c6611c511fc676c886c8227045c0f481128fcb25742a687e51d320d544cd47e58e521f923f6c55d21951ca658f87930dba1e1c25e87288fcb15341aa904b11ee177c63c81cd894a12dc0e68903202623fa394c1d3070a221c7c180f102661ca44d147e391ae04023eec54d019612f471347db886212fc6a58eb91e711f562588e8887870f0c4a44427861e109a3e6c8450002231a3e2c9e7000229e222bc46708ad1f0e53b800113c915062a08e848f77072c80b47b9a46227521dec10b10f60ef233dc55b0cf51ece25d80730ef61d547118f891a351e160e581950f091ebe215862707f9017602e80a08f5b045c35047a38a660e523d0c5250c611e3e2ee84a31d3d1e1628b8e9502de457a3bbc8ad000220c23baca750002278a3b9c923000224223b7ca6f000227723b2c94f000224423b1c4b509762c4a3adc0f914891d5e16b87408e6f01d45b741d1a1020742399c00105f20c0c485472989523ed2393c127025a2d32392c12b17411c4607f8a1c8dff065428e8f7081d7118c07546f3800e00fc7cf43ed87da1bca37bcbf9051e2fd2373c6e716a90ebe01483ae8d3b1a7442146f5996e305426f8cc082ef05dc53b46f399ee2e441f88cee81272cc404946e797120a3c5bc46e399760a3c64746bd807608a234ec001118519ae1d283a7159519a60588e628ca72da461c8c570e8a316a316cc8f17c20a3c65d43e99e1e2ee211dc3e90476327a308c05d037e43ea186c30d0be332145c5824b199513f627e8b6886a72ea40248343068e0d4a2f3c003001a03922ddc0b105524032196c32d188d159665c90af17bd155e1f384da89fb2ee408e8bec89df016c3c244e7850e0392272d1631ccd138e2a08adc87d308ec1f48c8489c3146c3c7449b8f5a04021f9cb69177204ac62c41e18b1a0e9c31781e087db0fb467883f3171d0fb61f683ef172511ee23d8cfe85232de45ca8291171110b62168cf888a311447b54403880632a223dcc8f052232ea228cc2f047e09145bc444b97ea0a445fc429b99f2323414d8bde886b322c1488cb6885b32e41488c8c880731ec1488c9c87d7002c68780e687d308f45c543e58c9a31621e0cce7191a0cac60e43bf8b5a1c421b4c60306aa0efa196c32d17d9008e011807886a742dc4038364866704bc62c432d82462da218dc29719fd0c3614a8b79049a323a14ac249048e2e4a11dcadf048e08ec5c141f398520a5c62e41e1874a2a1a0dec3e7079103ee026812501f503ae0a282b301d506e625e8912835f12f40d741b18b660ac463f41af896212dc4ad41a98b623eea0bfc65d07d505de1bc837f165d03f6143831a81272cd459c84ad1681023647e89b500ea265a032cba7177a137c5e24055a156116c6be403980aa06b40498001007201940468b1115f603f40bb8b0d031605bc1ce8c1705ea022c55341778d261a540008afb050e05dc1f2828700022bec0bb91bf0d2a05fc7fb839d03e6149c5808db90bba42ca0bfc28702ee46fc3498e0f160217741ce90b3011617ba0bbc6930d2a227444f828723463fcc4a484f31ea2140c2828527160217741ce9047216617bc6f783c108aa0da420185c5189903f60008afb035a05dc586818b02de30843078b050abe05fc06080df22f605bc2a8889d113e139473c81bd14d60ddc07e417f98422eac14c8311182d05de0008afb0aba05fc0bb81ad1f56227c44e82871c2e22e40ad803f1ce200040d88afa82ef0e740bb417f8aba148c143817f03522c143078c21035e252427985271602450c2ee8cfe835f157429191210d92149c2738037160233cc5ca85dd07d206bc3a741a98a4605fc2ae903116021a5c2ee80df0aba148c44e889f0cc21a143bd87d703c62c220bfc00115f605fc0d48b0482ff15741439031160217740dc8f5112921d1c33087e3161102360d6828700021abc57e81e1031605fc199808c83c300043578559050e0c343498dad15f215440b78295079a306c0f08af50d9210b401b84d1240a307424e8af683c3030400084cf1b4630740e481e10dde1dec1968c170c9a3c72196c1411ac62d841f78af2852b05bc0008bab01a22bd42678c1d065a305c32682950516191460f8c11182a308c1358564865b0004825830f14c22a8c0ca86e6861b00043578559061a2be42a8816f1842183c57a84cf183a191c8bd8fbc861b00043578afd0ab20a1c292808d24c64482046c2870fca1abc0008c2b05e6023457a81a981a2043e3078be2811b1abc2ac84cf105a3cdc57b817515e5019601c8055035a024c143808d1296032c5dc80eb0abe019417d85230196000457d8c0b02de04048188b0100e6177425d81370de61b62046c1ad021e02340c5410f80021abc0468f6d15f1023600086af128e032c14381a9177100e60498055011a0c340878353035a062c2ae82870d620cb4349803907cb2f3c01f84591ce2151201cc10f01260a1c0468055061a0d4c358832d237e1a4c0d6818b208e17fc1c08e29073e00e4895912d0d261144585836b20650e7e0c38e7123690cb602a81ad031615740498177007e061c738815b0361077632b8c5c83632c2c1c09018821f024c02a808d061a05b40ee839f182e05b407f81b118420cb414b8299051a157c608810f1c89)) (q (ReplayFast.packedGroup 6 0x242c5008a0510b6275c253914b01e21cf4399839890b70de429847cb894e14746e487ca8e7b1cd439e8ecd1c0e3cf242cc101090e000450147dd85e61f743224857880a104c28648518c1e213e59080011461212e0008a2c908715748f548418266208a40fc8930002207a418c9ef13e605d44fc482d95e62bf48948af6902b21d40008814902f15743588d63102d206e320863d193232bc11e8b9a902f1574349861f0792314a3fbca45000227520e6c1cd19b6338431e8ce2839b0734323864119c907360e68cdc8c8b326c322864b1a251f76321864d1a211ece32b8f1283e707cc0d547af8b5a35da3cec2c7058a2d0a140cf671605075e0eb828106e51e362a6907b1ece27123abc55b18a51b6e0868ac28ce7164409b4605909201ec47845cf802e0024073844c8b7b244c099895e8b0314a4390866d0b86314a2b3c51b18f214cc78444898c8e332a088c111022a3a4209ac4bb02690fee3448fe51a3d0e7e3ab814886c318bc35443238c12233218bc6ad00710c4e28d82959fba1a220ffc133007106be2b08038832f223c74e402b8702065c1c08d471e220754836827b07b24a3c0d78317062600ac1b08323066e4a8406e81ff05ce04340f48abc83ff43bc852402b9a8e3c4430a86af03aa09ec1ec928f0d6606bc18b86ad06260d5c4388aed005648742c0858d0202218c31c8e6723c616f415a829507f607fa14ac1010bde0a520d4c67313ed00ae359855d18a62a8434b81a9008e00aa0ffc9eb13ee27c47b989ee835f0e74357838103fe06bc356831312ba41b41cf831d0c5201ec5268d9b158d0c261a0879e83ff06bc0ff833b10f107fe1c081af073e06bc1ec86b3062604046a3827b20da3c4468a8337056e0f3483a82951b6242fc8ca41af8d5a0c4c4ae83811a8e09ec184906d032e0d841ec81d515da07fc35986af0b02161c2c6888f0202218c31186390b9e0b9c24481150a7a06bc31483fb80f6159a0d7c78d056e1c8430287f708420fec36d812d035e24b44b4908312311e3602090750e81173e2e78e690f3a3732314c62913ed1ba622d88408cbb19748db400f801e0c9a339c9f912da32044ea4629a1c627e21ecc01907b117c61218b6487b30034002801507b10a5660482950be1159e553906113ed122e25284bd12290e7e184848a86270e04189419784f640840cb836c8627180c2ae831306b60d5431486970d660e7c8618566873f19cc1cf803f203d19ce2ae86971fe6407a314c66f102d07fe843852918a613cc390804706e20adc0ff82b88acf421c10d879f1ce20dc2245c38104f621e491a833b06720cdc27984f705720adc29381a887cb0f9462d41ff88d207fa1fdcc6f1876090c62543d9a51e25520fbc673209904de0f4810d03c103d63d9878a81930a64664407b8dd20404288854d0ace1e240fb81cb1aae3af4356862900f6032449d8b0681930404288854d0ace3fec0fb407b8dd212f408085110a9a159c3c48dcb03ee072c06487f51aae3af43c687a90f261b743c5877b0d5a18a42af848b1036032c17d87dd07f604dc07b80f50bb2177c2ee807b0d8e0f648ba448b8702289a0fbc1010a22153437485670f12355c75e86ad0c5204cc536848b14ca1ebc52881f720411ebe0998a650a9a20b43d78a6689170e042af848b0c520404288854d0dd2159c3c48d571d7a04cc25e878d0f521e2c3bd8a5107f6177c0458a42905b15342b3878d0f521e243a5811b0ac20bec4e687dc891709ec184848a87f71a148be83fa90373474567481784f62bb209ac301026911ce0b786f90df6372c71184728feb1e2c71187891b961e1c6bc81cb02de06547ba8de721b11ba608086290dd21fd480281010c521ba435687f5204625323fac133031e2482374c6e90202401408086e91a421e2c3bd86290a2215343fa86ad06b6347474b8aa88feb04043748d210f16388c31485110a9a1ab468e8fc313651ba60809061020218a437481330fea0d6c52147f5826615342ef87ed18f21fd425284b114ce38dc53246e9831e04cc7e2898483c315ec0f0462986ae18a4080881706aa1ba42a68e990d5a266a40bc1330a9a0d543568e99149d18a6314835702020d547e281330a9a3a644c0480b899a17ba3fad06114c518a631481008fe701d48c241339c3204ca3f8c78b0ef6146c34543bd8d4e0ef2081c6810cfe34b435986a302051ca64bd82be8c0b00ec7a141cd8c76337a099c13306be073428e8e330f16388c6ff81331ae90736356838303a604cc1b781cd1366418428d8a9b02021e2c2ae877b0d12198484585271ae227120e6c38303a6351c394838303a60dc482581330a9a23ec8308101161618146a381cd0fda48fc3f988fe8fdb12dc2ee8c788fcb480c1a447e3897a48fa015cd87005504ce1c38eaf0ac204cc35843859f8603fa0fbc1c9127504ce356813283570e74623413392ba0d543fa84bd0fca38cc3c986dd0f16388c3f183850fe204cc078928f03ee074c28281ab06e20a0c7e180ff10721fb23fac7e512ba1fd2308c35b0c210fae00c83ea8eeb144c77346bf8d7e179a1e1c67507851ae60808774835311a40d446178d722a2a2b9c57f0c2d0e861d0857290133f2462643b597fa0ed2403c0151b491b0e24e86c28ff70c0452d47f796a2272a220cbd718f50eb622083ac8feb0e141aa81d32096) (ReplayFast.packedGroup 6 0x3963fc822300820aea00ec35b01ca03d42ff820700560c4c1888019003a1fe42ae852924f218846cf85ef154a42cc2348b4a81eb039400c802b06260c441ad801d0ff2157429490470d26374c36484690ead03961ad802b06260c4400c801d01ca14a4846896681cb1ab4188801900560c4c00e8529211a30ac04ec00b0a52157410380b11ba61a5c076866f0cea367c1ea809d0f620a142c980e51cce26bc7ec801e81cb14a40bd81d508ae13c204ec00b040e078a00ec311005601ec50889eb0a92297c3f68a0f141638dc76940198032284c00c8001062e2bea00cc5590d5e14b435590d70ae2358c264882d000228545058a0f0c4a2832005c01d0aba002c089800b01ea1abc42286ad1009002e00e855d0746002c28d801918a6198414a4019801604cc00e83a3013a058c4a48661003220743f74019803200741d1809d02c6252433c86611d36002c2a6813301ea1ab4435878d0501027600e8e9b01ea002c28d86ad013a265400c878b11a61114407409d801604cc80887ee80330674005c01d01ea1ab435783a311e2002c43380191c9219e441c880d1292143c0b180a480330c5c07a40139c9200e2005c01d01ea1ab4357802b03d2002c00c8013090603943f3810f0072078408b8e49013a13f207ac01d074603d409b800110aa04cc3e6911d10be1aac0c181fe826f03d400e855d022721fc40940f5822604dc07c8001003a15741d183f501ea314c33086ab0f9a15343f140f5803a157474d885f090e22ac07a87cc826f209c09b834b074e007458581c924c904de3398113822604dc1c7834b1a1e0e0a1c7c137104e044c00e855d074641742438c530cc213ea09bc11301f20fd409b8383a0461f3209bc001003a07a42c1857b0dae0fac7ef88af0bd222ac06685dd1781044e4658001109100761c18001003a04dc08991110706007409b81130202181403d886720c23e5444f86df1f860d5c4064383803a04dc08988491026408c422401d83d20e8c005801d0032160c2bd80130706130426285e9071e454c419882f217a474a1c7c00103d20e0c262838f0d5e22aa1c7c0010af6160c0f48383098a17a426083a30bba31a43578e72870704dc357838310aa000440943838226343c335848d05a607a41d383a5206e0e3c000838310910e3e68786af0016007445f838f0a2a062433580f1104e0fd42438f75039605bc0ca8473181d0e3e687866b091a0b4c1d185830af61abc75383f50bd222ac2ee84bb19b6342c1dc8e730626187c71d4383871e00041be83f50696417466987eb09763a9c41741e1a02607a209bc1e90746002c1d380190b0615ec09b802b0626078424180e5070604cc3f380cb021e11bc25f88d10bd22f82087c02b0626032c09985890af62364310810e870700ac005801901ca0c4c1d385890af644cc1c181d30c420dc43ce83d2890722140f441e18d5e04de09b88d50f9904de089800b003a006400981331092454c099851b104e07a4690878b0ef6399424188e70fd5044e09b858d0b2215ec317800b003a16440898b42826f1aac0f08845003a004c005801922a61ab44138591102634843c9873f026e0d2c45441e18d5a000445f85150b221aac3e6813310aa067c7b880f103c10c2e1858312890f200c00087ea87eb1f6400087e087a71f645ec88328577258415d831287730bec17c87e08697209c18187d8857b0ab47ab40bf8cae317462180bf188d080615e8bd1062507f60fe820106950e4e0cc8ffe81eb03d470443138726000424386ad07260c4c1e9803886270f4c1c98001090e04cc03d854d07ea157418986610d2e1fb452a83b90b0e17fc1cd8aec87eb0e4c2a68001090e0f4c81186ad159e41ec4d48e9906b621b21e9c6cf0726000424384a707a6297435683f487a71b3c25383d3072600042438355134e21b48258f8d1285129e1e9839315361e2c3bd8001090e01ec099855d094e260c78e86010a4e3aa2253c001090e1ab454d878b0ef6146c89e89a91e3a0d5485843d3872600041ab848687270e4c1e984870a3243c21e9c3d309660e4c0f287ca8727129c28d856b13ae067c3998a07072621b42ef8e971e12159c3da853b094a12c425b8d7903de28044ff929313f90e4e1c9851106b625ba399c6ad072515ae288896f07263bb41e94511872614444eb8519a0960f4a288c51d033232b464b87bf0e622a2c74b8d2710da0cbc04543938726129e3678a0487270e4c243923113ae0f4c25284b1096e28044ff8e4313f90e4e253851d0ad61e4c39f8393090d129e24384a7140e25bc288923113ad144646f83d2894f121c1e988191b8625bc25385110a3221644fe8d9f13fe152c1e991150967412c4eb44a787a6412c2b58ffb13ad0f4e3678a05094e0f4c24384b3140e408c4eb81d31f0512ce1e986ad090d0f4e36783d313fe129c1c786b109660e344eb44b38e661b3c502890b0966146c6dd85318f261cfc45443d38a62242c3678a0507a627f44008e0887a71b3c50284a712160f4c311855f0fb6182425e8733212114c629889fd0d9e281424384a70d5a281c811901313ad14c63678a05090e242c727896f0d5a281c811913513ad129e3678a011216281425384870e7a275c29887cb8d5a3d8239ec4a7090e1cf43568a068e7b242c5008a05094e121c3139135229625bc07887ca894f))) (q (q (ReplayFast.packedGroup 6 0x2efc08f8bf08fdb12c425a89568fd706ac6e747e78962129442587e68f9b1f3459384a912ad1f3625e84a512a50d2e1a580010f991f9e25884a516391f96187835c852b146c14a47e3800223ca3f0c17b003d1f76000897e8fb7178432a47d99e2a2e9408e8bd48e8f2a345d687468fa7074c1c3836e8fa328ac3138a248f9b1f3451b84a314511f3625b84a514491f2e2d982268c8b0ee40f841cd839a1f7432486448f9310cc86847138abe45fc11344dd86820cdc7784287850e1372189c2870e25075e0eb83128f7f210c18945cf8b9e0c4a246c48d06251ca639483128dd31ba418943d987b20c4a081c103062500ae01583128f631f9418941bb850e06ea3cec28716ed179e14385e68cd30a1c3344799850e43a23c6c2871c090da614383688eef0a1c7d1475790c60c4a3a1ca4b0625115e22b83128883110418943f587ea0c4a364c2870d911cf61438f7c8e670a1c807472b850e2f2a35fc2870d7d1c06143911a8de70a1c66846d7850e3fda367c28712c91ade14390268d670a1c817469f850e4032339c28717e519ae143905a8cb70a1c4034621850e2eba077c28701dd17ee14385fa8c3f0a1c883461d850e3d4230dd2150625185614389628c230a1c56c4605a32a0c4a300c287208117d683683128bd322041894597850e46722c9c2872375164614391668b1f0a1c87c458d850e44022c4c2871e59160e14390428afb0a1c70b457b850e36da2b9c2871afd15ae6a383128acf3524189409d813a0c4a2b1c61506250ad615a831285630ac4189421b84360c4a110c221062508ae143822a85530aa418942af855e0c4a159c2b306250ab6156831281c7038c18942ab85560c4a151c2a306250a96152831284ff09fc189427d84fa0c4a06dc0db0625086610c8312844f0a1c1134223850e088a076c28701d90afe15f83128a931874189453d8c360c4a10ec21d06250ade15b8312862b0c5418940d781ae0c4a06ec0dd0625146630f83128a231b6c17540e181c20c4a27dc95d06251396395837b069913760a081ba875f156434b42f584d2099c12883550c060a1c7a88c5b16d2137462b83af0e86362418f8c38833b00ac18982f514862a9c4f5819d1551134e1c0836e851700ac56a8d7f0e26252424d406596b24574032828b182a137c65b429799f2323414b8cc8896743d410a44a798ba30a414b8c4682cb072c0ca852306fe0e547ca8eef1dee418c348868f0f6a059427f86890d16165c1d0400b801617d2088c00b0221123600586b68207002c08141d1801607420f1c00b03c5064e0058192890f002c4a04483801615ca239c00b0cb5115e005889a889b002c4044445801620f2220c00b0e010fd600587d087d7002c45c43d5801626b21e9c00b23f90ee60058f5c874f002c1ea43a5801614f21cfc00b1f7d0d6e00591ee86af002c804431b80163642112c00b1ccd08360058e908357002c72c40e5801634ca04ec00b1a5901f60058592803f002c00f401d86b601f407281ab226a275435689f906fe00746ee869f0a66189c18887ed13e623ac4f7401d835601f41ab801d01ca146c00b87cf0fa61dec703915522722a64080809d13dd06ae03e80e500f61ab428d8133153606ac3c387890f1637946e5877b0d121a2c33086431542058c7978ec70d36293a072c35700fa1abc00e89f70d5a0e3a04ecd9f13e101f6188807c811305042b1407d847200ac03e85ef012a02241dc9167099a054a044c02b01ca0d5c11c807d1c7a0c4c61580b1111e1ab400e809d032e1a5c37990b880fb0d5c11c802b00fa427c11187f9044a001c2bc8381064e39d434b407d86ae08e40158313011201f418680950c220c6c552820d215231ea18dcc8f0636332a044c0e506ae00ac18990b3073e08e404a8ebb154901f600580e506ae005c01580b1074e01f40448e671b22201c1d243a7847200ac3a082d702a2118c7fb911e81cb0d5c11c802b06260394823813707720e9c308830c874f00ac189823906ae03948238137074e0ee66ca91670bde0f742348463190d0e9e11c8357005603941898441215242d21d2c00b038213921d1c5090a0a3cd213dc27b06250e3e1948038870708041638c2a86eb29c400089de8697134c58c84a3164d0c5e3e38e5312ad0c1e157824f21fd0a0616b8148826300ac09840179b1e0a0400b8893060e1ffc411813320f6214a183cd8f0502005c42082811b1e214c00b851b1126208c0c78a9b11761e243c58dcb0ef62a7c93b8aa085030c1c1408001002e211c8118810860f081c10481d31df10a5646d88768503005c000820704120dd4918881083ff494c189401783d21aac6c7828105720a540f481ff002e00044088d8f103e0bcc1018209204a13ea08bc3070625005e6c7881f00020c5c17982070406002400b857d022e14946be87c9106e131448b80e71ff21a4c10043179b1e2a7441b8117248a498c41590c90eed045e101801b001208240c6811718310ae66c782b8852b363c14a82b99192000442342959b1e0dec140c039104507fe6c782070406082440f869d026e07fc3498c1883ff07841018207026e363c2c580090afa354c3cc8d7d08c6188440b85ce83d3363c34e41e1840e080c2269047062504de15c813192ce0c4a08bc58f0afa19f2089c0f702624692087c6b3062503d600582072015) (ReplayFast.packedGroup 6 0x2dc43a28c3e80bb0e740158299094e1a4c080829907020e6c0e080bf00ba363493a405d873a00ac14c84a700ca0e6c0808381038202fc819808b006e19cc2318e0f00ba0bbc6fa83e487370e74145810100560a642538381040e00dc1dc806508d611a405f883b01161abc1cd86930692203c0ce439b8b5e468c24d429985160404015866507361acc3ff83370b72406473a89c10c4211b2145c101073a00ac0ee90f30cca30a2080c02b073a07cc13c85b30d2a0a2c34986030f0204020f9cc5d188e0a645dc41319f823cac6c24093812602fe05f839d026102fe0f980651b460dac05f41f383e600aa239ccd508e6192431f8d0688e711cc68245bd8076165a252c4a5155d0a0616082808a6b09b407e44738c8634221c5d1150a6a1e8a0fcc29503f235c43b241f98ac21ac414a852f03f23a041c8838b03a615746f68cd7119d07e61948561002e069474083910716074c2ae8e7d076607e42de86a9170a19fc340866108e6345c55047e183021f82115c0410b5a08aa411c65d1fa5203e23b8284901b1f0c258837484ab09547f0464d9e5617bc62d864d005648aa326c80d188e3cac2f78c5b05f6193462c84cf22f120361ce80fd101e203462d904b100703e45234027804e24ca245c48b00021f3217ac2010576160c17a40bb803e02ec6b747f998be316c3218c468fd70b6c16f86a88fbf2acc00089f6811b0824004801b01191cf6660828f17cd1c8e2518c6e8c63045c1ae459985f60be402b45178406081c09b43b19432127450d43558002499425489e0845f49943b94171895212ec58a415582aa0e440528923033e243c0b88ffd1af21e1c02b86ab0e7905c63ef80570aba0294491819f121e0ddc11786ab12ae1f8c2a68d711f3a3a644a780f11266492c04c8f49003e36743274155a0c2243a02bc05712ae2564052835480af015c0aa839080af243c8308947014a248c02b851512b23bbc3bd8e9706b224ca0aac0570ac2004c4874057814a1f8c1e1892300ae0e4429289590ab218c202bc05712b1029670c80a512b20ec41e140a58d561fe202bc517014a366c2cc8f9509fe05c402b87b50dbe3a5c69392071f0201e439181548fc70f0c4ab890f0ff2248c83d89470e7a1e2c7118a8b02de0e440b18d711d461d921d8c7f90ab2243c0cc87e307223bf43308e8307611f8e3fc890f02661a641d8838f0c124a344a343b183a61f8c4a88f2b0762253c4fa89528fc70664355895903a6243c291843d0aa613ec18c87e3129e46043b589528fc715642958fdf0ae2254c24b842b0c4e11243ac8de51f72372239ec90f1536255a250c03b15c10c6618c873c8017002c250473d921e033c50c41f1834a07c41678f4c850b081c14287ea87c70f8c8b0471380821c4a380c803156501de051807716d91bd660e8ca5180233f46468ceb19f51ace02081008afb051459b457b998e2e2c6658745193d0f0e1e1857b0d5a241a2bdc57b11ea23cc00088fd0d5e408c482457b91e6000409988fd0d5e24121e1c7e311f90d56811877286231acc15742f5822e0d1a15ec1170e4106e660a828f182101ee25881b880cb00ac03290c300f60e7413c413184f200aa080c02b04560d541134065805601ec1ce82b70b660a2c34a869300ca0d541154065856e00ac3c08049008a0194080409385ea0a2a03dc02b00f600dc37a407b80562cdc00e807b06aa180c2be855d0d263fca03dc31100561b5c3328b370e02024c09e81310af60e042ff82bd0d5a452c3578feb007e0f0c11b874105de18a431c807b098e2aec73b457b8622199487e802a82631644015409380561b5c6ca831100562cdc7bb83110056199459b801d0d5a1abc349815125061cf42bd804312921084080809322060b5c82587410c5231bc607816f133102fe0988693017d0a2634a87151b463faa05fc39d02620a241cd80bf06720db237ac6950d9102fe1ce80bf00550a2634a82b71fe60adc0158101079a457437a8289181104c61ce81308c8f191c3208d028917208c24584a9146d0ee669588ed0771209e1f08115091d208e2458918903f1404282806a903b3cac59b444b88963012188c311166e00aa37bc6f71745206659b84e7102f11ac68c48138b660114113481180322822407c5ef101b15646b186af01f920262318b36900f02c40dd47f3a07637822fec0bd0bfa04da3f7c5ff1fd5006600087f3121a0c0c00c838900021fbc4ec8379033e22a493287350392395a3f9c0010fde39bc4ec401980021fcc00c8001121a0c0c0008a1500021fbc91089d88033000450a87ef13b200646eb89708fe7285400090350fdf38646ba44659452119451d44ff833e13fa241c4bb0fe50d4e145835286d30da40154427820a109a17ac2f500550e4e28b8392842f007407c4035806a085a15bd047056d0e862c5848283fb07f41d0444d861e113227fc4ff1ddd0afe61582be8e4f2c540008a24811b06241a4407780ee0232392c05901e919663f78659173e04b45f54659824e1962097cb5b18962fc40918b6c824304bc5b681210e4e2d72097c725025d201628c8470900704cc4f6480186360dca393cf150e4d1ffe13387328f7300043dc89f68ff3255c099890e8fb308c400f40a187ce0282090c12702422d4a392c1250fb104be5d2812f0e491eae22d84da88bf117c3d547ef9896)) (q (ReplayFast.packedGroup 6 0x4c522836712663cac556855308560ff427d4013803a0d2c00083671266002c1aa81cb00262aac7ef8aaf1d164692009c01d035a24cc1f38073014617bc9158b6e801700741a58001132e004c795801d069600041c7852d06d22abc0058a45034a1eb2005c01d0696072c0008367126606bc5568369155e0f6c25a8553004e0e3c1aa86990a5a20548b283e51f2a0e5431187590a6e3f546a1800b23ee18247e6822104f608021b4c01d06960d5434c800106d10e3e00e83550d320d2c00084c5155e0da63138e1906d106be1aa8699035e0d2a009c01d069600041b38933155612ec00985ef245633da009c01d06960004009899686d30f945224013803a0d2c0008aab06aa004c55684c122522aba009c34b06aa1a642b0856d002600741a580010bde48ac5558ab10c56198434b83ab087a48746344367803a0d541a580010ab20d9c5568363132e14b46b18571155613243128aae86c700740d6836286cf00742ac834b0002133c1b38a45153a358c5578aab0bde48ac3914367803a0d541a580010d32435c4cb88730ac20e3c0b24355803a0d2c00086ab15690d2e1a586ab13f10d2e00e89ed068a38646f187f6868b00741b141bb803a06ea007c00f046d0bc600e8a190266213a084c01d252a12c425b8108845f00741a54189800248c46f18a3e82f3007435841718d2607ca00dc01d0406081c00d40c9893e0f8c3f0408d975a0772040c5090a16175203fcc5d01922f7a015c01d003711ac30c8435005605c4349801b02f2118c23480df01b2062403f8e0f08420254040808d003d01fe015843508d618643498179031201fc0b88463045e316417883eb0d7e0d2a0c4c18905110bc634e80f9096e1dba117c46318b20d2c1de841680ff05c40bc80d901be11ac234845908c61a4c21a802b0abe435c855808d0a8a062400f807f06c506ee58c8133142d05e60bc801b005618b415b8171061e06ec86b86b111be200a0ddc2b702e20c3c1b14179856e05c4187817921ae0d8a0bcc2b702e20c3c1b186b102e238dc15b830f0056133484d801b0c5a237c2ef87df0f72129200dc17108d610d4015801b0bde0fa4266861901b205e4144401b80360c3c0b8401b88d61a4c0b8843500560adc23c881701be368c00d818907d605e42f78db90b8a0da41a48367084d05e634980df003606241f5846902f202041d18e2b06c506260ac818882f30e7c0bc81898cb60d2200dc01b23ae476c032834506b206220b8c02b07d205c4358843500561e740c9417182e2074c1c3837082e311ac30c802b03760a2423581bb02e20ee434984350056157c35b834906ce179c86d82ed05e2095c07e41bb87d200aa0b8c02b07d20ee4015846b08b211a423186ab0c2618e42e2855f0a8a34640e481bb0b32108462c817106aa08ba1dcd14508d61a4c30c8613086a00ac2af863507721adc032865f00f90ee6260843107720ada223c62f08d90d7e00e835e886b0074223417182e2015a201cc5d08061d1421a4479856e118c09b446b994200aa223c44721fa00aa223c7e5005610f407e853504de095c65083e908d2194a1b0c10f0ce219dc081836087cb27b48418ab480cb082403240359c920d72015c46b021e00ac19d803503fe1ac201ac46b021e0cec1b981d303920db433c83290a3208040718137005610f43558f2b1fa20b442718497006a111c09b83e506ee0bcc10080e101820d64244403598da30c423c8034891300ac795864d00020e5c11788310fa21cec03a86ba88f31c2c3608c5d0b4a310a236c1ab0d5111ae28c8137005618c2223c11706c50f962608431228a0ee648b82d318910e768b282248737050c334431986d6368a18bcd19037503ee23c80fa8297163415441098002288a079c6ab01e600040848b370f3a157c36786b70d3e06ec7e98dcf1c16064c3e6814b05f60c5c1638ca11012316218bc4a71012312a084c00102120c645dc41098212064c749814b800205544a341098406081c1f440f38d560e6c75880f302961f0a079c39b01e600043dd89bc81e70e6c065800101e6148c084816302de05b45958afb0aba4a3433c8316821349cc517839a81e706540e5839b0196153428e80f303b636fc6a786ef024a4002079c39b019600040b681091122225407941098736032c0b7816300021c44084855d251a0c5e75184f71fe60c5c3d58bbe8297032c000898715361e243c587931b96388c36e82fb21261dbc0a58fc315161a34388414b800229840b68a2e81e714740ca814b132a1bfc0b587870f1603cc730877b1c46185a1cdc38100021f8a1c0c6ad0786243c48c8eb11ace1dca1b4c585007e1ddc8778510845708ac62d4341832a24c2189c5291ba60e9a177c2670d7901160228efe8533140c5be428b94420dfc4ed4223888e11242158b2507562c520cec997148a2ad46408ab28203099c3cc40938cde19d403e408b8116192c244408b99ee192466440658692005a02ec041103100761ce8c4702020074049866500ba20ec04580650d260d22032c0930d5e1ab43e9819c80bb0e741458101003a0e04049806508c600ac103803f01621ddc02e81510db605641b7401d82020a2c1ce802b094e088c01580b10d3e007402083411ce23684269422382020a2c1ce802b094e270402083690d6615cc11183130cf6126a05fcc7318d6) (ReplayFast.packedGroup 6 0x316c1f88c5686130d0c1844625829e196402b41498292189231ec28105ae18965a78056847f013c2df823f1d89023604690fc8b33169c3f7447f8a02192c23f4501999218fc67d447f8c7a333a1d1c00b0722311c1d18bad049236c461243a38722311c62e83a316d2050c3258c58878703cc1ba43a38722311c0058247049a09046148c5b04aa30e21c8c14116d2002c1c88c5d028a316431e8c5f058e07741854391975a30a4125823d18b636c461c438796be2fdc11e8bf4849330a41248c5a87030e0407e857317c205140a0842100260e1c1c883ef18d10e461c080fd17c205146374387870203f45f0814116dd0e061578be086d33cac00985dd18b505d62ac8d6301e6004c17c84cf1c5a14042828e1b1e8e169432984a302ea0bcc84e42f99ac6004c2ee80f30dae48746dc90b305e6412c1ba86b90b4a12b41d586c31a16132432941f997de04745dd41d3868a08641af40a5856211c203bc3db0025015e03b80a50d56015a03bc00103a6246c03b83c31c32378c2cc40779bae01dc2cc41d38d560292013c6850c12009a03bc38703a61f4c2b582f900ed029605280570002246c4268918814b02940fc8001070107e6052862482ab03043a140a5814a11fc1d1854d02aa3a6432d8368814b000448c80a524621662052c0a5000224641c0865f072219940fc80188ccb02940008e490701197e0528e81253a006432dc3590015184e295801288f3184c24484bd08f1194e1fe800113c119364bb800107d50fde2c283f70c6b28e40008426883b14ac20e4631826e05041004535a2d23ef41d583eb02de0ee200ec01d0a6900d600e80348c53007440641f9803a07e20bbc01d02ed0a2e00e828a876300741d84155803a0552052c01d0149015e00e8056891700742454625803a1f8a310c01d10210dd600e83748c2f00743e14613803a1fb2301c01d0fcd179e00e884e8bab007442845af803a1ec22d2c01d0f89166600e877282e700740b9458d803a1a9a2c2c01d1d59154600e91568a630074352451d803a22c21aec01d06b9144600e88b289ef007442944e5803a230a07ec01d01f9134e00e8b22896f007458e44a5803a2bd224dc01d14e1122600e8b2088ff00744ab4479803a2542235c01d143510a600e8af6884f00745944417803a26e21fec01d14e50fee00e8b2687eb00744dd43ed803a2caa1f5c01d136d0f9600e89bc87c700744df43bd803a287a1dcc01d14310e8e00e890e873f00744b94395803a28821c7c01d10490dbe00e882086cb00741b24369803a251a1b3c01d15f50d5600e89da8697007453a4341803a29e2111c01d14c1088600e8986842f00748e7800704522ea419b91630f6107f63a08273001507b60ac927483b7145c23481e0837731846148331181506be04a801283530fb40d2c4210025067604c801283273cac009418f8cf242aa0b4c43101f33e3c00940f78c660e243ab40f3803a03e2068c5e118b5032e3248c5c818f177400940278cc20eba009c01d018e004c0008a2b004e3ac43b74027803a03440658765004e12f400983030a623a22068c0c7002600043558a2a8197007482580f90edd031e00e8013000203444ba80c701961dba063c0d12096031a068ce19003a004c3b780f9127e1d92065cdd70025031e00e80130eca0c0c00089750f2e004a03bc31d018d004e00e80770ac2285c0688039003a285c0c7894f01ee1dbc07981cb01a22c6c03b8e49162e154428a837f072a13fc8418f950a6e0f3c31187b50eb2032c13d81ed1d2e004c5558a59022e086458987630c35032e00e8a17031e253c07b876f039603cc7248b1701a22c6c7ca86eb0a2a13fc1ca86910d1e3bdc1bf85510652032c0ed81690a2a0fec33381fc81ef386407b418f803a063c8258a6e831f085c07940d18d5601de00e8027142e06ec3b78a9b0f161dec28d807701a22bcc0c78689162e1984294855d105213ca068c01d004e285c0dd876f20462c6c2a68e9915562a6c3c3819f1f3a03c403b86330f121d2c28d88a71c9222f40c983f51626042430780d118ce1de41118429079e3f1a07bc01d01e629bc825801d01e629bc03b86ab163600741c381d322961dac27d83710026166416f82c51a7903ce00e89b5142e01dc45286ab163603cc58b855106820592079c01d00ee26d43558b1b0ab21e8203bc01d00ee2c6c4da81bb0ede009c28e86b480ef00740dd876f004e26d450b88a70c660e2483d80f915e603cc3e38361117a0fd426d8076818f0dec0cc84e4804f00740138b188147086408b82be804f00045144013803a1c9a005c0130002009c00586291c3200740098001004e27e41bd800b0fbe25b40d4851d03320e1c0e9836f063a0d34398872f1c0e1f3c3f940279d62004c00587b8802700740098997004e00d45584027803a009c1c489ed00161c043ef8a9b0f12355c3a587871af2146c52281cb0a9a205475e8aa303262ab40cf84b103ce1de407883cf01462abc31b84950852150c633856a814700740058027102a064c5568701148a067c4f6847f0eb624ca013c01d00161c0452291130fbd004e00e800b0e0229144f687df035a031c0ce801d0a3a38cc49987f515621bfc07b8aaf1dc20ddc3c586370aba3e6c354400b803a0d2c00083670026002c4998f911555004e7ef801d06aa0d2c0008aaf0c4e)))) (q (q (q (ReplayFast.packedGroup 6 0xc03c8bf5023a015c0738053014e18241798275053a1c643d285ff061e0b04005845104b203ba053c05317722da4026800300f22fd4053803119162d5c0738c8d07de10fc1638c930d2603ec64a86d50b42294a03cc079009a2ee45b4803101ce049402b80fd051a0474067826f04ae2fdc3a28c02824b05c402980790bfe01345dc8b690062000c5ab80e7047208f410780fd05820b1c2288387194632ac07780a7087a04ac0928ca48257133491e40799772000c787404d97722da4018800301ce0b141658079027e015c07e80cf04160a3c026812b196d082e0678c8b18f604ae3a2826f0dc501e6001805301ce0b145dc8b69006206a484d812b00ae0c3c015859080a7000c0c8404f861e17ba001c2270062039c1488bdd009e000c0d482650c2a204c5d58d5f066e2f9c2c88bdb087a1e0a027c2b501cd000e24b80e705e6082c113860905220a8438c87a516d2000c5e6804f00622f74014811b027e2e8c14c8be107e2091403c86c71b12014c328429181ce00c45b48003044e0a44154826501fa16cc1018237042a0e240bc42a98062039c0d482a9056b098407e42a9823604fc5ff8c03220a2fda148cb6900060a441548c39023a1c3462d42a98062197a148cb69023a015c11382910533039c132880b0b210a465b4811d0f2a015a12cc497099a1f6c009422796d2000c018822701ce31740ee865f04b22f746518cf1051a046c386425984b2046c1488c5b220a30e2148cbe10e922f3212cc2c704b22f9431d8be084b30b1402b8259023a1d245fb428d80ae04741628bfe82e305c4073425980ae04741628c02844f039c13280fd0062089c11bc2650bde3f5c268852b1b55089e0ee80e704ca0b0c2d68203042b223c0bc91d1088d000e07382c100060772092c3ef0da603ea001c0e7049e16cc113800300620494073824f0b66089c001823701fa002c2668215002508de36b8236842b178412c8c5a824b43b40d44031824a2ee4018812501ce085402b82c509f900c60188de8824b0a340738215056a117402180311aba015c148842d024a1624225428d842a0be440e82f9056a117402184670b72039c183861d1cba080c10a828d0532039c0bc86710c5e19ac68c86a9059e0aa217cc61d1b0a19e414642b5842a2cda146c0310511085607381b904290a2602485b921761a5a10ac0e700aa00c40c841b9861e0e42088c5dd0c5900c614481b907d2039c0188055861e15ca018c0e7037200c4144869500aa0a3416982cf0d521a4c28184f3042a1aac02b83e904060442146c057051213f202ac1b900620a2410a867902f22ee402a8bb482230fcc08884d8842b18741f441b980620a242d880e7058a0a9c22d83b3002608540dc8056842b00c42d880e7054e0ecc07382c1061e15cc10a4031851216c40738031002636141e2845b00560b1416081b900ae0c3c10ac00b0bde11420dcc4bb16da0ad425d8c0082e30c3c005404d993a0a3c5e64031851216c40b8845b081a49a48c58fc1004230a407382a70dce18b41f3859b049606e45d58031023604fc37b8693009a1cf419884b28063039c153862d0dce092c10a82cb179a0c7c38787050d2600c439e41b98c5a1b9c1f380e703720a3c146869319810a36147824b00621c0c3848d890d9a3b745fc813f01fa095c61a417182e21154144828d07e6015a146c28d02e2039c17c86930056081c1b5844505820c3c1ef9161215a0d241b242f9858a00aa146c5b102e20edc1468226856b049408e8bde8553007c40f8d30851b0984073421589fa015a0b8c2890b62039c2fd86d7054e3f0419a909b0c8218b41378d9481cf05c410a80e70513010c23483cd22da03b20f1c4230025039e10a817101ce010434a86c908c61bcc0d440e7a1fa05c407381a9007e0b643fc40e7842a1a4c0b8869501ce0e8c87e859908b2037c2ff82070b4e0c646d1912503c6203c765844c8503180c2f3849d04ef0fec0008a36842b09dc0b884a7008208542c44277842a08ae1968056842b3174065808b08fe085416f8150842b09dc0b840cb842a31741918171074608e406582d903b908560b8822b0502133410a84a6850303b405882778de604da115c1710082129a10acc4718ba18fc3d78c5e82e307cc62080e70bfe08540b881a9029a16c416b81051fd6078422a81fd00920c6a0b8c0e703c208ac13b817104f216cc22f836b101e05e213bc0e7042a430c14081fc845717fc267856d0ade3fac86192790d560be210ac149042a054c073421581ce169c16f82850bfe3fac267817881d3157c34b40e780ae0bec623403f83fa05142be845308c210f40758c5d0c3e03a41638d5d004200fc07384511726329c6808c8f183e17042cf870f0e0a08541958ad119d103a623d84030521035606a80cb055e010407485bb03b903a6231869501d1039e31d8b9719561d2467a40d5819603540fe804105520ad462e82891996327c65985bf0bee09dc5fd80ad18fa08ac0734289819603540fe82b50cca317206ac05705f60352115c43d0af5035659b843d08ba15ea065c145027a0e8c13980d50cce032c10f8343045611842318696845701044e080ed015e08ac1448c5c84570a3472040cb8082165c065822a8ccf051462340d585520ad462e86651996327c65980d517f519963248c5a86470c8c63a465f96d2) (ReplayFast.packedGroup 6 0x244253805501be036428b81430b1e1c4c1ea809704a6077400284a70e26087c28b807f01d200b4338858301ca138c65e848702c20b74040409180aa001406f807901d21804253407980aa000c04880bd00f207546d1407981b201e41ea822506c902f603f805500f2000c04880bd01b211641ce80bf07aa0d1205fd125197902f604880550006039c015409180aa0226001803701da01fc68c407980361caa02ac00503e60014620804f000a000c14185b303c200ec3cc85bd181a0f5418d83210eda053c22f90c2809f001413c401d83f22daa003c45b24d1001602a8005000e01e400e802b0afa10b200ec055009e08f467b801d018d01e60038005035100760038005003a03f403c826500562cdc1004079800a001c8a08079003a03f400380050afa187c21e802b04c6093c32b80be80f30074003800500aa01fc2b2842d094234642734007800e06c4001400780aa001c0758c58800f0fa4002c0790122007400280cb09aa14ac00382a70b6202f4103804f01fa01fc8d880890005032e03c804f06d1024603c804f000e02441b482a68123081c03c804f003a03f400385ff000a015403f86190b6202f467b85dd002603bc29591b101130244065407980aa316400e82c3000e17fc1638207000a135c30c846d02f1013e03c801d80aa31640a38002800f001c15a800705860b1c187800b0ae600740278c83040e16b410a404f80aa177c67b858f046d007611e8007832202c41438002800b001c002830f0016007402a8141028a010404482c10276013c1094089803a01040028145061e002c0448055085a1b5c08a8df3002617841054007800a0c3c044800703521b5c08a8df3000a0c3c00580070352022408a80130bc20074088862c822b04342638226800f007400381118076000a003c005061e043416391e9009e002c00985e10582015467b8147185d001600e80fd00aa022400280070122000a003c4db18b1001607e801d000e0024002811100f2316a088c5d706ae031a00ec08900aa007408a81b9166e05d4044801d022a06e459b80130dae08bc6dc8110845f0454044801d056a06e60098055061e002c2f081b90dae37cc10587cb0c59082e0758cf6837301540d480c1028a10b42f78380835301540bac565047a080208ac01d0112015408a810d098e10e411380ed0ac9045600e8089166e0fa404481750b260f6c03f85b30bf63fac38a8437022a0c6a0bac089166e03f400e81b90401007604482c302ea406400e807f0d921a5c0c8802d867a180200ec2c5058e00b42498003028e0072016c089054e16c42ca81750b32472c861807f0d920b0c80c82c5058e0b0402a83e1090a0f6c1d2801302b600b467b85e10de905d616282c7040e01fc24a83e101970c6c2a240898862022406582c705860b1424a850709820492065c089047a00aa044c43100fe032c0158089061e15cc3a340898862032c15a802a80ab022400980550976015a065c2c7058a124202ac0550112004c25684a30196042454e83c28213212c25b405580aa04240ba82c70352082c32391268353125c02a80e9011203942db847109c6184419e90f682eb042424b80550112004c01587b30112039414441098112013a072cd850cf2187202ac055000602240a081b101ca08bc355926302e9039622a8a8c80ab150c044849700aa00ac163830f1ef208bc86b834480ab06a42a1849700aa11ba044c109048a0c3c00585df011203944478c5a81130c3c2b9800303620222072c245061e002c084801b092e01fc01582c70582096407283b501d205046c9881b16fd0966084802b058e0914187800b0bbe01fc62d85c71b9e358c0bc4257858e442a122c1091aaa3cac24540ef9fd603bc3f4422787b6350c2fd878d0c6e16c420e817882770b141638d428213042403d849700fe14ac2b840a7895212d40538001096d0426084807f1ac50426140849702123e146a1854305a207d401f4109821a0a0203fc53f0abe156403f8109050245240654109827615742af810900fe156402b822700262cdc24b8fc103e603f413182650841089e25c84af0bcd04ee2af81090ab214fc03f85b3092e17ec1408f8f019501ee02b8479096a000403d85e68213042434a84a682131a5403f85590abe14fc0848b370321042624b828101963e3c7c2813b0705032e0098109095a179a03fc0cb01821a540c8807f044e08f6001814704c603f2113c0cb0d2a03040f9407f8d2a032c060807f0aca0a6c001858f041f0b1c641420b8282000a065c6950abe15742ac80cb18ba175430782f106ea0ee44e381cb0dd9032e2af80cb00ae2cdc17b8bd30d2a157c0658b370ab214fc105829b0402135c16282c72311082e06582b48373098c00140cb9772032c0a28c58835309845d640cb97721a542af81a9052e04dc1cd80ca8353157c4e081dc82e30b4c623413f898a004a095ce550b5d033e13f80ce824b1aa40bc40fb87be45841af40f38a5e004a073c2671759033e2c3858b0afe04dc87e809c814f12d42548a2c80a700044b5404d8a0231c201fc0f30c5100c628d85151475000e073803f000600c472e81a9028a03f4127823901a900fe01f80e70582014a01fc0030062013401f81a8809b039c026807984de03f2029c003009a00ac59b404d800606e4073400380060fa45dc8b69009a)) (q (ReplayFast.packedGroup 6 0x4dc5b4810104720efc8e1804d809a313c628864b18ed016e0808239028a016c5b483010472028202dc23900b62da401b81010b4e0254625808d01ca17ac2e39039014213bc0df809a814306bc1a2408d80b604042d38b69047200cc00784bb0bda042c54a405b988e0c040808b6900660adc11c808d028a06bc0e9403380662da40078c390482311a019c033001e309201dc0b121b900ce080826b0b1e00ec11c814b0b5a02ac01980e701b2189402c8725016e13740e98217035e150c5748118806700ec01981bf00b60282055c58f038a074a019c5ad207217b2007c10104be092411c803305ae003c05540338492040411c81490296003c01942498202091c09b82391b61091e002827a848704bc0a84101988e0924020c2390082090c1238bad0b66093404682d702020522126c239055600ca123c2430082237417182d906d9090e1218c468083311c11c8337001e093401d873323660102007c337001e3f8a020c041045309ec15d404184720cdc6238041045215d4123800f049b0a1c12685f0801f15e42ba800e850f30f41208b6e848f311c11c90e7048730e41218c5a81570b841b6403386da0b845f6836d05c60234623828916d20524091824d048e01ec0a88033188a0a1c61340338156316c62f8c290bf2172c6a285ad239e2dec38b85ed1b0200ca144c25f18b60b8c3218c5e850f172c2d691cf1cf60d142f6823c850710c411242798c262b8a13ac00501c2075a137c61301022b8a136cd1921b90996067821923a1098e05e850c84b3374c0c287910cda0504025407f8df61dec711807e84af13bc286809f01d9094e1038f5e849f038402b4245800a03840d840bf817e143211ec0f3035e071a11bc005041508be03b84928457031c08884f0844f01b40f1422580ee123a08dc11b1465027e08d809e843f046c2ab42158236445a04dc11b0135083608d84d68233046c08c415382363c8202bc15300ad053e0a7805682a3054402b40fd81fa015a07dc0fb00ad025e04b8056835f06bc02b40e181c2015a105c30b00ad081e26780568407130c02b41f98992015a09ec13d00ad0436086805682730c5402b410b8272015a082c10500ad041e083805681bb042c02b40d781ae015a03dc0dd00ad00fe01f807a83ef00141b040a9852602a20f9c0050881040e002810283e30b0431e408d811a31020f5c54b1e7d07760ba84ec801b04cc00641d7800a20120dcc00503fd06c60ba8fe8835300142b5409d800a02720d1c00509f5064600287be80cb080c032418d800a158a0bac0050a310586002853c813f0f9c04f414d87ce0f2a0a3c3e7078d05161f385ee802710940094143883e004a0a0c3bb002504ee25f8012824310340094115881e004a088c3b30025043e1db801281fb133400940fb898e004a077c411002503b6202801281d710040094097812e004a074c5e50025039e204801281cb106c00940df882a004a06cc4190025032e2058012810b0214009408f811e004a063c527002502fe1ef8012817b0f74009405380a6088205dc417000225e205cc7dd07c502d628e8001106902ce2888001106d02662c383a0812b09c48e1408b84f60dca006c5610a9a000428d8a9b0f161dec711808b09ee3a64005809504463fd434482212272138433085291542001400985d7021e37b40c0800d022e02640bc91af088102562b0808b02f2000427b863303ee02460028456811715840bc808995361e1c730854d033e3a647ce800b01e20e2400285f504f6045c59940878026358c02b40818026134402b402787a2177428f87d71ede1dec013407f870a349c6098a8a80f30014087405d8996004a02ac50b0a12095a027c005009d0056002801503a5013e04e8696808b022c62e402d8242053402b4015802201247e08d870b7242ec006879f040600147128f491b52075c00f400d9f8205ec6ad8e49009216e485d85811b0e149c1018011000a005400683df008a094413080fb1a7e31f434b85630556365c41190a702f2416402b836d05ca311c016864318b500b65b98129178500567e08e49009216e485d85810406004400287e104c2005406b9097045500560a480b501722c2a008c03d002200542dc8fc11b0e42ec72480990b010056008803d002a356c2da88892176362c3498e49002e02142a880198626068c05d8200802b004400a81bf007a39246c585790aea0f1c42b80190d561a0a00cc011007a005472483c70132025420980851eca4314005807b23be30b200ac011002a3d4c0e08aa0802b0044862803d000a006400a802d012a1ca483a820f040100b60088f7b0aba2dd200cc03d000a103c7b287bf07910056002802d007a00143948015022e322200ac03d002a0064747818c80331014002803d0e5200445508d8b0af2015c00a8f1100da001413e8201212a02cc24780a700320c9c1e040198c420064252842903d607c4111402d84fa18c2008c03d000a00441e487bf1ef50046008802d007a00141a2809704da1ca2008c0051ea644bc1af8ea30672013c0088345010e075c10640118022173c1368f44809f025c1a2402d807a16e485d8fc106120bba002c005009e07cc001802d00fe0c5a027c003009e16cc080404f809e000c0168807005a022402e802a805b01e40ee807900aa00b400289c1094d00b60018079000a) (ReplayFast.packedGroup 6 0xac00285c3022e08e401581750576094477f826701a900e602c8079000a00e40638d73011900e60428038811b09ec21a408580f202348518084811b01e42af844f196235ca042c079161635ca02cc079214601640ba8005128a08540708229042a08da02cc07900b2021419f911c810b00142af817508ba113c568843500db0af415d40599ae600e61238434801b1a4c0068201002a4472001c66d1ba60802000c00300021584355803880030014001805903260002013c08f0109000602c806d004e068c0018001011a08841f580ab1fde105a046c3590016000c02c85591c9203fc046813f248502360138003014e14542ef83010d561a2c3da8d7901422e1c04685848143068c00083fd1e1a109a046c0270602066c046409f854a0abc015408d8346000401380030d560d0428a85df1a45016602c8117000602340c78003011a009c04f81831afa061402c82190dd2028204fc08d252e000a02cc027001601d4046809f0306016204fc00b011a000c28f911d0752009c3068482811b068c0368001011a088432d8027097600040d1808d0696144c001823900ea1aac1a0878f07fa02c424d8175098221847f68b6d01c6027a058c7fb01fd02360368003011a1aac05c92391e1902361ac807f8016178c0a28c5a80db009c7c880030c2601fc046849700da02c4013918d087a068c000855903323e343b0800b06961d0c12c826c816301fc013918d0a4603342a981a30006000429d85590d560d047d681a1016102360018613011902ae09f84b518b101b60018613011a04fc036408d95c6000a03fc00300020234309819300fe12dc09f8ae280ff009c0d1808d0002000c0c9849b032a072c03f8ac8811b3e44013405982a62da202bc27b026d009e001805703f2009c02c806d8d5602d40d1800107fa0ca40b2863480b3000c02b81f90346000401383fd00da154c04085dd0a3e156424b84170d56392431a80ff0c5619841bf80590a6e3c2202cc3ab0d2e1824221875d06b21dec02c402780061aac046800300ae02041e8806d0856177428f84970346000401385a507c6392407f87751cb61d42013c627004d02360018057010201b41038753015603fa036c00300ae020410381f9000212dc00180010d5602fa02bc0d3000635f400080050ab21aac1059243010e15c407f85dd0a1e030c046814f00ae03c403683f70f1e12dc20b816f0ee1030e0018559010e17746be80ff2486034c06180010a6a198434b80c1034600043048e470f6e372c3a590c1093619340e590d881a7000c6be800502ea09d4070820b02620afa05fd12909a502de2b8853f01ba123c28486a0816314e429d83850dbe1b843628de50e961f0434d81b70891028600185250aaa06f47c980a1022e002c0a985e10e6d02ae33c9297032242ac0c281bc810b021400f40a1a4f216e42538137057e022613e90dc80e715c462c84bb0c25000e000807301120d9c83080028113000403984e502f206e41c48633117a06a404e833b1e2101ce0bc800503720e24319827b041206a42a18073117a0274788835b0c0e0f4a039c179000634843c48d571d7a04cc0008089044500de29f8696801b1a4c17a4003806e000400183e5001a0fd201bc001006e13941f681791c920644039866f0c5e0e241428aec80e706442ae8529154201e434b8ded030206f40c681ab03e601be0d380be80b33b540054051879e078a001c00500060144005800f041615346864051800a000c0d68e330f12372c006805102de302c0ec8155031501460018037801a03fa001c0030053068c30b402385023162001c0050006045c1b140038002000c036878507da06540e5800f188e002c01180970a4200a460581b31ab21b942a98d65091203840ee820302ea125c1fd8c5d0c923ba2014c00f0002311c01183050e3a1c1c005816b02da0d9c10882191851008e0d68c470002000c036878507da06540e5802318b20284093812d00b2079c5dc86f9006e42546e5811b0ab6076406381111e4d008e0d681e5001e002c6238001000601b43c283ed00462ee4066811f09122fb42ad80590052086c10c811b022a031c09d84f11f160462014c00f18521ba40fd8c568047125c0d6800f00160004001806d0396030408983fb0046077c3758d791eea415407880aa804700dc0008553091204ec08d81790c6e2e72001c195039600040018b690162002c08b8c47004602540398123065a0ccc09481e718fa1be46e590d903be07641f6854702c6031c2784023800600045b480b10016045c0ca802300ae036407085530911008e5b481950002000c058802300de002c08b8c47060a1c6c36881cb092e00a406080e1027a12242a981df0dd635e482a80ab21c100a60018bb9029203c408681e707f61bf41e88769093211f421780d28047000c000800b022e311c182871d0d962da40e580b70912154c06c849701f60fec215802917723b7401181e700a245da014c4970aa6030409e81df17da1bc4666875f00522ec206cc1cb00ae415c0a840b781fa093a058c00f00e2082a055c37703ca05dc31b85668143000405084b5091102860d68b5b092e196401b8001014212a41fd40a1850610c4413811a813702f40094095853e311a046c20b021a053a02dc13708d20ada019c00b001f311c019800f048230e2019c03300b6))) (q (q (ReplayFast.packedGroup 6 0xdc3028037000e007400a802300c60b6c023803d219e362c0e684690c49011e00a806305b6001c0fe804701623f9a023c007002a0afc02a82b6804700dc00380150016011c011805b05b602c40164023802a011c003802300aa0132011c2b705d6010c0114055855a0b6c0164047802a034c00a804704f6016a023c03d000e00740de9095012e02241754037800e005401d803705aa016c0088015000e00ec01b82e1000e090a01dc043007a0adc16b802c806f001c00a800b006e00ec156825d039900ee031805b05da008e05690dd021a35f40114037802a001c15b82d704b600b200ec5b10b56073200cc31b0351001e00380190689002662d80bd18b9001e003801900fe020402e812101d6045406580150d56011c0e3835d252e00742da86930ce246a46c5803b0402002413f805500f90076003801500fe032c08a805d0032002c35580eb0bbe011c0e3835d252e448c2ac80810602125c0328071006e07c4063820105920b2c304801d1dd602ac1bc85150d7100de00a807f022a048400c803680e3010c1d340478386356c1ae913723c240f200cc00700fe020409f805d0242045400a8117019e07f42ac80c700864374057843a800f09ec0038015008e006408b8137056e16c402190bb04d9006600c800a80c704dc1e682b6803301fc0908115002a0064228404788b611741004019800e01fc102804705960b34164801901d607d40e88543021e12541064019808e005403f81150242001c16482cd0032018c047809100e22dba047cb6300e301c4029808f15fe020a048c24b16d1018e7e98124808f005403f811502420c3200cc07f002a003c08a8121008e114416682c105920db40ad80190672061a00cc8230249001e00c807f022a048400a8007006f114400540198416001c00580150491001e03f80fd0242045406580150272228c13980070b6a356c01b8d8b09d6018c33c835f047a3f6c00c40638d26001e03f8115002a048409c8273000e00de02180c6800f005403f8115024204e413988a3006e052406b87d9002a03240038349027201fc08a812104e6228c065832502ba1744067807d0b62030a01bcc7d018d001e064807f022a048400a813904e6011c01b8c7d00c60adc15f80f502fa001a01bc07f022a0054090813901920ce41ac8273114603ec07e814901ae17f40238037019a05640f6801f04660242066c5450d2a030a064c07f022a0054090813904e603ac04c80c7019206ea061c0c3026d032604c90331b4219740e140c78c7a0ada03fc5dd018e01fc7af8c5a818f00f406380c90415031e01e8043018e00543748149043e0434870403b802a1ba401d40c7802a0334374801101aa00ec15f813700f6094c06340d5802a033437485b1037a010c069c27b056d033624b83a90416045c00585e100ea02d46b287bd1e2d03262ee81170016051439b403b857e04dc021803a818f07f4061c2d911b902fe0a28b9280ff01fc00a81170dd1026e074809a817b18ec62f40b1825e038200ac0b100060052058c0b1002900ce10c8032816b0fe427c83fe81630d0c03c4031859e0aea000c001006102a600080a88157000414540a180020ec204fc00108c90266000862081270004235408f800225f2046c0010779021600083b8810700041cf406d80020e52035c001147d0186000838e80b300041b7403980020d5201bcf4b02f1008630985250299000e0018175000a008408b804903ae06c401b803902ea000c0108049000a045c0eb8721041e00aa024c005013d008603c800302ea01240228021032d0126024817500060112024c175006a000c13482710056013416f812e806b000c0ba800501c2091413a803704160aec15f8035009200b416f8b7b039900e60cb8145022100d66d382be804300d41b24003848e000a00bc0f30a520532001c07906ba00ac2db8003004205d441f849f002e1aac2608b810c72023418888dc802f00ac01085b70006001410d814d00b20c4401c817506da3bfc00b4059810a157c0ba847508620852001c02b0006140c282805904d2101a02cc00300f219bc015803906a600ac130852502ea0db400bc58d11b9000e0158175000a000c6f6845d00d9000e0ba855f000600840158005002e16dc2e18059011a036c22e84f10fc2069c035806120722e02035c0170fc205d42af8003005608c42e14061800201840158059000a005c01081750abe000c2e1808d01b6117427887e10106069c042866100d603241f080930132188c2ee8fa90d0e1d9c3d387bd0b3a3594181848108d501860158059000a005c0ba855f0006170c04680db08ba13c43f080610abe00ac00b81750006170c04683110cde023c04986830d460262047c1750b9a2372046c175000a045c15d4059805605d42af80030b86021402c84f108ba098415d408582ea00140708139057501660ba82f5004200ac1888001188e3e44181839e804300e402e8021018e04446f6866f005616dc2af822b02ea000c0bc8059018e04446f6802b0abe08ac1a38175000a005c0ce817b010a024c04c84330d4611d4037848c810b02f407481e280b3005c0c38e7106da055c3e4853104c601f2010c079000203f4015849702ea001421e866100b20084071804904360aec005819705e6484c2ef87bd07021ea43cd86550be602a41d68cc280b3) (ReplayFast.packedGroup 6 0x14fc043814f000e00ac30b800500f6035c0118e2103d2007c0088644805f009411b402b804200b4015401b8006065400283791c8e1ed46bc8e611e360d340e4801a805709e462c81e50079009600c800280131f540104007804212c462c400380120084017808d0962152c002851b0ad21e2c3bd8e970016001c00186610d0a3d9c2eb802a80070084003808d0006146c258854b0ad21e2c3bd8e9700161a5c2ae871122aa0d6404c400780420234001851b0962152c2b4878b0ef63a5c0058e230f121d2c3c380050066024c030805901063c746938a8b1f0217642ed8661004a1a5c2ae871102e6198c26f8167013213d40f58bb104320f5c30580c1057e1dfc0628138800700cc001806d000e1a540184033800e000c01f40078012001c017c507000601b40178e0b012500be04683cf0a0e0084001806d0faa1e1c76680411f4d00b62568c58800f0024003402784f60e241b8400980061aac036400780420234258854b007215a474c87870f16002c0028e610ef6388c00480270056020c5728d271f023c7462c8163004a198400389490e2200b41c98098805b067c10c85af063a0d3c11f8c08805703cc0ce8012804f0084258888280130084255808c800700b470c8699005600240168e19005600cc2ae800518b2001c62988cf030209ec0178027000500ae015803c806700b438885151c3200e4777877b22aa3a5c32d8098805b00b4041402f805a020c29680870ae244a40fc80928027004c00381e2805b00b4017802b804212d425680350c260434015402f805a068c01c80050a4631647ca84ff000e1ed436f83cf240e3c747c086130bae089a016c02103461a6404684b1001100ae09f85710a7e0892011c0dd0046150c0fc8c49016d008e0fc80dd131e02da010c02b034600840218019006600b401786ab1bae008a016c5592486021c35581f9004644a40164043a4620082020c6231b9d00fe1c6806c803b082c02b40198086002c00c80410ab200742ef830305fa1ce439d877b0f52484c8be8654804f346401f40198032002c2ef8c5a80330d140208377000a475c35581450c2617d413d81a902fe0f640ea806f004e3fc400c83af1b6242fc6ca800105d2172415982b10386012a022c7f11d11010614a80408087001408b8303188d010618181a30c2e067c1bc92211bf601ac0e483890351003618e85af0131000e001800c807f000c86e403d800600fa01dc003050100de0018628806b000c05040338006179a018c0031d9100be001864c805b000c084402b80060212011c0030b0900860018374803b000c25a8497097a12ec05380850bce0c0c039853f01f205c4112401b863a022a008c5430021003e1e8851f09fd0026036803907160232001c1750012000c02481d7000a007410082c70001000e0ba8009008a006c0018005001e171403c826507a5003e0048175009900260048049000a0024007800b08c617a40014009804200242d4807880130014010854900460afc10082c70011008e0108005000e152410e800b0b5a0104151843d18ae2ee462e8c43005e02a2010c021000a001c00d8175000601e42a086710f9205e4223835b004600b41618343005500b615f88dd029208648e14023800605d400d81f702061fac0184021805a008c0028021022e0252016c05d001617840108075017e008e0ba805d0046470c068800a8047001405180028043001401a817501c2082c01982be803b005405240178c26050a008c3e1020e123a000c0110002005c1058117003a064c07883a9001612ec09a86d900ea17843aa80b4800300440008007004235f40a340218022005c00e82c50046000408b820b000e0054010800b014e00b41099095040235f4934402d9afa4562010c0110c26001c03b8f308023005c1058007002212ec25a84a9097a179c0b482768023001c00b801d058a0b3c0bc80210046045c00a80110015008600385b1004100463548681005617ac0088212803b001c62c801d002e082c00384bb095212f41178276803b007400b820b0976001c11784bb0326029a011c01705820b241028001004608d418d83708047005c003820b003a12ec08b90e700d24a0400985030c26373c0bc40218b56320a00ec00718b1000600b81170416001c00a8043007a000416582c1040200845b6801d0015008625d810f045e029a00ecdaf0bbe301c08e8be8800300f40218017022e082c1798007002a00742eb80210016008c5b680750282000401682010c1219547d787a6805b007400b81170b5600842f585c705860492011c4bb096a12f408785e68043001c2ac801d002e045c0a280ef0ae1007600b81170416001c00a800b007a084c25d84b5097a043c05380770026184c2f34017800e00540118037002e00f401d8740802f001c01b81cd0046005400b80210ba600744ce80c6803b001c01b801c8043001c00a8741003b07340ba8010802f001c01b80230472007400a80cf00421d040168345002e06fc286825701da017c0de810d0e9900b600e835d068a07042d1807d03c232440ed90948043001c01b81cd004608e4010850724f6439c4ce802c804300540038023006e0074067820500fa08e4023802100cd011e0e6801d024a0b5403182b70cde42ec7f984e900cd00de0118239000e00740a290eb0046005406f823a8047)) (q (ReplayFast.packedGroup 5 0x1c0068019003e194c015803d0096002c04b809b0416086406780550c72011c00083cf002d007e020800e803b148c007401b8d56001a00cc00d000e00940404013801a184c003400d8022068c007800d0bba3c743da877b0fae194c00f877c8023009402d8006801b068c003800f0d56006c2d240098ab2001e0bc802507120044019800b000e0024092800d006a31e46b885d7012e004a006c005001e0024092867f0d0208dc0f4809d0332006423985d7001a3c72004c0070012177400e85dd008900260038009008a007600780050a46066400c868b001b1ed4730834d063a07fa004c00f003a001400880330016025c11b85d70012066400c800d1a4e1ed47308351045a074c0fe400d801e00140048019004609dc01e8199002200cc0058237012e175c45186490cc200340108731069a0d4418e822d08ee08740fe4021801e36cc545400d8cc200640038163001a027c396803909be1d2c0164019806200a2004c00f002200cc0058237012e175c45186a30a4600243c5877b0d12007433080110c9231740b08aeb06bd004600c80108027001428185070025006600487930e7e0062008c1a300410036007801d000a058c3308199069a0cbc0064003801e007400281990022000c0268735036a058c3308e6102560262010c00f0c2e0124018871e800f125c003803a803b06b4007c01d001e068c029401d801e007435581a3004a00742ac924303f2021c2d291290ca5007670c86171ae2386430b8037004a03cc0d780250046194c01a85690f0e1e24766874b00ae1694002803d006a082c13d8027071206e4010815f003a03c4082803f074a188c10d80f6803b001400a838904f60074173862304aa01440214057806a15a43c38de500ad008e07d8006801f003c02c80050062067c01381b903920c74827401d800a09ec1c482ec801f009400e852d00b6003a00ec00500ba008c35580250ab22b8c0fc800f0bba147c02f86350166007c105801d033e1a2c78487b50f6e09ec29d85330a6e35e473087790e9600840f7834d079e086c078831d0c9e200200ec005004a147c011800b00663bac3048697003a0d0c1ae405f87a2147c0cf874e801f017435580b9001e02ea02ec02504dd016e0fc800680073afc00140598312000a02bc1cf000501561bd8002809b4844001404ba452000a010c61b004101264548002808f1ff401040439f4e0082020cdd7000500fe8388020807b10ac01040398a9e008201ac54b004100ce17f800280630de4001402d88860082015c49d0041008e2568020803f0df400140198732000a008c3970005001e0018019004200b40868237044a) (q (ReplayFast.packedGroup 3 0x72000c00b003600240008005000e19f2001c661001100060018000801700540004009800e0022000c01f0001001e2c38000800b15dc000c0110002008c00285d7079e003a002c0190016003400b800680030014000400980260024010804e8047003400580190349007e002802f019d000e00180050431003e45b800e803b4074007401ba23a001a008c0130036004431c401380060064005800d0026026a005c003001a009404b4003801600cc00f801d0005007e018801f0036068c2d24021803e006c15c401f8022068c004800f0026007c010809913f61ae43298055034241aa010c0250026068c008801b000a) (ReplayFast.packedGroup 0 0x81630006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29291 : (runProg 6 (evenMask 217) (s29291,get4 s29291 0) p29291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h64 h78 h80 h87 h91 h93 h94 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u92 := (R (R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80) u94 94)
  have u128 := (R (R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80) u94 94)
  have good : Claims4 f s29291 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4083,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5095 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1864,(R (R Z7139 u30 30) u94 94),Z1864,Z1864⟩,(R u113 Z2719 113)⟩,⟨⟨Z174,Z4292,Z174,Z174⟩,⟨(R u93 Z1076 93),Z5280,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2021 u47 47),Z7408,(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u107 Z3042 107)⟩,⟨⟨Z330,Z4743,Z330,Z330⟩,⟨(R u56 Z1220 56),Z5620,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u107 Z2228 107),(R (R Z7788 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3467⟩,⟨⟨Z500,Z4921,Z500,Z500⟩,⟨(R u93 (R u87 Z1600 87) 93),Z6794,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,(R u113 Z2512 113),Z3733⟩⟩,⟨⟨⟨Z35,(R Z4149 u78 78),Z35,Z35⟩,⟨Z926,(R Z5156 u78 78),Z926,Z926⟩,⟨Z1886,(R (R Z7261 u30 30) u94 94),Z1886,Z1886⟩,(R Z2783 u120 120)⟩,⟨⟨Z191,Z4465,Z191,Z191⟩,⟨(R Z1121 u30 30),Z5326,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2054,Z7507,Z2054,Z2054⟩,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z357,Z4771,Z357,Z357⟩,⟨(R u93 Z1286 93),Z5763,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u43 Z2251 43),Z3559⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4958,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6889,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2530 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4168 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,Z5193,Z995,Z995⟩,⟨Z1962,(R (R Z7320 u16 16) u80 80),Z1962,Z1962⟩,(R u56 Z2846 56)⟩,⟨⟨Z247,Z4569,Z247,Z247⟩,⟨(R u87 Z1175 87),Z5397,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2077,(R (R Z7603 u30 30) u94 94),Z2077,Z2077⟩,Z3328⟩,⟨⟨Z391,Z4807,Z391,Z391⟩,⟨(R u92 Z1347 92),Z5818,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u109 Z2317 109),Z3620⟩,⟨⟨(R u92 Z605 92),Z5023,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1775,(R (R Z6927 u16 16) u80 80),Z1775,Z1775⟩,(R u49 Z2588 49),Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4230,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1026 92),Z5237,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1984,(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),Z1984,Z1984⟩,Z2946⟩,⟨⟨Z289,Z4656,Z289,Z289⟩,⟨(R u87 Z1191 87),Z5475,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2176 u41 41),Z7678,(R Z2176 u41 41),(R Z2176 u41 41)⟩,Z3433⟩,⟨⟨(R Z455 u105 105),Z4882,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R (R u92 (R Z1463 u91 91) 92) u124 124),(R (R Z6755 u30 30) u94 94),(R (R u92 (R Z1463 u91 91) 92) u124 124),(R (R u92 (R Z1463 u91 91) 92) u124 124)⟩,Z2435,Z3677⟩,⟨⟨(R Z696 u30 30),(R Z5066 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1828 107),(R (R Z7004 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2647 56),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4100,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1873,(R (R Z7173 u16 16) u80 80),Z1873,Z1873⟩,Z2734⟩,⟨⟨Z178,Z4331,Z178,Z178⟩,⟨Z1096,Z5287,Z1096,Z1096⟩,⟨Z2032,(R (R Z7435 u30 30) u94 94),Z2032,Z2032⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u87 Z334 87),(R Z4751 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1229 87),Z5633,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2239 107),Z7812,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3495⟩,⟨⟨(R Z507 u78 78),Z4928,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R (R Z6809 u30 30) u94 94),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,(R u113 Z2516 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4153 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,(R Z5160 u78 78),Z933,Z933⟩,⟨Z1890,(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),Z1890,Z1890⟩,Z2801⟩,⟨⟨(R u1 Z200 1),Z4555,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,Z5351,Z1127,Z1127⟩,⟨(R u56 Z2059 56),(R (R Z7535 u30 30) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z365,Z4777,Z365,Z365⟩,⟨Z1307,Z5773,Z1307,Z1307⟩,(R u107 Z2272 107),Z3570⟩,⟨⟨(R u107 Z551 107),Z4965,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,Z6902,Z1731,Z1731⟩,(R u113 Z2550 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4188 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,Z5200,Z1002,Z1002⟩,⟨Z1967,(R (R Z7335 u16 16) u80 80),Z1967,Z1967⟩,(R u56 Z2853 56)⟩,⟨⟨Z258,Z4586,Z258,Z258⟩,⟨(R u87 Z1179 87),Z5433,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2084,(R (R Z7654 u30 30) u94 94),Z2084,Z2084⟩,Z3352⟩,⟨⟨(R Z400 u80 80),Z4829,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1358 u94 94),Z5838,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 Z2330 45),Z3637⟩,⟨⟨Z618,Z5031,Z618,Z618⟩,⟨Z1780,Z6939,Z1780,Z1780⟩,(R u113 Z2604 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4249,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1030 92),Z5241,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1988,(R (R Z7378 u16 16) u80 80),Z1988,Z1988⟩,(R u60 Z2961 60)⟩,⟨⟨Z296,Z4689,Z296,Z296⟩,⟨(R u87 Z1196 87),Z5487,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2196,(R (R Z7700 u30 30) u94 94),Z2196,Z2196⟩,Z3439⟩,⟨⟨Z466,Z4897,Z466,Z466⟩,⟨(R u93 Z1506 93),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3684⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5073 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1841,Z7022,Z1841,Z1841⟩,(R (R Z2675 u120 120) u124 124),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4122 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,(R Z5121 u78 78),Z904,Z904⟩,⟨Z1877,(R (R Z7193 u30 30) u94 94),Z1877,Z1877⟩,(R Z2759 u62 62)⟩,⟨⟨Z183,Z4429,Z183,Z183⟩,⟨Z1102,Z5297,Z1102,Z1102⟩,⟨(R Z2046 u111 111),(R (R Z7457 u30 30) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u87 Z342 87),(R Z4759 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1235 87),Z5646,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u43 Z2243 43),Z7837,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3501⟩,⟨⟨Z512,Z4932,Z512,Z512⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z6850 u30 30) u94 94),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u113 Z2520 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4158 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z968 87),(R Z5167 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1918 109),(R (R Z7304 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2830⟩,⟨⟨(R u65 Z226 65),Z4561,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1134,Z5376,Z1134,Z1134⟩,⟨(R u56 Z2063 56),Z7558,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R Z375 u16 16),Z4784,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1327,Z5789,Z1327,Z1327⟩,(R u45 Z2299 45),Z3578⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4986,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1756,(R (R Z6917 u16 16) u80 80),Z1756,Z1756⟩,(R u113 Z2554 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4204,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1017 92),Z5209,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1972,(R (R Z7340 u16 16) u80 80),Z1972,Z1972⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z267,Z4604,Z267,Z267⟩,⟨(R u87 Z1183 87),Z5464,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2093,(R (R Z7658 u30 30) u94 94),Z2093,Z2093⟩,Z3373⟩,⟨⟨(R Z404 u80 80),Z4860,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z6717,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,(R u45 Z2336 45),Z3652⟩,⟨⟨(R u109 Z659 109),Z5046,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1789 43),(R (R Z6962 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2616 113),Z3884⟩⟩,⟨⟨⟨Z158,Z4262,Z158,Z158⟩,⟨(R u92 Z1035 92),Z5269,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1992,(R (R Z7384 u16 16) u80 80),Z1992,Z1992⟩,(R u126 Z2979 126)⟩,⟨⟨Z300,Z4708,Z300,Z300⟩,⟨(R u87 Z1200 87),Z5502,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2203 u105 105),(R (R Z7777 u30 30) u94 94),(R Z2203 u105 105),(R Z2203 u105 105)⟩,Z3455⟩,⟨⟨Z474,(R Z4908 u78 78),Z474,Z474⟩,⟨(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R Z6775 u16 16) u80 80),(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R (R u93 Z1516 93) u94 94) u125 125)⟩,(R (R Z2483 u80 80) u111 111),Z3708⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5080 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1853,(R (R Z7062 u16 16) u80 80),Z1853,Z1853⟩,(R (R Z2680 u120 120) u124 124),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4130 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z920,(R Z5149 u78 78),Z920,Z920⟩,⟨Z1882,(R (R Z7239 u30 30) u94 94),Z1882,Z1882⟩,(R u126 Z2777 126)⟩,⟨⟨Z187,Z4446,Z187,Z187⟩,⟨Z1111,Z5317,Z1111,Z1111⟩,⟨Z2050,Z7479,Z2050,Z2050⟩,Z3211⟩,⟨⟨Z348,(R Z4763 u78 78),Z348,Z348⟩,⟨Z1244,Z5756,Z1244,Z1244⟩,(R u43 Z2247 43),Z3528⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4943,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z6869,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2525 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4164 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z5177 u78 78),Z989,Z989⟩,⟨(R u109 Z1931 109),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2834 u120 120)⟩,⟨⟨(R u65 Z233 65),Z4565,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u94 94),Z5383,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2067,(R (R Z7599 u30 30) u94 94),Z2067,Z2067⟩,Z3323⟩,⟨⟨Z380,Z4803,Z380,Z380⟩,⟨(R u92 Z1336 92),Z5797,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u45 Z2310 45),Z3616⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5014,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1771,(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),Z1771,Z1771⟩,(R u113 Z2558 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4218,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1022,Z5215,Z1022,Z1022⟩,⟨Z1979,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),Z1979,Z1979⟩,(R u113 Z2921 113)⟩,⟨⟨Z277,Z4632,Z277,Z277⟩,⟨(R u87 Z1187 87),Z5468,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2100 u120 120),Z7664,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3394⟩,⟨⟨(R u65 Z437 65),Z4867,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1453 92),Z6726,(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u126 (R u109 Z2358 109) 126),Z3671⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5060 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1807,Z6978,Z1807,Z1807⟩,(R u60 (R u56 Z2633 56) 60),(R Z3980 u78 78)⟩⟩,⟨⟨⟨Z164,Z4282,Z164,Z164⟩,⟨(R Z1067 u29 29),Z5276,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2006,Z7399,Z2006,Z2006⟩,(R u126 Z2991 126)⟩,⟨⟨Z315,Z4736,Z315,Z315⟩,⟨(R u56 Z1216 56),Z5611,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u43 Z2212 43),(R (R Z7783 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3462⟩,⟨⟨Z488,(R Z4914 u78 78),Z488,Z488⟩,⟨(R u27 Z1578 27),(R (R Z6784 u30 30) u94 94),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2508 113),Z3716⟩,⟨⟨(R Z776 u111 111),(R Z5087 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1860,(R (R Z7098 u30 30) u94 94),Z1860,Z1860⟩,(R u49 Z2694 49),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5096 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,(R (R Z7140 u30 30) u94 94),Z1866,Z1866⟩,(R u113 Z2720 113)⟩,⟨⟨Z175,Z4294,Z175,Z175⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5284,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R Z2022 u47 47),(R (R Z7414 u30 30) u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z331,Z4744,Z331,Z331⟩,⟨(R u56 Z1221 56),Z5624,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u107 Z2229 107),(R (R Z7791 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3488⟩,⟨⟨Z501,Z4922,Z501,Z501⟩,⟨(R u93 Z1601 93),(R (R Z6797 u30 30) u94 94),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u113 Z2513 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4150 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,(R Z5157 u78 78),Z930,Z930⟩,⟨Z1887,(R (R Z7262 u30 30) u94 94),Z1887,Z1887⟩,Z2787⟩,⟨⟨Z192,Z4467,Z192,Z192⟩,⟨Z1122,Z5342,Z1122,Z1122⟩,⟨(R u56 Z2055 56),(R (R Z7532 u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u128 Z3242 128)⟩,⟨⟨Z359,Z4774,Z359,Z359⟩,⟨(R u93 Z1287 93),Z5767,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u60 (R u43 Z2252 43) 60),Z3560⟩,⟨⟨(R u107 Z542 107),Z4959,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6892 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2531 49),Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4170 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,Z5195,Z996,Z996⟩,⟨Z1964,(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),Z1964,Z1964⟩,(R u56 Z2847 56)⟩,⟨⟨Z249,Z4570,Z249,Z249⟩,⟨(R u87 Z1176 87),Z5403,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2079,Z7613,Z2079,Z2079⟩,Z3337⟩,⟨⟨Z392,Z4808,Z392,Z392⟩,⟨(R u92 Z1348 92),Z5823,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u109 Z2326 109),Z3632⟩,⟨⟨(R u92 Z607 92),Z5024,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1777,(R (R Z6929 u16 16) u80 80),Z1777,Z1777⟩,(R u49 Z2591 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4232,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,Z5238,Z1027,Z1027⟩,⟨Z1985,(R (R Z7371 u16 16) u80 80),Z1985,Z1985⟩,(R u60 Z2949 60)⟩,⟨⟨Z292,Z4672,Z292,Z292⟩,⟨(R u87 Z1192 87),Z5480,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2177 u41 41),Z7679,(R Z2177 u41 41),(R Z2177 u41 41)⟩,Z3434⟩,⟨⟨Z459,Z4883,Z459,Z459⟩,⟨(R (R u92 (R Z1464 u91 91) 92) u124 124),(R (R Z6764 u16 16) u80 80),(R (R u92 (R Z1464 u91 91) 92) u124 124),(R (R u92 (R Z1464 u91 91) 92) u124 124)⟩,(R (R Z2456 u47 47) u64 64),Z3680⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5067 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1830 107),(R (R Z7005 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u60 Z2648 60),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R Z5118 u78 78),Z883,Z883⟩,⟨Z1874,(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),Z1874,Z1874⟩,(R u56 Z2737 56)⟩,⟨⟨Z179,Z4348,Z179,Z179⟩,⟨Z1098,Z5291,Z1098,Z1098⟩,⟨Z2038,(R (R Z7454 u30 30) u94 94),Z2038,Z2038⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z335,(R Z4753 u78 78),Z335,Z335⟩,⟨(R u87 Z1230 87),Z5637,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2240 107),Z7818,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3496⟩,⟨⟨(R Z508 u78 78),Z4929,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1614 93),(R (R Z6820 u30 30) u94 94),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2517 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4154 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R Z5164 u78 78),Z934,Z934⟩,⟨(R u45 Z1892 45),(R (R Z7300 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2813 u23 23)⟩,⟨⟨(R u1 Z206 1),Z4556,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1128,Z5373,Z1128,Z1128⟩,⟨Z2060,(R (R Z7536 u30 30) u94 94),Z2060,Z2060⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z366,Z4778,Z366,Z366⟩,⟨Z1315,Z5774,Z1315,Z1315⟩,(R u107 Z2273 107),Z3572⟩,⟨⟨(R u107 Z556 107),Z4981,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1742,(R (R Z6908 u30 30) u94 94),Z1742,Z1742⟩,(R u113 Z2551 113),Z3830⟩⟩,⟨⟨⟨Z87,Z4192,Z87,Z87⟩,⟨Z1005,Z5202,Z1005,Z1005⟩,⟨Z1968,(R (R Z7337 u16 16) u80 80),Z1968,Z1968⟩,(R u56 Z2856 56)⟩,⟨⟨Z261,Z4588,Z261,Z261⟩,⟨(R u87 Z1180 87),Z5437,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2086,(R (R Z7655 u30 30) u94 94),Z2086,Z2086⟩,Z3353⟩,⟨⟨(R Z401 u80 80),Z4833,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),Z5856,(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,(R u45 Z2331 45),Z3641⟩,⟨⟨(R u45 Z622 45),Z5035,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1781,Z6947,Z1781,Z1781⟩,(R u113 Z2605 113),Z3881⟩⟩,⟨⟨⟨Z139,Z4252,Z139,Z139⟩,⟨Z1031,Z5242,Z1031,Z1031⟩,⟨Z1989,(R (R Z7379 u16 16) u80 80),Z1989,Z1989⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z297 u78 78),Z4691,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1197 87),Z5493,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2198,(R (R Z7703 u30 30) u94 94),Z2198,Z2198⟩,Z3451⟩,⟨⟨Z470,(R Z4904 u78 78),Z470,Z470⟩,⟨(R u93 Z1509 93),(R (R Z6771 u16 16) u80 80),(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3686⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5075 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1847,(R (R Z7056 u16 16) u80 80),Z1847,Z1847⟩,(R (R Z2676 u120 120) u124 124),(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4124 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R Z5122 u78 78),Z906,Z906⟩,⟨Z1878,Z7195,Z1878,Z1878⟩,(R u126 Z2768 126)⟩,⟨⟨Z184,Z4430,Z184,Z184⟩,⟨Z1105,Z5298,Z1105,Z1105⟩,⟨(R Z2047 u111 111),(R (R Z7458 u30 30) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R u87 Z343 87),(R Z4760 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1238,Z5753,Z1238,Z1238⟩,⟨(R u43 Z2244 43),Z7843,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3505⟩,⟨⟨(R u43 Z516 43),Z4936,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z6851 u30 30) u94 94),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2521 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4160 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,(R Z5171 u78 78),Z972,Z972⟩,⟨(R u109 Z1924 109),(R (R Z7305 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z227 65),Z4562,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,Z5377,Z1137,Z1137⟩,⟨Z2064,(R (R Z7569 u30 30) u94 94),Z2064,Z2064⟩,Z3317⟩,⟨⟨(R Z377 u16 16),Z4789,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1328 u28 28) u30 30),Z5790,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,(R u45 Z2300 45),Z3613⟩,⟨⟨(R Z587 u16 16),Z4990,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1768,(R (R Z6918 u16 16) u80 80),Z1768,Z1768⟩,(R u113 Z2555 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4214,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1018,Z5212,Z1018,Z1018⟩,⟨Z1973,(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),Z1973,Z1973⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z270,Z4620,Z270,Z270⟩,⟨(R u87 Z1184 87),Z5465,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2096 u120 120),Z7661,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3384⟩,⟨⟨(R Z405 u80 80),Z4861,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R u27 Z1386 27) u59 59),Z6719,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,(R u45 Z2338 45),Z3653⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5050,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u43 Z1792 43),(R (R Z6973 u30 30) u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2617 113),Z3885⟩⟩,⟨⟨⟨Z159,Z4273,Z159,Z159⟩,⟨Z1038,Z5270,Z1038,Z1038⟩,⟨Z1993,(R (R Z7388 u16 16) u80 80),Z1993,Z1993⟩,Z2982⟩,⟨⟨Z302,(R Z4733 u78 78),Z302,Z302⟩,⟨Z1201,Z5608,Z1201,Z1201⟩,⟨(R Z2204 u105 105),(R (R Z7778 u30 30) u94 94),(R Z2204 u105 105),(R Z2204 u105 105)⟩,Z3456⟩,⟨⟨Z475,(R Z4911 u78 78),Z475,Z475⟩,⟨(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R Z6776 u16 16) u80 80),(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R (R u93 Z1517 93) u94 94) u125 125)⟩,(R u49 Z2505 49),Z3710⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5081 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1856,(R (R Z7065 u16 16) u80 80),Z1856,Z1856⟩,(R u49 Z2682 49),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4132 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,(R Z5150 u78 78),Z921,Z921⟩,⟨Z1883,(R (R Z7258 u30 30) u94 94),Z1883,Z1883⟩,(R u126 Z2778 126)⟩,⟨⟨Z188,Z4448,Z188,Z188⟩,⟨Z1114,Z5318,Z1114,Z1114⟩,⟨Z2051,Z7480,Z2051,Z2051⟩,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z353,(R Z4767 u78 78),Z353,Z353⟩,⟨(R Z1253 u120 120),Z5760,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u60 (R u43 Z2248 43) 60),Z3546⟩,⟨⟨(R u43 Z525 43),Z4951,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u128 (R u92 Z1658 92) 128),Z6874,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,(R u49 Z2526 49),Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4165 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R Z5178 u78 78),Z990,Z990⟩,⟨Z1939,(R (R Z7314 u16 16) u80 80),Z1939,Z1939⟩,(R u56 Z2841 56)⟩,⟨⟨(R u65 Z237 65),Z4566,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1145 u94 94),Z5385,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u56 Z2068 56),(R (R Z7600 u30 30) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3324⟩,⟨⟨Z382,Z4804,Z382,Z382⟩,⟨(R u92 Z1337 92),Z5802,(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u45 Z2311 45),Z3617⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5015,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1772,(R (R Z6924 u16 16) u80 80),Z1772,Z1772⟩,(R u49 Z2576 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4219,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1023 92),Z5216,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1981,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z1981,Z1981⟩,(R u113 Z2928 113)⟩,⟨⟨Z283,Z4646,Z283,Z283⟩,⟨(R u87 Z1188 87),Z5472,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2101 u120 120),Z7673,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3395⟩,⟨⟨(R u65 Z440 65),Z4868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1456 92),(R (R Z6732 u16 16) u80 80),(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u109 Z2360 109),Z3672⟩,⟨⟨(R Z693 u16 16),(R Z5063 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z6983 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u60 (R u56 Z2639 56) 60),Z3982⟩⟩,⟨⟨⟨Z165,Z4284,Z165,Z165⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5277,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R Z2017 u47 47),(R (R Z7402 u30 30) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2992⟩,⟨⟨(R Z323 u23 23),Z4738,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u56 Z1217 56),Z5612,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u43 Z2214 43),(R (R Z7784 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3463⟩,⟨⟨Z489,(R Z4915 u78 78),Z489,Z489⟩,⟨(R u27 Z1579 27),Z6786,(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2509 113),Z3718⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5092 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1861,(R (R Z7109 u30 30) u94 94),Z1861,Z1861⟩,(R u113 Z2708 113),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4092,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5097 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,(R (R Z7141 u30 30) u94 94),Z1867,Z1867⟩,(R u113 Z2726 113)⟩,⟨⟨Z176,Z4312,Z176,Z176⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5285,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2023,(R (R Z7425 u30 30) u94 94),Z2023,Z2023⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u87 Z332 87),Z4746,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1222 u23 23),Z5627,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2230 107),Z7808,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3489⟩,⟨⟨Z505,Z4924,Z505,Z505⟩,⟨(R u87 Z1606 87),Z6801,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2514 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4151 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z931,(R Z5158 u78 78),Z931,Z931⟩,⟨Z1888,(R (R Z7263 u30 30) u94 94),Z1888,Z1888⟩,(R u56 Z2789 56)⟩,⟨⟨Z193,Z4553,Z193,Z193⟩,⟨Z1124,Z5343,Z1124,Z1124⟩,⟨(R u56 Z2057 56),(R (R Z7533 u30 30) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u128 Z3244 128)⟩,⟨⟨Z360,Z4775,Z360,Z360⟩,⟨Z1290,Z5768,Z1290,Z1290⟩,(R u107 Z2269 107),Z3563⟩,⟨⟨(R u107 Z545 107),Z4960,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6895,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2532 49),Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4172 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,Z5198,Z999,Z999⟩,⟨Z1965,(R (R Z7327 u16 16) u80 80),Z1965,Z1965⟩,(R u56 Z2850 56)⟩,⟨⟨Z251,Z4571,Z251,Z251⟩,⟨(R u87 Z1177 87),Z5407,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2080,(R (R Z7652 u30 30) u94 94),Z2080,Z2080⟩,Z3339⟩,⟨⟨Z395,Z4812,Z395,Z395⟩,⟨(R u92 Z1349 92),Z5827,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R (R (R u109 (R Z2328 u105 105) 109) u111 111) u125 125),Z3633⟩,⟨⟨(R u92 Z611 92),Z5028,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1778,(R (R Z6930 u16 16) u80 80),Z1778,Z1778⟩,(R u113 Z2602 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4234,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1028,Z5239,Z1028,Z1028⟩,⟨Z1986,(R (R Z7374 u16 16) u80 80),Z1986,Z1986⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z294 u78 78),Z4674,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1194 87),Z5481,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2178 u41 41),Z7682,(R Z2178 u41 41),(R Z2178 u41 41)⟩,Z3436⟩,⟨⟨Z460,Z4889,Z460,Z460⟩,⟨(R (R u92 Z1465 92) u124 124),(R (R Z6765 u16 16) u80 80),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,(R (R Z2457 u16 16) u47 47),Z3682⟩,⟨⟨Z724,(R Z5068 u78 78),Z724,Z724⟩,⟨Z1833,(R (R Z7006 u30 30) u94 94),Z1833,Z1833⟩,Z2664,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4104,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z894,(R Z5119 u78 78),Z894,Z894⟩,⟨Z1875,(R (R Z7180 u16 16) u80 80),Z1875,Z1875⟩,(R u56 Z2746 56)⟩,⟨⟨Z180,Z4352,Z180,Z180⟩,⟨Z1099,Z5292,Z1099,Z1099⟩,⟨(R Z2043 u111 111),(R (R Z7455 u30 30) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u87 Z336 87),(R Z4755 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1232 87),Z5638,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z7833,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3498⟩,⟨⟨(R Z510 u78 78),Z4930,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1618 87),Z6824,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2518 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4155 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,(R Z5165 u78 78),Z936,Z936⟩,⟨(R u45 Z1899 45),(R (R Z7301 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2827⟩,⟨⟨(R u65 Z221 65),Z4558,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1131,Z5374,Z1131,Z1131⟩,⟨(R u56 Z2061 56),Z7552,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨Z369,Z4779,Z369,Z369⟩,⟨Z1316,Z5778,Z1316,Z1316⟩,(R u107 Z2275 107),Z3574⟩,⟨⟨Z565,Z4982,Z565,Z565⟩,⟨Z1754,Z6910,Z1754,Z1754⟩,(R u113 Z2552 113),Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4196,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,Z5203,Z1008,Z1008⟩,⟨Z1969,(R (R Z7338 u16 16) u80 80),Z1969,Z1969⟩,(R u56 Z2859 56)⟩,⟨⟨Z262,Z4592,Z262,Z262⟩,⟨(R u87 Z1181 87),Z5438,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2088,(R (R Z7656 u30 30) u94 94),Z2088,Z2088⟩,Z3357⟩,⟨⟨Z402,Z4837,Z402,Z402⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z6713,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,(R u45 Z2333 45),Z3642⟩,⟨⟨(R u45 Z627 45),Z5036,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1782,(R (R Z6950 u30 30) u94 94),Z1782,Z1782⟩,(R u113 Z2612 113),Z3882⟩⟩,⟨⟨⟨Z141,Z4254,Z141,Z141⟩,⟨(R u92 Z1032 92),Z5246,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1990,(R (R Z7380 u16 16) u80 80),Z1990,Z1990⟩,(R Z2971 u62 62)⟩,⟨⟨(R Z298 u78 78),Z4692,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1198 87),Z5494,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2201,(R (R Z7771 u30 30) u94 94),Z2201,Z2201⟩,Z3452⟩,⟨⟨Z471,(R Z4905 u78 78),Z471,Z471⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R Z6773 u16 16) u80 80),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,(R u128 Z2475 128),Z3688⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5078 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1849,(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),Z1849,Z1849⟩,(R Z2677 u120 120),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4126 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,(R Z5126 u78 78),Z907,Z907⟩,⟨Z1879,(R (R Z7218 u30 30) u94 94),Z1879,Z1879⟩,(R u126 Z2769 126)⟩,⟨⟨Z185,Z4431,Z185,Z185⟩,⟨Z1107,Z5302,Z1107,Z1107⟩,⟨(R Z2048 u111 111),(R (R Z7459 u30 30) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R u87 Z345 87),(R Z4761 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1239,Z5754,Z1239,Z1239⟩,(R u60 (R u43 Z2245 43) 60),Z3517⟩,⟨⟨(R u43 Z519 43),Z4937,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6852 u30 30) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2522,Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4161 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z981 87),(R Z5172 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1925 109),(R (R Z7307 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u87 Z2832 87)⟩,⟨⟨(R u65 Z231 65),Z4563,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,Z5381,Z1140,Z1140⟩,⟨(R u56 Z2065 56),(R (R Z7579 u30 30) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3319⟩,⟨⟨(R Z378 u16 16),Z4790,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5791,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u45 Z2301 45),Z3614⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5012,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1769,(R (R Z6919 u16 16) u80 80),Z1769,Z1769⟩,(R u113 Z2556 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4216,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,Z5213,Z1019,Z1019⟩,⟨Z1975,(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),Z1975,Z1975⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z272,Z4624,Z272,Z272⟩,⟨(R u87 Z1185 87),Z5466,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2098 u120 120),Z7662,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3385⟩,⟨⟨(R u1 Z414 1),Z4862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1450 92),(R (R Z6722 u30 30) u94 94),(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u109 Z2356 109),Z3654⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5057 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u43 Z1801 43),Z6976,(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2626,Z3886⟩⟩,⟨⟨⟨Z160,Z4274,Z160,Z160⟩,⟨Z1042,Z5271,Z1042,Z1042⟩,⟨Z1994,(R (R Z7389 u16 16) u80 80),Z1994,Z1994⟩,(R u126 Z2989 126)⟩,⟨⟨Z305,Z4734,Z305,Z305⟩,⟨(R u56 Z1214 56),Z5609,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2205 u105 105),(R (R Z7779 u30 30) u94 94),(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z3458⟩,⟨⟨Z477,(R Z4912 u78 78),Z477,Z477⟩,⟨(R (R u93 Z1518 93) u125 125),Z6779,(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,(R u113 Z2506 113),Z3712⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5082 u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1858,(R (R Z7073 u30 30) u94 94),Z1858,Z1858⟩,(R u49 Z2686 49),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4137 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R Z5151 u78 78),Z922,Z922⟩,⟨Z1884,(R (R Z7259 u30 30) u94 94),Z1884,Z1884⟩,Z2779⟩,⟨⟨Z189,Z4450,Z189,Z189⟩,⟨(R Z1117 u30 30),Z5321,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u56 Z2052 56),(R (R Z7492 u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z354,Z4768,Z354,Z354⟩,⟨Z1254,Z5761,Z1254,Z1254⟩,(R u43 Z2249 43),Z3547⟩,⟨⟨(R u43 Z530 43),Z4956,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u128 (R u92 Z1669 92) 128),Z6875,(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,(R u49 Z2528 49),Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4166 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z5182 u78 78),Z992,Z992⟩,⟨Z1943,(R (R Z7315 u16 16) u80 80),Z1943,Z1943⟩,(R u56 Z2843 56)⟩,⟨⟨(R u65 Z239 65),Z4567,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1146 u94 94),Z5389,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u56 Z2069 56),(R (R Z7601 u30 30) u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3325⟩,⟨⟨Z383,Z4805,Z383,Z383⟩,⟨Z1342,Z5810,Z1342,Z1342⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3618⟩,⟨⟨(R u92 Z594 92),Z5016,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1773,(R (R Z6925 u16 16) u80 80),Z1773,Z1773⟩,(R u49 Z2578 49),Z3862⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4220,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1024 92),Z5217,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1982,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z1982,Z1982⟩,(R u113 Z2934 113)⟩,⟨⟨Z285,Z4648,Z285,Z285⟩,⟨(R u87 Z1189 87),Z5473,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2155,Z7674,Z2155,Z2155⟩,Z3399⟩,⟨⟨(R u65 Z446 65),Z4877,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u92 (R Z1461 u91 91) 92) u124 124),Z6736,(R (R u92 (R Z1461 u91 91) 92) u124 124),(R (R u92 (R Z1461 u91 91) 92) u124 124)⟩,(R u126 (R u109 Z2361 109) 126),Z3674⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5064 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R (R Z7002 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u60 (R u56 Z2645 56) 60),Z3984⟩⟩,⟨⟨⟨Z172,Z4286,Z172,Z172⟩,⟨(R u87 Z1071 87),Z5278,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2018 u47 47),Z7405,(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R Z2996 u124 124)⟩,⟨⟨Z328,Z4741,Z328,Z328⟩,⟨Z1218,Z5616,Z1218,Z1218⟩,⟨(R u43 Z2223 43),(R (R Z7785 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3464⟩,⟨⟨Z495,(R Z4916 u78 78),Z495,Z495⟩,⟨Z1582,Z6788,Z1582,Z1582⟩,(R u113 Z2510 113),Z3719⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5093 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,Z7112,Z1862,Z1862⟩,(R u113 Z2713 113),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5101 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1869,Z7158,Z1869,Z1869⟩,(R Z2731 u125 125)⟩,⟨⟨Z177,Z4329,Z177,Z177⟩,⟨Z1095,Z5286,Z1095,Z1095⟩,⟨Z2026,Z7429,Z2026,Z2026⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z333,Z4750,Z333,Z333⟩,⟨(R u87 Z1228 87),Z5631,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2238 107),Z7809,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3491⟩,⟨⟨(R Z506 u78 78),Z4927,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z6803,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R u113 Z2515 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4152 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z5159 u78 78),Z932,Z932⟩,⟨Z1889,(R (R Z7294 u16 16) u80 80),Z1889,Z1889⟩,(R u56 Z2795 56)⟩,⟨⟨(R u1 Z195 1),Z4554,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,Z5347,Z1125,Z1125⟩,⟨Z2058,(R (R Z7534 u30 30) u94 94),Z2058,Z2058⟩,(R u128 Z3246 128)⟩,⟨⟨Z363,Z4776,Z363,Z363⟩,⟨(R Z1304 u91 91),Z5769,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u107 Z2270 107),Z3564⟩,⟨⟨(R u107 Z547 107),Z4961,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6901 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2549 113),Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4186 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,Z5199,Z1001,Z1001⟩,⟨Z1966,(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),Z1966,Z1966⟩,(R u56 Z2852 56)⟩,⟨⟨Z256,Z4572,Z256,Z256⟩,⟨(R u87 Z1178 87),Z5411,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2082,(R (R Z7653 u30 30) u94 94),Z2082,Z2082⟩,Z3351⟩,⟨⟨Z398,Z4828,Z398,Z398⟩,⟨Z1353,Z5831,Z1353,Z1353⟩,Z2329,Z3635⟩,⟨⟨(R Z613 u80 80),Z5030,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1779,(R (R Z6937 u30 30) u94 94),Z1779,Z1779⟩,(R u113 Z2603 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4236,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1029 92),Z5240,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1987,(R (R Z7377 u16 16) u80 80),Z1987,Z1987⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z295 u78 78),Z4676,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1195 87),Z5482,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2195,(R (R Z7699 u30 30) u94 94),Z2195,Z2195⟩,Z3437⟩,⟨⟨Z463,Z4893,Z463,Z463⟩,⟨(R u93 Z1504 93),(R (R Z6767 u16 16) u80 80),(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3683⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5072 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1837,(R (R Z7007 u30 30) u94 94),Z1837,Z1837⟩,Z2670,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,(R Z5120 u78 78),Z896,Z896⟩,⟨Z1876,(R (R Z7182 u16 16) u80 80),Z1876,Z1876⟩,(R u56 Z2750 56)⟩,⟨⟨Z182,Z4368,Z182,Z182⟩,⟨Z1101,Z5293,Z1101,Z1101⟩,⟨(R Z2044 u111 111),(R (R Z7456 u30 30) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u87 Z340 87),(R Z4758 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1233 87),Z5642,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2242,Z7834,Z2242,Z2242⟩,Z3500⟩,⟨⟨(R Z511 u78 78),Z4931,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1625,(R (R Z6849 u30 30) u94 94),Z1625,Z1625⟩,(R u113 Z2519 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4156 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z959 u23 23),(R Z5166 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1905 45),(R (R Z7302 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z225 65),Z4560,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1133,Z5375,Z1133,Z1133⟩,⟨Z2062,Z7557,Z2062,Z2062⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z372,Z4783,Z372,Z372⟩,⟨Z1317,Z5782,Z1317,Z1317⟩,(R u107 Z2277 107),Z3575⟩,⟨⟨Z567,Z4985,Z567,Z567⟩,⟨Z1755,Z6911,Z1755,Z1755⟩,(R u113 Z2553 113),Z3843⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4202,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,Z5207,Z1016,Z1016⟩,⟨Z1970,(R (R Z7339 u16 16) u80 80),Z1970,Z1970⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z263,Z4596,Z263,Z263⟩,⟨(R u87 Z1182 87),Z5442,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2090,(R (R Z7657 u30 30) u94 94),Z2090,Z2090⟩,Z3372⟩,⟨⟨(R Z403 u80 80),Z4859,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R Z6715 u16 16) u80 80),(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,(R u45 Z2334 45),Z3649⟩,⟨⟨(R u109 Z657 109),Z5042,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1784,Z6954,Z1784,Z1784⟩,(R u113 Z2614 113),Z3883⟩⟩,⟨⟨⟨Z156,Z4256,Z156,Z156⟩,⟨(R u92 Z1033 92),Z5268,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1991,(R (R Z7383 u16 16) u80 80),Z1991,Z1991⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z299 u78 78),Z4706,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1199 87),Z5498,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2202 u105 105),(R (R Z7776 u30 30) u94 94),(R Z2202 u105 105),(R Z2202 u105 105)⟩,Z3454⟩,⟨⟨Z472,(R Z4906 u78 78),Z472,Z472⟩,⟨(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R Z6774 u16 16) u80 80),(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R (R u93 Z1515 93) u94 94) u125 125)⟩,(R u128 Z2478 128),Z3707⟩,⟨⟨(R Z750 u47 47),(R Z5079 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1850,(R (R Z7060 u16 16) u80 80),Z1850,Z1850⟩,(R (R Z2679 u120 120) u124 124),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4128 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,(R Z5148 u78 78),Z908,Z908⟩,⟨Z1880,(R (R Z7229 u30 30) u94 94),Z1880,Z1880⟩,Z2770⟩,⟨⟨Z186,Z4444,Z186,Z186⟩,⟨Z1108,Z5306,Z1108,Z1108⟩,⟨Z2049,Z7474,Z2049,Z2049⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R u87 Z346 87),(R Z4762 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1241,Z5755,Z1241,Z1241⟩,(R u43 Z2246 43),Z3521⟩,⟨⟨(R u43 Z521 43),Z4942,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6853 u30 30) u94 94),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2524 49),Z3771⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4162 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u91 91),(R Z5173 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 Z1930 109),(R (R Z7308 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z232 65),Z4564,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u94 94),Z5382,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u56 Z2066 56),(R (R Z7598 u30 30) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3322⟩,⟨⟨(R Z379 u16 16),Z4793,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u92 Z1335 92),Z5795,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u45 Z2309 45),Z3615⟩,⟨⟨(R Z589 u28 28),Z5013,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1770,(R (R Z6920 u16 16) u80 80),Z1770,Z1770⟩,(R u113 Z2557 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4217,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1020 92),Z5214,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1976,(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),Z1976,Z1976⟩,(R u49 Z2902 49)⟩,⟨⟨Z276,Z4628,Z276,Z276⟩,⟨(R u87 Z1186 87),Z5467,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2099 u120 120),Z7663,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3392⟩,⟨⟨(R u65 Z434 65),Z4863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1451 92),Z6724,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u109 Z2357 109),Z3656⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5058 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u43 Z1802 43),Z6977,(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2628,Z3976⟩⟩,⟨⟨⟨Z161,Z4275,Z161,Z161⟩,⟨(R Z1065 u23 23),Z5272,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1995,(R (R Z7392 u16 16) u80 80),Z1995,Z1995⟩,(R u126 Z2990 126)⟩,⟨⟨Z309,Z4735,Z309,Z309⟩,⟨Z1215,Z5610,Z1215,Z1215⟩,⟨(R Z2206 u105 105),(R (R Z7782 u30 30) u94 94),(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z3460⟩,⟨⟨Z478,(R Z4913 u78 78),Z478,Z478⟩,⟨Z1572,Z6781,Z1572,Z1572⟩,(R u113 Z2507 113),Z3715⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5083 u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1859,(R (R Z7086 u30 30) u94 94),Z1859,Z1859⟩,(R u49 Z2688 49),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4138 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R Z5152 u78 78),Z924,Z924⟩,⟨Z1885,(R (R Z7260 u30 30) u94 94),Z1885,Z1885⟩,(R u126 Z2780 126)⟩,⟨⟨Z190,Z4452,Z190,Z190⟩,⟨(R Z1119 u30 30),Z5322,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2053,(R (R Z7503 u30 30) u94 94),Z2053,Z2053⟩,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z356,Z4769,Z356,Z356⟩,⟨(R Z1279 u29 29),Z5762,(R Z1279 u29 29),(R Z1279 u29 29)⟩,(R u60 (R u43 Z2250 43) 60),Z3555⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4957,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6885 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2529 49),Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4167 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,(R Z5186 u78 78),Z993,Z993⟩,⟨Z1956,(R (R Z7316 u16 16) u80 80),Z1956,Z1956⟩,(R u56 Z2844 56)⟩,⟨⟨Z244,Z4568,Z244,Z244⟩,⟨(R Z1147 u94 94),Z5391,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2076,(R (R Z7602 u30 30) u94 94),Z2076,Z2076⟩,Z3327⟩,⟨⟨Z389,Z4806,Z389,Z389⟩,⟨Z1343,Z5817,Z1343,Z1343⟩,(R u109 Z2315 109),Z3619⟩,⟨⟨(R u92 Z599 92),Z5020,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1774,(R (R Z6926 u16 16) u80 80),Z1774,Z1774⟩,(R u49 Z2579 49),Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4228,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z5221,Z1025,Z1025⟩,⟨Z1983,(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),Z1983,Z1983⟩,(R (R Z2942 u105 105) u125 125)⟩,⟨⟨Z286,Z4652,Z286,Z286⟩,⟨(R u87 Z1190 87),Z5474,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2175,Z7675,Z2175,Z2175⟩,Z3432⟩,⟨⟨(R u65 Z449 65),Z4878,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u92 (R Z1462 u91 91) 92) u124 124),(R (R Z6739 u30 30) u94 94),(R (R u92 (R Z1462 u91 91) 92) u124 124),(R (R u92 (R Z1462 u91 91) 92) u124 124)⟩,(R u126 (R u109 Z2363 109) 126),Z3675⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5065 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),(R (R Z7003 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u60 (R u56 Z2646 56) 60),Z4010⟩⟩,⟨⟨⟨Z173,Z4288,Z173,Z173⟩,⟨(R u87 Z1072 87),Z5279,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2020 u47 47),Z7406,(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u87 Z329 87),Z4742,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u56 Z1219 56),Z5619,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R (R u43 (R Z2225 u41 41) 43) u47 47) u59 59),(R (R Z7787 u30 30) u94 94),(R (R (R u43 (R Z2225 u41 41) 43) u47 47) u59 59),(R (R (R u43 (R Z2225 u41 41) 43) u47 47) u59 59)⟩,Z3465⟩,⟨⟨Z499,(R Z4920 u78 78),Z499,Z499⟩,⟨(R u27 Z1591 27),Z6790,(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2511 113),Z3722⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R (R Z7138 u30 30) u94 94),Z1863,Z1863⟩,(R u113 Z2714 113),Z4082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29291 ok29291)
