import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s27485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 128105521160329) (lf 1144027563506122780) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101206729) (lf 1099008065611399276) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488242360368) (lf 8707691958588081111082) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 110512261243017) (lf 14227767331) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089973376418857106) (lf 116559507521576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711885001) (lf 6789140486433576091660) (lf 16711885001) (lf 16711885001)) (node (lf 136905775554745) (lf 134152364916786) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46731190542357) (lf 1144052856904466556) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956063) (lf 136354475212896) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 9002749779680795328532) (lf 1990885) (lf 1990885)) (lf 3178761)) (node (node (lf 1302681) (lf 756691601501437980) (lf 1302681) (lf 1302681)) (node (lf 57729259970569) (lf 950357387305697292) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 846773497975144484) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 1116999920173121560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288637453) (lf 102265185058846) (lf 3288637453) (lf 3288637453)) (node (lf 9003002018649834406084) (lf 6125057697579801018376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 7674647272159237783600) (lf 16577880243) (lf 16577880243))) (node (node (lf 5167620109) (lf 107214866579514) (lf 5167620109) (lf 5167620109)) (node (lf 8120705081) (lf 1008898681950797864) (lf 8120705081) (lf 8120705081)) (node (lf 2056413) (lf 8707628891700623392780) (lf 2056413) (lf 2056413)) (node (lf 8523833459) (lf 129754720993336) (lf 8523833459) (lf 8523833459))) (node (node (lf 2080563207) (lf 7084261376612771282968) (lf 2080563207) (lf 2080563207)) (node (lf 1441187619047669808) (lf 9150593969139103825978) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 96766955749396) (lf 7315693637) (lf 7315693637)) (lf 3490073)) (node (node (lf 1400995) (lf 927833887449874460) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 1062972117538930708) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 9002839860469435924516) (lf 16040943787) (lf 16040943787)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 116561319460892) (lf 11074117765) (lf 11074117765)) (node (lf 11476983951) (lf 9297996769550045495326) (lf 11476983951) (lf 11476983951)) (node (lf 1777875) (lf 6789194527430081380360) (lf 1777875) (lf 1777875)) (node (lf 139104933028083) (lf 936852088397889584) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1695887) (lf 1080973874818842696) (lf 1695887) (lf 1695887)) (node (lf 1531963) (lf 12885524544) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 8707691942095406694412) (lf 6510321693) (lf 6510321693)) (node (lf 1711436585663037532) (lf 15973449838) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12416393367) (lf 10201169944) (lf 12416393367) (lf 12416393367)) (node (lf 565315) (lf 9150593972437638709312) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 8707718968091217477652) (lf 7449927719) (lf 7449927719)) (lf 3309863)) (node (node (lf 22542605918217) (lf 927843783054671900) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1004403883784994864) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 127554355527716) (lf 138554371817700) (lf 138554371817700)) (lf 3309923))) (node (node (node (lf 40133852209159) (lf 107212987531294) (lf 40133852209159) (lf 40133852209159)) (node (lf 62126769446953) (lf 1144001175227039774) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973385289) (lf 129751499767816) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 134152230699056) (lf 8523800691) (lf 8523800691))) (node (node (lf 1450121) (lf 1117009268907638868) (lf 1450121) (lf 1450121)) (node (lf 102816351084699) (lf 15033172044) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 130851279847436) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529118) (lf 129757942218856) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550660251) (lf 7822284261949826400280) (lf 12550660251) (lf 12550660251)) (node (lf 8412670170696942895236) (lf 8855446074954330406990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487591464) (lf 846768000416923684) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3350935)) (node (node (lf 57727649128457) (lf 954873077803057180) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434573) (lf 1062972119954849848) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 1044938478783889446) (lf 17114718439) (lf 17114718439)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 1597475) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034123400) (lf 1080987063388209180) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 696403) (lf 16376389748) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 1062952877561839658) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812062219) (lf 15033983072) (lf 1812062219) (lf 1812062219)) (node (lf 3422855189) (lf 138549740404776) (lf 3422855189) (lf 3422855189)) (node (lf 761931) (lf 8560027917512914272268) (lf 761931) (lf 761931)) (node (lf 136904835801273) (lf 1098981675520393272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5704425477) (lf 864774695634042904) (lf 5704425477) (lf 5704425477)) (node (lf 140200686117051) (lf 138554572243056) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990887) (lf 6789167512429386874900) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 1843359) (lf 86866519113756) (lf 1843359) (lf 1843359)) (node (lf 99135754527527676485877768) (lf 950367282910494732) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579047833768) (lf 8707655926492527198244) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440975))) (node (node (node (lf 2483101701) (lf 107212987154460) (lf 2483101701) (lf 2483101701)) (node (lf 1351139265060618276) (lf 113260301500446) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 9003002017000365523092) (lf 7231862342004387381256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867123) (lf 9002812845468741419056) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 43432789794827) (lf 1135014320964337722) (lf 43432789794827) (lf 43432789794827)) (node (lf 66524816023593) (lf 9298239969427482083368) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 6789194529629104635916) (lf 1826971) (lf 1826971)) (node (lf 16980599027) (lf 1044939579771912254) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671546515) (lf 8855148807692109463576) (lf 10671546515) (lf 10671546515)) (node (lf 175926222979120) (lf 8855337980866691924032) (lf 175926222979120) (lf 175926222979120)) (node (lf 16443580645) (lf 7674647256766074994708) (lf 16443580645) (lf 16443580645)) (lf 3440925)) (node (node (lf 92370051022980) (lf 12885426204) (lf 92370051022980) (lf 92370051022980)) (node (lf 5302231115) (lf 116011094540324) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 936852087592583204) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 131948912074780) (lf 13221798021) (lf 13221798021)) (node (lf 12819161231) (lf 7600923336363444011038) (lf 12819161231) (lf 12819161231)) (node (lf 1777815) (lf 8707664918298619166728) (lf 1777815) (lf 1777815)) (node (lf 139104933028053) (lf 8560145030894435418160) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11879440525) (lf 113262784528460) (lf 11879440525) (lf 11879440525)) (node (lf 11585104751532957909018) (lf 131954281152576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369933) (lf 936852085981970444) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527069) (lf 129755123646526) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12416393353) (lf 131951596797976) (lf 12416393353) (lf 12416393353)) (node (lf 1613893) (lf 1008916274136842312) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 9002947938064399990804) (lf 15638257831) (lf 15638257831)) (lf 3309867)) (node (node (lf 57727649128487) (lf 1144016568389681180) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465414) (lf 1098994319367241776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 134151425392676) (lf 69826438324303) (lf 69826438324303)) (lf 3342697))) (node (node (node (lf 9740205143286557491204) (lf 1144003926154002462) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16174686377) (lf 9150539910550412492830) (lf 16174686377) (lf 16174686377)) (node (lf 8120967257) (lf 6272559594774731063308) (lf 8120967257) (lf 8120967257)) (node (lf 17114800375) (lf 101167015591986) (lf 17114800375) (lf 17114800375))) (node (node (lf 936845489046913160) (lf 1144030866671910996) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 9224227824150619963546) (lf 17046683724) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600517712) (lf 90169483231246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204578889919) (lf 134156257230956) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1279038238836817932) (lf 9298023787849274884120) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6912860231) (lf 9372063005305799114848) (lf 6912860231) (lf 6912860231)) (node (lf 132506789404841) (lf 91270471270436) (lf 132506789404841) (lf 132506789404841)) (lf 3473729)) (node (node (lf 92919941079177) (lf 1144024264971190300) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750395977) (lf 116011631607876) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 129753513033766) (lf 62129856946281) (lf 62129856946281)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (node (lf 15772115115) (lf 1144046255204073500) (lf 15772115115) (lf 15772115115)) (node (lf 1728659) (lf 6567671468958578475016) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 104465013653546) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13624254603) (lf 16644595832) (lf 13624254603) (lf 13624254603)) (node (lf 7852204069) (lf 864783492532666408) (lf 7852204069) (lf 7852204069)) (node (lf 679963) (lf 846767998806310924) (lf 679963) (lf 679963)) (node (lf 9187586568371679461560) (lf 107764488110136) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 954846693886673028) (lf 954846689523630104) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819325087) (lf 139654889193596) (lf 12819325087) (lf 12819325087)) (node (lf 1925283) (lf 6567833605142233874452) (lf 1925283) (lf 1925283)) (lf 3211535)) (node (node (lf 15101075609) (lf 1080950779503951900) (lf 15101075609) (lf 15101075609)) (node (lf 128107132035269) (lf 14966423564) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742795) (lf 846774597486788644) (lf 7315742795) (lf 7315742795)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 548892) (lf 4630618117) (lf 4630618117)) (node (lf 11879669903) (lf 136350046027806) (lf 11879669903) (lf 11879669903)) (node (lf 680007) (lf 6494001586253917896712) (lf 680007) (lf 680007)) (node (lf 68727597867109) (lf 7674674293757002055728) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1216014782356905990) (lf 1008913531800387648) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 136902151184553) (lf 113262180548666) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056395) (lf 9002803818478277361676) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 13154877508) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330428896601853558792) (lf 756688305382555672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691389105) (lf 1116998268757835840) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 846777894947979284) (lf 15906676933) (lf 15906676933)) (lf 3359007)) (node (node (lf 10847144904496058220550) (lf 14227767324) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162629) (lf 14161313828) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194637) (lf 1098981674178215972) (lf 7584194637) (lf 7584194637)) (lf 3408225))) (node (node (node (lf 2617368583) (lf 136352529055772) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176731369638) (lf 9150449838557864919070) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1827015) (lf 855787292420718600) (lf 1827015) (lf 1827015)) (node (lf 1135043461982863588) (lf 104465416306736) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1712271) (lf 136352529055820) (lf 1712271) (lf 1712271)) (node (lf 105016045559979) (lf 13422395464) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980386013) (lf 12617613324) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 127556503011396) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2080612379) (lf 7379535382582227583000) (lf 2080612379) (lf 2080612379)) (node (lf 97926681079912863791333380) (lf 8855365006862502707272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 127553281785876) (lf 15503777959) (lf 15503777959)) (lf 3309873)) (node (node (lf 31339370061861) (lf 954868679756480540) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125297862) (lf 1062965522482430002) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 7674638259462424887334) (lf 16175194347) (lf 16175194347)) (lf 3375473))) (node (node (node (lf 11342520455) (lf 1135014319756378152) (lf 11342520455) (lf 11342520455)) (node (lf 16174686377) (lf 9298167906335885885470) (lf 16174686377) (lf 16174686377)) (node (lf 8120901657) (lf 846758103201513484) (lf 8120901657) (lf 8120901657)) (node (lf 1144050661371822310) (lf 104465550524466) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 12013707411) (lf 1135030259721961539) (lf 12013707411) (lf 12013707411)) (node (lf 12886450362) (lf 136353267253326) (lf 12886450362) (lf 12886450362)) (node (lf 1585320401457315920) (lf 12617629710) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555359906676926)) (node (node (lf 1279072873654419468) (lf 954846689524023320) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15503843527) (lf 950340894362599432) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388489) (lf 846770199440212004) (lf 132506789388489) (lf 132506789388489)) (lf 3195205)) (node (node (lf 128105521160359) (lf 131948912148508) (lf 128105521160359) (lf 128105521160359)) (node (lf 12396644407632502292552) (lf 1827004) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129856913457) (lf 7010555475006696325162) (lf 62129856913457) (lf 62129856913457)) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 107212584878104) (lf 1335435) (lf 1335435)) (node (lf 7315267627) (lf 92369580261406) (lf 7315267627) (lf 7315267627)) (node (lf 102762089264516544363790356) (lf 6272559592575707807752) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 129753781469226) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 17046986878) (lf 13624500363) (lf 13624500363)) (node (lf 1387172460662915092) (lf 8855301938875533361192) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 104576584825608356753915930) (lf 6789167508031340363788) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 8781695115361749106744) (lf 8523849851) (lf 8523849851))) (node (node (lf 1237015) (lf 1134990677302804504) (lf 1237015) (lf 1237015)) (node (lf 1144019871287689374) (lf 1135009369000869946) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315726437) (lf 8560081965106489327636) (lf 7315726437) (lf 7315726437)) (lf 3326223)) (node (node (lf 352291) (lf 11274616860) (lf 352291) (lf 352291)) (node (lf 128107668971721) (lf 116011094409236) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 97867541135396) (lf 15906726091) (lf 15906726091)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 13086851100) (lf 10000343173) (lf 10000343173)) (node (lf 12819243151) (lf 7822257243650597011486) (lf 12819243151) (lf 12819243151)) (node (lf 974919) (lf 91268592222216) (lf 974919) (lf 974919)) (node (lf 8121131093) (lf 9002839867066505691184) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671480967) (lf 109964249628744) (lf 10671480967) (lf 10671480967)) (node (lf 136352328261800) (lf 136351925076026) (lf 136352328261800) (lf 136352328261800)) (node (lf 1810525) (lf 8707664920497642422284) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 13960183888) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028832560971784) (lf 8855193843688383250456) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559217) (lf 9298086860234290741312) (lf 12953559217) (lf 12953559217)) (node (lf 15369543845) (lf 101165002326036) (lf 15369543845) (lf 15369543845)) (lf 3490079)) (node (node (lf 1035920284480454790) (lf 16912449564) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947140) (lf 14161362986) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135039063399416036) (lf 107763145932836) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 7600959365160463040542) (lf 1450033) (lf 1450033)) (node (lf 1630359) (lf 1062952875280138248) (lf 1630359) (lf 1630359)) (node (lf 1135043461982748884) (lf 114361021104176) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14026907785) (lf 1008922871206674467) (lf 14026907785) (lf 14026907785)) (node (lf 103916399583387) (lf 136352864600136) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 107761535320076) (lf 778319) (lf 778319)) (node (lf 1139544861982818492) (lf 127557308317776) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 2080595987) (lf 8855274908481676066840) (lf 2080595987) (lf 2080595987)) (node (lf 117111478853765) (lf 1008919572671742028) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 134150351650836) (lf 66528037642313) (lf 66528037642313)) (lf 3391803)) (node (node (lf 57728185999397) (lf 1135012667535654940) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 116011094704184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114734831) (lf 8560118003799113007142) (lf 17114734831) (lf 17114734831)) (lf 3482023))) (node (node (node (lf 110511187370117) (lf 13087801408) (lf 110511187370117) (lf 110511187370117)) (node (lf 102266595197074) (lf 9372080983420424912926) (lf 102266595197074) (lf 102266595197074)) (node (lf 14564368537) (lf 6125057699778824273932) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466033208) (lf 8781695112063214223410) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1220629) (lf 1135039058432458864) (lf 1220629) (lf 1220629)) (node (lf 16913006781) (lf 136353669906516) (lf 16913006781) (lf 16913006781)) (node (lf 876645) (lf 6789140490831622602772) (lf 876645) (lf 876645)) (lf 3227907)) (node (node (lf 10551960982613777399822) (lf 8265096191712208519192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 40136939708425) (lf 116011094310920) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 9002776810074652622884) (lf 136905372803273) (lf 136905372803273)) (lf 3408201)) (node (node (lf 128104984289445) (lf 954876376337989660) (lf 128104984289445) (lf 128104984289445)) (node (lf 132506252353743) (lf 13154017348) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 846774597889441834) (lf 62129722499121) (lf 62129722499121)) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 6789194545579406164104) (lf 1008922871206674460) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948553) (lf 15839420524) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107241) (lf 101166478721066) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7379454317793297612932) (lf 14227767363) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825623077) (lf 123156577386536) (lf 3825623077) (lf 3825623077)) (node (lf 14564270233) (lf 846766899294666764) (lf 14564270233) (lf 14564270233)) (node (lf 136905775456441) (lf 855787295641944120) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5704458261) (lf 711652306021744664) (lf 5704458261) (lf 5704458261)) (node (lf 69823216705567) (lf 138553498501216) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876163) (lf 90169885884436) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 12953313433) (lf 10603446300) (lf 12953313433) (lf 12953313433)) (node (lf 57729796874249) (lf 950360685840629772) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063144) (lf 7010555471708161441828) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539277))) (node (node (node (lf 1089541) (lf 1134996726496591896) (lf 1089541) (lf 1089541)) (node (lf 7315267621) (lf 105563719991326) (lf 7315267621) (lf 7315267621)) (node (lf 8117540287063797563540) (lf 6272631650169745866760) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 8560090987698906873904) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797112474035109892) (lf 954865386523361338) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8120639529) (lf 7822347321140702724136) (lf 8120639529) (lf 8120639529)) (node (lf 1810587) (lf 9002776796880513089548) (lf 1810587) (lf 1810587)) (node (lf 8523833451) (lf 130854232637496) (lf 8523833451) (lf 8523833451))) (node (node (lf 10268893331) (lf 7379409281792660979736) (lf 10268893331) (lf 10268893331)) (node (lf 175926223028280) (lf 9298167921729048674362) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564549) (lf 6789203541226405904404) (lf 7852564549) (lf 7852564549)) (lf 3522841)) (node (node (lf 1466531) (lf 1008898681950502940) (lf 1466531) (lf 1466531)) (node (lf 8560262138234951729288) (lf 14161182740) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 101166076067876) (lf 16846250155) (lf 16846250155)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 123156241842204) (lf 13221601413) (lf 13221601413)) (node (lf 16040419495) (lf 9371783745845017919518) (lf 16040419495) (lf 16040419495)) (node (lf 1827033) (lf 846773496096096264) (lf 1827033) (lf 1827033)) (node (lf 136905641320661) (lf 1044938479454978096) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892837519) (lf 1117002671837872200) (lf 13892837519) (lf 13892837519)) (node (lf 34638576115755) (lf 113262583201856) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 9002839847275296391180) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245805) (lf 16376103028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268876937) (lf 113259898847256) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 9298239982621621616704) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 104463537258516) (lf 16040927463) (lf 16040927463)) (lf 3326247)) (node (node (lf 57727112241189) (lf 954865381221548060) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806735) (lf 116011094638640) (lf 61028331806735) (lf 61028331806735)) (node (lf 138554573168868) (lf 9003074047650059616292) (lf 138554573168868) (lf 138554573168868)) (lf 3211625))) (node (node (node (lf 40133852209157) (lf 954870333990141982) (lf 40133852209157) (lf 40133852209157)) (node (lf 1369155863667154984) (lf 8265069173412979130398) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8120901717) (lf 134149546344456) (lf 8120901717) (lf 8120901717)) (node (lf 8523800679) (lf 846777896961245234) (lf 8523800679) (lf 8523800679))) (node (node (lf 1712265) (lf 1135023667417153620) (lf 1712265) (lf 1712265)) (node (lf 7010609527555859234970) (lf 16107044940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2089183) (lf 134149814779916) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 130857453863016) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550627475) (lf 8265006119719660945432) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 9298239990318203011150) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205353373736) (lf 7674593222366639472676) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375425)) (node (node (lf 57728185999369) (lf 1008916274136809500) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 14161477688) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 12617826342) (lf 17114718415) (lf 17114718415)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 107212584484888) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034107016) (lf 1135030259721961500) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1745107) (lf 5460866824533992112136) (lf 1745107) (lf 1745107)) (node (lf 132507057856689) (lf 1071960076816597034) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2885804043) (lf 16107462768) (lf 2885804043) (lf 2885804043)) (node (lf 7852154917) (lf 139649252048936) (lf 7852154917) (lf 7852154917)) (node (lf 1007709) (lf 8707601870102859120652) (lf 1007709) (lf 1007709)) (node (lf 1121531563521933528) (lf 12617973816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117108257235091) (lf 900803493189877784) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575583) (lf 139654083887216) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 846770198366470164) (lf 1892547) (lf 1892547)) (lf 3195149)) (node (node (lf 15101075615) (lf 927828389891653660) (lf 15101075615) (lf 15101075615)) (node (lf 128106595147973) (lf 1062972117002059788) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052578913616040) (lf 9002803831672416895012) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457359))) (node (node (node (lf 4630585349) (lf 107213658325020) (lf 4630585349) (lf 4630585349)) (node (lf 1351139265060569100) (lf 116558836432926) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 729159) (lf 8560027915313891016712) (lf 729159) (lf 729159)) (node (lf 8121131123) (lf 97868346441776) (lf 8121131123) (lf 8121131123))) (node (node (lf 43432789794823) (lf 900827140743299136) (lf 43432789794823) (lf 43432789794823)) (node (lf 66524816023577) (lf 105565599039546) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728715) (lf 846773496364531724) (lf 1728715) (lf 1728715)) (node (lf 16980599019) (lf 12752224318) (lf 16980599019) (lf 16980599019))) (node (node (lf 711652314142883974) (lf 9297870665461944008728) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115691421881) (lf 9298059838636526469184) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241477) (lf 8707664924895688933396) (lf 15638241477) (lf 15638241477)) (lf 3473693)) (node (node (lf 125355601207458) (lf 13422362652) (lf 125355601207458) (lf 125355601207458)) (node (lf 15772278987) (lf 122608164306980) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 1044938478649671716) (lf 68727060930661) (lf 68727060930661)) (lf 3490139))) (node (node (node (lf 7231862348606289805445) (lf 131954482479132) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040583335) (lf 7822284265248361283614) (lf 16040583335) (lf 16040583335)) (node (lf 1728711) (lf 846777894142672904) (lf 1728711) (lf 1728711)) (node (lf 136905641205973) (lf 8707718983484380266544) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14026924173) (lf 116561319460940) (lf 14026924173) (lf 14026924173)) (node (lf 11585104751532957843482) (lf 136352327729216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241755165) (lf 1044938477039058956) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527037) (lf 134153170223166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14564139161) (lf 136349643374616) (lf 14564139161) (lf 14564139161)) (node (lf 46734412161093) (lf 1080973869248512072) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 114359142055956) (lf 16040911047) (lf 16040911047)) (lf 3457325)) (node (node (lf 31338833174537) (lf 900825483422728220) (lf 31338833174537) (lf 31338833174537)) (node (lf 100948774286038799349235726) (lf 14161412144) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 846770199574429734) (lf 69826438291535) (lf 69826438291535)) (lf 3162479))) (node (node (node (lf 9740205152082650513412) (lf 1144021518340046878) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1581233) (lf 9298113863140357341214) (lf 1581233) (lf 1581233)) (node (lf 6510288921) (lf 6493920523659648335884) (lf 6510288921) (lf 6510288921)) (node (lf 16712130791) (lf 1098981675117740082) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 1080987068958376032) (lf 3422724115) (lf 3422724115)) (node (lf 9224218816401005428890) (lf 116562057658446) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600517712) (lf 846770197963816974) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578824383)) (node (node (lf 10478164980977407000588) (lf 900803493458673688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 9372081019704308629600) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 6494019616045590200356) (lf 136904835915977) (lf 136904835915977)) (lf 3506497)) (node (node (lf 128104447402149) (lf 113254932774940) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843418185) (lf 129756533588076) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 6567833617236861780010) (lf 62129856946257) (lf 62129856946257)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 837759151089598488) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 1135043453861691420) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1744981) (lf 7231754255613330292744) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 107763548586026) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11476787339) (lf 16912769148) (lf 11476787339) (lf 11476787339)) (node (lf 7852204053) (lf 7600923341861002149928) (lf 7852204053) (lf 7852204053)) (node (lf 1007691) (lf 91268860657676) (lf 1007691) (lf 1007691)) (node (lf 1121531562716496056) (lf 9002947957855609290808) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 116558434312338) (lf 1008889885857382424) (lf 116558434312338) (lf 116558434312338)) (node (lf 17114325179) (lf 9298023806540972556346) (lf 17114325179) (lf 17114325179)) (node (lf 1990851) (lf 6789194534027151147028) (lf 1990851) (lf 1990851)) (lf 3244303)) (node (node (lf 1843393) (lf 1116979577059786780) (lf 1843393) (lf 1843393)) (node (lf 114912455598217) (lf 9530138638) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 7010564478907416199204) (lf 7449960491) (lf 7449960491)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 1597468) (lf 2483200005) (lf 2483200005)) (node (lf 16040468651) (lf 138549069316126) (lf 16040468651) (lf 16040468651)) (node (lf 974931) (lf 6789149491433807593480) (lf 974931) (lf 974931)) (node (lf 68727597867093) (lf 8560118009296671146032) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671480971) (lf 1135012670153392192) (lf 10671480971) (lf 10671480971)) (node (lf 136902151184537) (lf 116560715481146) (lf 136902151184537) (lf 136902151184537)) (node (lf 1663131) (lf 96766418878476) (lf 1663131) (lf 1663131)) (node (lf 17114816699) (lf 1044949475376562256) (lf 17114816699) (lf 17114816699))) (node (node (lf 10330573011789929414664) (lf 7600815246673852039192) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575609) (lf 1135012667535753280) (lf 12953575609) (lf 12953575609)) (node (lf 15906676901) (lf 7010591491709087449108) (lf 15906676901) (lf 15906676901)) (lf 3408159)) (node (node (lf 10847144904496058220550) (lf 15033171996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 14966620196) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 12617809956) (lf 8389501005) (lf 8389501005)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 138551552344092) (lf 10134560903) (lf 10134560903)) (node (lf 1071953479747289230) (lf 9298023791147809767454) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 2023647) (lf 882808890184990728) (lf 2023647) (lf 2023647)) (node (lf 1135043461982863572) (lf 107763951239216) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14027202703) (lf 138551552344140) (lf 14027202703) (lf 14027202703)) (node (lf 105016045559963) (lf 116561655005256) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980353237) (lf 8707718963693170966540) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703804) (lf 129755526299716) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1946378259) (lf 7600896311467144855576) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115941660810297348) (lf 8265096218100487585864) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 8781713109969049321492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424565)) (node (node (lf 26940786647049) (lf 1008911876090232860) (lf 26940786647049) (lf 26940786647049)) (node (lf 8191291231262545068174) (lf 1062972119552196658) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058063) (lf 8560081975002093977638) (lf 132507192058063) (lf 132507192058063)) (lf 3408241))) (node (node (node (lf 13490004103) (lf 12483584058) (lf 13490004103) (lf 13490004103)) (node (lf 16174817457) (lf 9371954882630858309662) (lf 16174817457) (lf 16174817457)) (node (lf 15101272277) (lf 8707529812508821061644) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 8707746006181656166450) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 1135030264486920288) (lf 12013723795) (lf 12013723795)) (node (lf 138551351550138) (lf 139651802185806) (lf 138551351550138) (lf 138551351550138)) (node (lf 15101272273) (lf 6272631656766815633428) (lf 15101272273) (lf 15101272273)) (lf 1148553160883421374)) (node (node (lf 1302559) (lf 1008889885857775640) (lf 1302559) (lf 1302559)) (node (lf 13893165191) (lf 1004384089891045384) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388457) (lf 7010528450110397169700) (lf 132506789388457) (lf 132506789388457)) (lf 3227973)) (node (node (lf 128104447402121) (lf 136347495530524) (lf 128104447402121) (lf 128104447402121)) (node (lf 12396716465226540220488) (lf 14161526846) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856716849) (lf 8707655929791062081578) (lf 62129856716849) (lf 62129856716849)) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 954870333587488792) (lf 1597579) (lf 1597579)) (node (lf 2885984269) (lf 7084306415907579953182) (lf 2885984269) (lf 2885984269)) (node (lf 102762974726248130400632852) (lf 846758102933078024) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 134151828045866) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 17046683715) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 7822320299542938452008) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 846770197829599244) (lf 1827037) (lf 1827037)) (node (lf 8389615731) (lf 127555697705016) (lf 8389615731) (lf 8389615731))) (node (node (lf 2080579607) (lf 1143997876691763224) (lf 2080579607) (lf 2080579607)) (node (lf 1581121) (lf 9298086856935755857978) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 8707655917696434176020) (lf 7852597349) (lf 7852597349)) (lf 3375385)) (node (node (lf 417827) (lf 864783491727163420) (lf 417827) (lf 417827)) (node (lf 128107668906121) (lf 950367283447365652) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 846777896021721124) (lf 15906726059) (lf 15906726059)) (lf 3473749))) (node (node (node (lf 11074084997) (lf 116553869975580) (lf 11074084997) (lf 11074084997)) (node (lf 16040583345) (lf 8264979101420431556638) (lf 16040583345) (lf 16040583345)) (node (lf 581655) (lf 6567806576947399835656) (lf 581655) (lf 581655)) (node (lf 68727329300565) (lf 101166881374256) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1171591) (lf 927851487487967304) (lf 1171591) (lf 1171591)) (node (lf 136352328261784) (lf 138550948364346) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321749) (lf 9002812825677532119052) (lf 6510321749) (lf 6510321749)) (node (lf 1711436586065756268) (lf 1062977068025610344) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268893333) (lf 102264782405656) (lf 10268893333) (lf 10268893333)) (node (lf 12953526449) (lf 9150539929242110165056) (lf 12953526449) (lf 12953526449)) (node (lf 7449944167) (lf 1044938477575929876) (lf 7449944167) (lf 7449944167)) (lf 3522847)) (node (node (lf 1384489) (lf 17046683676) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 14966669354) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135039063399416036) (lf 8560226089090658467876) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 837759151492251678) (lf 11208417415) (lf 11208417415)) (node (lf 4362477609) (lf 8265042151815214858270) (lf 4362477609) (lf 4362477609)) (node (lf 2023575) (lf 12617580552) (lf 2023575) (lf 2023575)) (node (lf 2023543) (lf 127555160834096) (lf 2023543) (lf 2023543))) (node (node (lf 1450125) (lf 1008922871206674499) (lf 1450125) (lf 1450125)) (node (lf 138001394393259) (lf 138551887888456) (lf 138001394393259) (lf 138001394393259)) (node (lf 1040479) (lf 114358605185036) (lf 1040479) (lf 1040479)) (node (lf 2089087) (lf 129756331606096) (lf 2089087) (lf 2089087))) (node (node (lf 2080595979) (lf 9150422813661565763608) (lf 2080595979) (lf 2080595979)) (node (lf 1026937276696404162) (lf 1080977167783411788) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642281) (lf 6272640672762163413028) (lf 66528037642281) (lf 66528037642281)) (lf 3473723)) (node (node (lf 57727112224777) (lf 1144019866924613660) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 950367285863284792) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 101166210285606) (lf 16175194319) (lf 16175194319)) (lf 3506545))) (node (node (node (lf 11342651529) (lf 13423370312) (lf 11342651529) (lf 11342651529)) (node (lf 133053390676130) (lf 102265856147496) (lf 133053390676130) (lf 133053390676130)) (node (lf 15101272265) (lf 6272631652368769122316) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543862660726840) (lf 8781713126461723738162) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15944596496403) (lf 1135039060579942512) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 846766899831537684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 10551960982613777367054) (lf 9150539907251877609496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259986953) (lf 950340894631034892) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 93469494558756) (lf 136905372803241) (lf 136905372803241)) (lf 3424585)) (node (node (lf 101716168319113) (lf 1008919572671741980) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101206735) (lf 14161576004) (lf 15101206735) (lf 15101206735)) (node (lf 62129454063665) (lf 8707664936990316838954) (lf 62129454063665) (lf 62129454063665)) (lf 3359103))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 1117009263874179100) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16175079633) (lf 15839518828) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107217) (lf 882808892466692138) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1006739467) (lf 14228676692) (lf 1006739467) (lf 1006739467)) (node (lf 3825623061) (lf 131952670539816) (lf 3825623061) (lf 3825623061)) (node (lf 16711884953) (lf 7010501415318493364236) (lf 16711884953) (lf 16711884953)) (node (lf 136905641238713) (lf 882808893406216248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946329093) (lf 756688302966538264) (lf 1946329093) (lf 1946329093)) (node (lf 1432213954964701214) (lf 139653010145376) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1876131) (lf 846767999343181844) (lf 1876131) (lf 1876131)) (lf 3227913)) (node (node (lf 15100797081) (lf 864777994168942620) (lf 15100797081) (lf 15100797081)) (node (lf 99135754527527676485877828) (lf 116011094343692) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8855486620552901755048) (lf 7674638258362913259556) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359055))) (node (node (node (lf 872488965) (lf 1135014318682636312) (lf 872488965) (lf 872488965)) (node (lf 7315267597) (lf 109961766567966) (lf 7315267597) (lf 7315267597)) (node (lf 9003002018649834406036) (lf 6493992579054663139336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 8707664940288851722288) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9463480452) (lf 1008908582051905594) (lf 9463480452) (lf 9463480452)) (node (lf 8120639513) (lf 8265096200508301541416) (lf 8120639513) (lf 8120639513)) (node (lf 1827019) (lf 93467883945996) (lf 1827019) (lf 1827019)) (node (lf 8523833403) (lf 134152767569976) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671562903) (lf 7600770210677578252312) (lf 10671562903) (lf 10671562903)) (node (lf 175926223028272) (lf 7600959383852160712768) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 846774596413046804) (lf 6778560549) (lf 6778560549)) (lf 3375389)) (node (node (lf 1351717) (lf 1116985074618007580) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 14966489108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 855787294299766820) (lf 15772246187) (lf 15772246187)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 123158389325852) (lf 11074183301) (lf 11074183301)) (node (lf 16040583339) (lf 7379562407478526738462) (lf 16040583339) (lf 16040583339)) (node (lf 1777863) (lf 8560081958509419560968) (lf 1777863) (lf 1777863)) (node (lf 139104664576213) (lf 1062952877964492848) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9597722761) (lf 1135017070347386952) (lf 9597722761) (lf 9597722761)) (node (lf 34638576115739) (lf 116561118134336) (lf 34638576115739) (lf 34638576115739)) (node (lf 8389369941) (lf 101164465455116) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245757) (lf 127556100358206) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12416393365) (lf 116558433779736) (lf 12416393365) (lf 12416393365)) (node (lf 1630403) (lf 9298276011418640646208) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 8707745989688981749780) (lf 16577798375) (lf 16577798375)) (lf 3162411)) (node (node (lf 31339370061863) (lf 1080966172666970140) (lf 31339370061863) (lf 31339370061863)) (node (lf 61028197556239) (lf 122608164405296) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999)) (lf 3228009))) (node (node (node (lf 40134926082057) (lf 1008913529518686238) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953460905) (lf 8855364983772758523934) (lf 12953460905) (lf 12953460905)) (node (lf 5973385241) (lf 846754804666581004) (lf 5973385241) (lf 5973385241)) (node (lf 13798732086666477846630) (lf 8707691962986127622194) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 14027202697) (lf 1144030862041055267) (lf 14027202697) (lf 14027202697)) (node (lf 9224227824150620029098) (lf 16643981388) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826975) (lf 8707529813608332689422) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 134155988795496) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550627467) (lf 8855301930079440338968) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 9298240000213807661152) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 8560036937906308562980) (lf 136905372803303) (lf 136905372803303)) (lf 3408193)) (node (node (lf 97318121824421) (lf 1080973869248479260) (lf 97318121824421) (lf 97318121824421)) (node (lf 62127843434569) (lf 14966784056) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 8560226090190170095654) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 878288798956634136) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 1117024657037197340) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728707) (lf 6051162634893771505672) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 12617859114) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403029131) (lf 16107724912) (lf 10403029131) (lf 10403029131)) (node (lf 7852154901) (lf 8264979106917989695528) (lf 7852154901) (lf 7852154901)) (node (lf 761883) (lf 9002749775282748817420) (lf 761883) (lf 761883)) (node (lf 1121531563521933496) (lf 8707718987882426777656) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 117108257235077) (lf 83567984214040) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114341567) (lf 138555109113976) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 8707628896098669903892) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 1581209) (lf 954849988058529820) (lf 1581209) (lf 1581209)) (node (lf 128107132035271) (lf 1098994316951322636) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 96768029491236) (lf 1925227) (lf 1925227)) (lf 3490127))) (node (node (node (lf 1409392645) (lf 286748) (lf 1409392645) (lf 1409392645)) (node (lf 11879669927) (lf 123155906297886) (lf 11879669927) (lf 11879669927)) (node (lf 974937) (lf 8707601867903835865096) (lf 974937) (lf 974937)) (node (lf 68727329415253) (lf 846777896827027504) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1215988393071165446) (lf 107215269232704) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 66524279021593) (lf 109963645616186) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056403) (lf 7010555458514021908492) (lf 2056403) (lf 2056403)) (node (lf 16980598971) (lf 936856487249707076) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (node (lf 106115691421873) (lf 1008911876090331200) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638241445) (lf 9002812830075578630164) (lf 15638241445) (lf 15638241445)) (lf 3490077)) (node (node (lf 1026913085091496068) (lf 622620) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893197963) (lf 1004407181514620964) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 1062952877159186468) (lf 68727060930637) (lf 68727060930637)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 136347495194652) (lf 1006706695) (lf 1006706695)) (node (lf 16040386703) (lf 8265006123018195828766) (lf 16040386703) (lf 16040386703)) (node (lf 2023635) (lf 8560117987306438590472) (lf 2023635) (lf 2023635)) (node (lf 139104664461525) (lf 8781505959779352690736) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1171593) (lf 123158389325900) (lf 1171593) (lf 1171593)) (node (lf 11585104749883086422042) (lf 138551351017536) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369885) (lf 1062952875548573708) (lf 8389369885) (lf 8389369885)) (node (lf 139104664395965) (lf 8560226106682844512324) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7969822186296669536392) (lf 138548666662936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412128261) (lf 1135017065582264392) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 8707908119275567382548) (lf 16040911015) (lf 16040911015)) (lf 3178801)) (node (node (lf 57728185999399) (lf 105558217064476) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 14966718512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584177088541573222) (lf 93469628776486) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3285391))) (node (node (node (lf 9740205152083657170950) (lf 11275624488) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16174817457) (lf 8855446048566051340318) (lf 16174817457) (lf 16174817457)) (node (lf 8120901705) (lf 6567707499954620760076) (lf 8120901705) (lf 8120901705)) (node (lf 17114783987) (lf 12617924658) (lf 17114783987) (lf 17114783987))) (node (node (lf 10134659219) (lf 1117015865977405536) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 123159127523406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348696) (lf 846777894545326094) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443678942)) (node (node (lf 1279072873654468628) (lf 7822320290746845429784) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15503794375) (lf 9298276037806919712880) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915945) (lf 6567806592340562624548) (lf 136904835915945) (lf 136904835915945)) (lf 3522881)) (node (node (lf 101716705222823) (lf 116553870311452) (lf 101716705222823) (lf 101716705222823)) (node (lf 62128917192781) (lf 134154580099188) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 6789194546121779052586) (lf 62129856946225) (lf 62129856946225)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 878307490654584856) (lf 1597575) (lf 1597575)) (node (lf 3288686629) (lf 1144050653250650140) (lf 3288686629) (lf 3288686629)) (node (lf 64327135043605) (lf 8707493781512778776584) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367650955440) (lf 127554758180906) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13624270987) (lf 16913031292) (lf 13624270987) (lf 13624270987)) (node (lf 7852040213) (lf 7822284270745919422504) (lf 7852040213) (lf 7852040213)) (node (lf 614427) (lf 6494019602851450667020) (lf 614427) (lf 614427)) (node (lf 1121530463204868280) (lf 114361557975096) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 116558232961156) (lf 1080947480969052184) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551866527) (lf 7822320309438543102010) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990819) (lf 846773496901402644) (lf 1990819) (lf 1990819)) (lf 3260687)) (node (node (lf 123158188507288) (lf 1134993975837704220) (lf 123158188507288) (lf 123158188507288)) (node (lf 128107668906181) (lf 950356288330924052) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 8707664933691781955620) (lf 16040960235) (lf 16040960235)) (lf 3375445))) (node (node (node (lf 4630683653) (lf 107215269134364) (lf 4630683653) (lf 4630683653)) (node (lf 12819243175) (lf 139648580960286) (lf 12819243175) (lf 12819243175)) (node (lf 679959) (lf 846767998537875464) (lf 679959) (lf 679959)) (node (lf 8389599349) (lf 8707691961886615994416) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171595) (lf 1135014321366990912) (lf 1171595) (lf 1171595)) (node (lf 136901614182553) (lf 123157785346106) (lf 136901614182553) (lf 136901614182553)) (node (lf 2056347) (lf 6789203536828359393292) (lf 2056347) (lf 2056347)) (node (lf 16846315707) (lf 1062963873886077008) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573028832560988180) (lf 7822176175558769311768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115557171377) (lf 8265069192104676802624) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 8707691946493453205524) (lf 16443547845) (lf 16443547845)) (lf 3440927)) (node (node (lf 11342766215) (lf 16107044892) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162573) (lf 122608164356138) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 8707718976887310499876) (lf 139104396091627) (lf 139104396091627)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 139651063988252) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731369614) (lf 9371810767442782191646) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1826967) (lf 936852085713534984) (lf 1826967) (lf 1826967)) (node (lf 1117027414004498644) (lf 8560226095687728234544) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1155209) (lf 139651063988300) (lf 1155209) (lf 1155209)) (node (lf 103916399648939) (lf 123158724870216) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553499295956) (lf 104463000387596) (lf 138553499295956) (lf 138553499295956)) (node (lf 1139548161054572732) (lf 130855037943876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1946378251) (lf 7822257240352062128152) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115943859833552900) (lf 8855446071655795523656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 9003074038853966594068) (lf 1908841) (lf 1908841)) (lf 3522869)) (node (node (lf 57727649128485) (lf 1080969471201902620) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125297806) (lf 14161428530) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 96768163708966) (lf 16175194343) (lf 16175194343)) (lf 3441009))) (node (node (node (lf 11342520453) (lf 13087752250) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 9298239963929923944478) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 9002677717688710758412) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 9002947954557074407474) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 1144037463741677664) (lf 12013756563) (lf 12013756563)) (node (lf 138551351550138) (lf 123159530176596) (lf 138551351550138) (lf 138551351550138)) (node (lf 1013431976714764496) (lf 6493992585651732906004) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 9408965512754617893054)) (node (node (lf 10551960965571011592206) (lf 7822347312344609701912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8486430125394151096454) (lf 1004400582565707784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 8560054952304818077732) (lf 136904835899593) (lf 136904835899593)) (lf 3293509)) (node (node (lf 101716705222821) (lf 138546787221532) (lf 101716705222821) (lf 101716705222821)) (node (lf 132505178595529) (lf 14966833214) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 9002803834970951778346) (lf 62129722695761) (lf 62129722695761)) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 1008913529116033048) (lf 1335443) (lf 1335443)) (node (lf 7315218469) (lf 8264898036627138740254) (lf 7315218469) (lf 7315218469)) (node (lf 134704738771141) (lf 8707529810309797806088) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 6789203556619568693296) (lf 16443662515) (lf 16443662515))) (node (node (lf 42333143932939) (lf 17047249022) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362543145) (lf 8265042157312772997160) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 7010528436916257636364) (lf 1810643) (lf 1810643)) (node (lf 8389615723) (lf 8781713129760258621496) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910023) (lf 86871619387416) (lf 1677910023) (lf 1677910023)) (node (lf 35738356228145) (lf 8265096210403906191418) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258181) (lf 8781442893991406600212) (lf 7047258181) (lf 7047258181)) (lf 3408153)) (node (node (lf 1351843) (lf 900812289282998300) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769540) (lf 1044951121959649300) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 8560118002699601379364) (lf 16846282987) (lf 16846282987)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 116559171977244) (lf 13221568645) (lf 13221568645)) (node (lf 16040468623) (lf 8855274911780210950174) (lf 16040468623) (lf 16040468623)) (node (lf 974871) (lf 93467615510536) (lf 974871) (lf 974871)) (node (lf 8389566565) (lf 855787295105073200) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302671) (lf 954873085252239432) (lf 1302671) (lf 1302671)) (node (lf 136351858360472) (lf 139650460008506) (lf 136351858360472) (lf 136351858360472)) (node (lf 6510321741) (lf 97865930522636) (lf 6510321741) (lf 6510321741)) (node (lf 1711436586065756252) (lf 15570796648) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 84122774184073) (lf 105563317338136) (lf 84122774184073) (lf 84122774184073)) (node (lf 869299194305118384) (lf 9298113881832055013440) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 1098981673104474132) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 26940786663461) (lf 900822184887795740) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947084) (lf 1004400585250062384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957302051044) (lf 114360215797796) (lf 131957302051044) (lf 131957302051044)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 878304192522305566) (lf 13356032135) (lf 13356032135)) (node (lf 7583703081) (lf 9371846796239801221150) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002143725928598) (lf 107761266884616) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523817079) (lf 9003074054247129382960) (lf 8523817079) (lf 8523817079))) (node (node (lf 1712269) (lf 1008922877850550356) (lf 1712269) (lf 1712269)) (node (lf 105015911276715) (lf 139651399532616) (lf 105015911276715) (lf 105015911276715)) (node (lf 778271) (lf 127552744914956) (lf 778271) (lf 778271)) (node (lf 69827243729007) (lf 130855843250256) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3959676955) (lf 9297996766251510611992) (lf 3959676955) (lf 3959676955)) (node (lf 954873085387358340) (lf 1080987063388209228) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807751488355205487820840) (lf 6494001601647080685604) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506491)) (node (node (lf 31339370061833) (lf 109956263641116) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523156041) (lf 1044951124375568440) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718443) (lf 855787294433984550) (lf 17114718443) (lf 17114718443)) (lf 3252619))) (node (node (node (lf 13490135177) (lf 1597516) (lf 13490135177) (lf 13490135177)) (node (lf 133052920774802) (lf 105564391079976) (lf 133052920774802) (lf 133052920774802)) (node (lf 16711950553) (lf 6493992581253686394892) (lf 16711950553) (lf 16711950553)) (node (lf 13872496542763149099064) (lf 9003074055346641010738) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15944596496389) (lf 1144046259834699888) (lf 15944596496389) (lf 15944596496389)) (node (lf 35738356244511) (lf 139652204838996) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 7010501419716539875348) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 12819095703) (lf 9371954879332323426328) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874309) (lf 1004392886252634124) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 6567833613938326896676) (lf 132506789159081) (lf 132506789159081)) (lf 3375437)) (node (node (lf 128105521160357) (lf 1080977167783411740) (lf 128105521160357) (lf 128105521160357)) (node (lf 16174948559) (lf 13959323728) (lf 16174948559) (lf 16174948559)) (node (lf 13577312605488510992464) (lf 97867943788586) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3383707))))) (node (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 1144030862041055260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1080987069898670280) (lf 16376291444) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107185) (lf 936852087995236394) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2885787659) (lf 15033720928) (lf 2885787659) (lf 2885787659)) (node (lf 7852204083) (lf 136350717116456) (lf 7852204083) (lf 7852204083)) (node (lf 9150593986187708924056) (lf 7231862344203410636812) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905641107641) (lf 1062952878501363768) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5704491029) (lf 10200776728) (lf 5704491029) (lf 5704491029)) (node (lf 12953575611) (lf 136355548954736) (lf 12953575611) (lf 12953575611)) (node (lf 1925351) (lf 6494019607249497178132) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 1581215) (lf 900806791724777500) (lf 1581215) (lf 1581215)) (node (lf 99135164195684672269221896) (lf 122608164110348) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150634525732254580904) (lf 8560081973902582349860) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408207))) (node (node (node (lf 1409359877) (lf 1144021517937393688) (lf 1409359877) (lf 1409359877)) (node (lf 7315169293) (lf 10603823134) (lf 7315169293) (lf 7315169293)) (node (lf 9002984002601856041108) (lf 846766899026231304) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 8781451916583824146480) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1135009371618508858) (lf 1171471) (lf 1171471)) (node (lf 35737953443865) (lf 8855446054063609479208) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 6567833600744187363340) (lf 2056415) (lf 2056415)) (node (lf 17114833147) (lf 882809993186279486) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893319) (lf 8264852997332330070040) (lf 10268893319) (lf 10268893319)) (node (lf 1441187619047669808) (lf 8265042170506912530496) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 7010564470111323176980) (lf 15906709733) (lf 15906709733)) (lf 3391773)) (node (node (lf 335909) (lf 12482723868) (lf 335909) (lf 335909)) (node (lf 8560262142083443753096) (lf 1004396186398179364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 882808892064038948) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 131948911812636) (lf 13221666949) (lf 13221666949)) (node (lf 16040419471) (lf 864777994974527518) (lf 16040419471) (lf 16040419471)) (node (lf 2023641) (lf 96766150443016) (lf 2023641) (lf 2023641)) (node (lf 139104933028069) (lf 12617908272) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171597) (lf 1144024269602144328) (lf 1171597) (lf 1171597)) (node (lf 34638576050203) (lf 123158187999296) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 882808890453426188) (lf 6241820701) (lf 6241820701)) (node (lf 139105067180221) (lf 9003074061943710777406) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101715094446217) (lf 123155503644696) (lf 101715094446217) (lf 101715094446217)) (node (lf 1663171) (lf 927851479636213832) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 107762072190996) (lf 15638257863) (lf 15638257863)) (lf 3195179)) (node (node (lf 26940786663433) (lf 1116994970222805020) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028197523471) (lf 950363986791481392) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 130852890460196) (lf 69826572574799) (lf 69826572574799)) (lf 3309929))) (node (node (node (lf 9740061028098481635332) (lf 1135014319085289502) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1450153) (lf 9298086841542593069086) (lf 1450153) (lf 1450153)) (node (lf 6510288969) (lf 6051198665889813790732) (lf 6510288969) (lf 6510288969)) (node (lf 16712130803) (lf 9002839868166017318962) (lf 16712130803) (lf 16712130803))) (node (node (lf 1712305) (lf 1144030862041055299) (lf 1712305) (lf 1712305)) (node (lf 9224227824150620029082) (lf 16912449612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 846766899428884494) (lf 1843297) (lf 1843297)) (node (lf 14093884494345342271550) (lf 130857722298476) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 837756402512576650) (lf 9150449835259330035736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5302198343) (lf 9372026976508780085344) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404873) (lf 8707610890496253411364) (lf 132506789404873) (lf 132506789404873)) (lf 3440961)) (node (node (lf 101716168335525) (lf 1117002666804314140) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192783) (lf 122608298721342) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 114360350015526) (lf 1974385) (lf 1974385)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 10939990040) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 1135039055815114780) (lf 12550758539) (lf 12550758539)) (node (lf 1990867) (lf 6272523563778688778248) (lf 1990867) (lf 1990867)) (node (lf 132506789224625) (lf 8707718980185845383210) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476770955) (lf 16644333688) (lf 11476770955) (lf 11476770955)) (node (lf 3825508373) (lf 7379562412976084877352) (lf 3825508373) (lf 3825508373)) (node (lf 1007699) (lf 90169349013516) (lf 1007699) (lf 1007699)) (node (lf 1121531563521802424) (lf 104465953177656) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 83572884127876) (lf 927825091356753944) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200686117023) (lf 139654620758136) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 93468420816916) (lf 1925315) (lf 1925315)) (lf 3162383)) (node (node (lf 1843353) (lf 1008893184392282140) (lf 1843353) (lf 1843353)) (node (lf 128106595147913) (lf 14161117196) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 6789203550022498926628) (lf 7449976939) (lf 7449976939)) (lf 3539279))) (node (node (node (lf 2483134469) (lf 1335324) (lf 2483134469) (lf 2483134469)) (node (lf 12819243179) (lf 131951999451166) (lf 12819243179) (lf 12819243179)) (node (lf 729111) (lf 90169080578056) (lf 729111) (lf 729111)) (node (lf 8389566579) (lf 7010591507102250238000) (lf 8389566579) (lf 8389566579))) (node (node (lf 1216014781350232070) (lf 954870336271843392) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 106115288604825) (lf 12482871354) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728667) (lf 8707655913298387664908) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 1044942878306795588) (lf 17114816755) (lf 17114816755))) (node (node (lf 31337759285257) (lf 7379454317788934766616) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575613) (lf 1080969471202000960) (lf 12953575613) (lf 12953575613)) (node (lf 16443613413) (lf 97866467393556) (lf 16443613413) (lf 16443613413)) (lf 3522845)) (node (node (lf 125355399856260) (lf 13825064988) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053955576127045770) (lf 1062972118612672548) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 1071960076413943844) (lf 8389533805) (lf 8389533805)) (lf 3375457))) (node (node (node (lf 2617319431) (lf 136347495456796) (lf 2617319431) (lf 2617319431)) (node (lf 855780697633505422) (lf 8855301933377975222302) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728663) (lf 101164197019656) (lf 1728663) (lf 1728663)) (node (lf 9298276040563618513108) (lf 9002866888664269963312) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1450127) (lf 131954482479180) (lf 1450127) (lf 1450127)) (node (lf 105016045559987) (lf 139650862661696) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305045) (lf 1071960074803331084) (lf 15101305045) (lf 15101305045)) (node (lf 139104127525053) (lf 114362363281476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 8265069196502723313736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 8781695095570539806740) (lf 16577781927) (lf 16577781927)) (lf 3244337)) (node (node (lf 57727112241161) (lf 927847081589604380) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717199) (lf 950367285460631602) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503521126143666995278) (lf 6789194543922755797030) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3342703))) (node (node (node (lf 9740205152083657170948) (lf 878307491728326696) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1974449) (lf 9150593953745941037086) (lf 1974449) (lf 1974449)) (node (lf 5973286937) (lf 6789068428839538032652) (lf 5973286937) (lf 5973286937)) (node (lf 17114783975) (lf 8707718984583891894322) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 1135030259721961507) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472891) (lf 131955220676686) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585320401457348688) (lf 1062952875682791438) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555360443547838)) (node (node (lf 1279072873654468620) (lf 8265042148516679974936) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13490512007) (lf 1826899) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803301) (lf 6789167521225479897124) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)) (node (node (lf 128104984289447) (lf 123151745384476) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192777) (lf 1728700) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 846773498377797674) (lf 62129856913489) (lf 62129856913489)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 900827138058944536) (lf 1204363) (lf 1204363)) (node (lf 3288686605) (lf 1144052852273938460) (lf 3288686605) (lf 3288686605)) (node (lf 102762974726248130400632900) (lf 76974940848136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 9003074050948594499626) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11476885643) (lf 17046683683) (lf 11476885643) (lf 11476885643)) (node (lf 1387172460663029780) (lf 8265006128515753967656) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1007643) (lf 6567806579146423091212) (lf 1007643) (lf 1007643)) (node (lf 2056315) (lf 8707908139066776682552) (lf 2056315) (lf 2056315))) (node (node (lf 116558434312324) (lf 1116976278524887064) (lf 116558434312324) (lf 116558434312324)) (node (lf 17114325151) (lf 8265042167208377647162) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 7010555462912068419604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293455)) (node (node (lf 319523) (lf 1144001175226662940) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 950360686377500692) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 9002812838871671652388) (lf 16846266603) (lf 16846266603)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 109964249595932) (lf 9463472261) (lf 9463472261)) (node (lf 16040468647) (lf 7600896314765679738910) (lf 16040468647) (lf 16040468647)) (node (lf 778263) (lf 8560036922513145774088) (lf 778263) (lf 778263)) (node (lf 8121131109) (lf 8781478938181588418608) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892706443) (lf 1144021520621748288) (lf 13892706443) (lf 13892706443)) (node (lf 105565532782744) (lf 131953878499386) (lf 105565532782744) (lf 105565532782744)) (node (lf 9224371956932425629850) (lf 846774595876175884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16846250171) (lf 1071971073140834384) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573028832560988168) (lf 8264898033328603856920) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559225) (lf 8855365002464456196160) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 9002839851673342902292) (lf 16443547813) (lf 16443547813)) (lf 3473695)) (node (node (lf 15503532199) (lf 16643981340) (lf 15503532199) (lf 15503532199)) (node (lf 59928551661581) (lf 1062972119015325738) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 104464611000356) (lf 139104396091621) (lf 139104396091621)) (lf 3490145))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731336846) (lf 900806791993557022) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2023623) (lf 1044938476770623496) (lf 2023623) (lf 2023623)) (node (lf 1135041812513980628) (lf 9002947953457562779696) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11879424137) (lf 1008919579315667022) (lf 11879424137) (lf 11879424137)) (node (lf 103916399648923) (lf 131954818023496) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 7674728317161321299980) (lf 794719) (lf 794719)) (node (lf 1139548160517701820) (lf 134153572876356) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3959660571) (lf 8264979098121896673304) (lf 3959660571) (lf 3959660571)) (node (lf 125908377215173) (lf 9298239987019668127816) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 129752305074196) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)) (node (node (lf 31338833158153) (lf 1116998268757737500) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125265038) (lf 14966734898) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 846777896155938854) (lf 140203907735759) (lf 140203907735759)) (lf 3457393))) (node (node (node (lf 13490004101) (lf 12886237248) (lf 13490004101) (lf 13490004101)) (node (lf 3959840787) (lf 9298275992726942973982) (lf 3959840787) (lf 3959840787)) (node (lf 16711885013) (lf 81373255860236) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164280) (lf 8707908135768241799218) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7748434236364146507923) (lf 1117024662070427760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16912982202) (lf 131955623329876) (lf 16912982202) (lf 16912982202)) (node (lf 843877) (lf 6567779561946705330196) (lf 843877) (lf 843877)) (lf 3195139)) (node (node (lf 10551960982613777399830) (lf 8265069170114444247064) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 950360685572194312) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 8707628904894762926116) (lf 136904835899561) (lf 136904835899561)) (lf 3342661)) (node (node (lf 97318121808009) (lf 139646433067036) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448521) (lf 1098994320709419076) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695729) (lf 96768432144426) (lf 62129722695729) (lf 62129722695729)) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 1080971123154092056) (lf 1597587) (lf 1597587)) (node (lf 7315218445) (lf 8855193846986918133790) (lf 7315218445) (lf 7315218445)) (node (lf 134704470204565) (lf 81372987424776) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846348531) (lf 7010564485504485965872) (lf 16846348531) (lf 16846348531))) (node (node (lf 5167489035) (lf 900827140340645946) (lf 5167489035) (lf 5167489035)) (node (lf 4362543129) (lf 954855485617045544) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 8560054939110678544396) (lf 1810635) (lf 1810635)) (node (lf 8389615675) (lf 9003074058645175894072) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080563219) (lf 6862900447727854010392) (lf 2080563219) (lf 2080563219)) (node (lf 1441187619047669808) (lf 9150539925943575281722) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 9002803822876323872788) (lf 7047258149) (lf 7047258149)) (lf 3424537)) (node (node (lf 1368227) (lf 92364077334556) (lf 1368227) (lf 1368227)) (node (lf 7969930299079227113608) (lf 1062965520469164052) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 8707691955289546227748) (lf 16040943819) (lf 16040943819)) (lf 3539285))) (node (node (node (lf 10000375941) (lf 116553870237724) (lf 10000375941) (lf 10000375941)) (node (lf 12819194023) (lf 9150422816960100646942) (lf 12819194023) (lf 12819194023)) (node (lf 103367511432038938879508502) (lf 6567833598545164107784) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389566549) (lf 882808892869345328) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892837519) (lf 1008916280780783688) (lf 13892837519) (lf 13892837519)) (node (lf 1116998273120665752) (lf 109964048269376) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 8389402717) (lf 846777894411108364) (lf 8389402717) (lf 8389402717)) (node (lf 1711436586065690716) (lf 15839232108) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 101715094462613) (lf 109961363914776) (lf 101715094462613) (lf 101715094462613)) (node (lf 1597507) (lf 8855446067257749012544) (lf 1597507) (lf 1597507)) (node (lf 7986864231) (lf 12617678868) (lf 7986864231) (lf 7986864231)) (lf 3211559)) (node (node (lf 31338833174565) (lf 102259682131996) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939107644646129676) (lf 950360688256548912) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 138554573168874) (lf 8707908128071660404772) (lf 138554573168874) (lf 138554573168874)) (lf 3260771))) (node (node (node (lf 1122313) (lf 900827138461597726) (lf 1122313) (lf 1122313)) (node (lf 7583834161) (lf 1008893184392658974) (lf 7583834161) (lf 7583834161)) (node (lf 6510288981) (lf 114358336749576) (lf 6510288981) (lf 6510288981)) (node (lf 8121147495) (lf 129754184122416) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202701) (lf 1080980471888609364) (lf 14027202701) (lf 14027202701)) (node (lf 105015911211163) (lf 14227767372) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843423) (lf 129751768203276) (lf 1843423) (lf 1843423)) (node (lf 69826975227967) (lf 134154378182736) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10671579283) (lf 864774696439644184) (lf 10671579283) (lf 10671579283)) (node (lf 1026930679425286276) (lf 1135030259721961548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807456308923179341512744) (lf 6789149506826970382372) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277119)) (node (node (lf 57728186064937) (lf 927851479636181020) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412365) (lf 1062965522885083192) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943823) (lf 936852087726800934) (lf 16040943823) (lf 16040943823)) (lf 3277175))) (node (node (node (lf 13490266249) (lf 13826023502) (lf 13490266249) (lf 13490266249)) (node (lf 1089973376418857106) (lf 11274911784) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101272217) (lf 6567779557548658819084) (lf 15101272217) (lf 15101272217)) (node (lf 136905775554793) (lf 129754318340146) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946361877) (lf 1135043458626453624) (lf 1946361877) (lf 1946361877)) (node (lf 69823350956091) (lf 131956428636256) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 8707601874500905631764) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 9298239960631389061144) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 1004396184787566604) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835670185) (lf 6789194542823244169252) (lf 136904835670185) (lf 136904835670185)) (lf 3391821)) (node (node (lf 128104447385737) (lf 1117005965339246620) (lf 128104447385737) (lf 128104447385737)) (node (lf 132506252353737) (lf 15570108499) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 846777896424374314) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p27485 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40481b504b8a6e145a824c6351eed411e0ab90069edb11a477786391ed9404e26b84bf0d32404a7abc1351eae19e2822c107098e18e47bd50438fe61f8a820c72d0f721fda81fc4c70202046c7c3503d8d3e40ee31a86bc9e033c040bb501d89c6407281cc4a109460b9a81bc633083540d626684710c663eea819c65d05fe3e7a818c1771ece0c9a817c0f902d93dc626b8f71202940b62b087e2a05718e433c50298cba3e227bbc4d708d212fc7bb47598fe61d62813c7e30cf140962ee90228f431ff43d0843ea04719b43378516884b11e4212502189be0ffc23d84f48edb1dbc3b6501f90061e2e3ec878aa03b1a9c377501b88ae0e8a80cc1010269405e31a8678a02b11a426084eca0271b8c7d584eca02311b4807c5590cf54036149813289d3119c1f784e8a0170ff41eb50098ade401428b4ff985de3fe2803c0ff02d940162da86ab0da1400e29681aa9ebf05b47af87fa9f93134c2124fa189823e82398c7630ed61ff43dc87310f6e3f240bb4f4788163d1a800cfa102361eec0bb873b8ede1cea7ffc4c108d63e8409a87b30e3f1f9c38f4ffd8cd6199c28b4ffb8fe61fc435f4ff98d5a1b527fbc7630ed61ff43dc87310f6e05dc24684ec9ed33da40bb4fb189b613047d84fb59f6a1cc27fac6b10d5e145a7f9c03f021e3fc600b80a49fdf149c2c24f2b88163caa7f6c40b08493fae25f84d70ec61ebc3f7832509de17e435f4fe9813605ba7f3c40b08413f963dc87b69fc716543018f549fc303c413c4fb188d63ec42764fdf82ae05b27eec16d1fb73dbc38e4f6382a2046c7b181769e073c0c09a4fd982363e4a7ebc2fb06493f5627183171fa717643794fd18d661a9c17a4fcf89c60c5c3774fcd89a21b527e5c7310ffa1d8c1924f198a86149c78c4fc9885e13b27e3ce6d1b6634fc1418fc5828a3a2a7e1c6430c963f062ee8fbf8bc2145a7dec5d90dd93eee0808f7b88123dea7dcc5290cad3ede34f86bc9f03136c7c04fb58ffa1eba7c0c4ed0f5e1ff439887fb1f013e6626d8f989f0713347c14f8788ca10247c34fb39dde3ec61918faf8f6e1ee43b54fad890215e43494fab8f5e3ea63fe87fa9f4f1ebc7774fa58422145a7c1c3011f053e8e2bc86149f4311ac2764f9f8dc61fec3fe8f9d8ec60c8a7cdc30109ba3e6625f8f651f121fc421687f30f6213b27cbc36b07493e563f987f09f27137417e815d02ed3e463fa879908351e5e3ce87b90fee1af23bcc7970fe61de27c7c6bd1e1a3bba3ccc7e70f313e362638f8b8812117c20d85631ddd3e2626d86991eca1b8c3f887f30ffd3e1e20d81351f0b1e5c3f9871c9f07136c34c8f650fe21fcc39987ff1f0305dc21e86e29eff0c4c3774f7d8d6619a427183090ddd3dee20d87990fce1ca40b64f798a861bb27bbc6bd09da3c3678687f09eeb102c325859f0a2d3dce32086470a2d1ce63dc87389ee33c3c0b64f6f8fe61c9a7b6c6791ed71edc3dc87e89ed30c8c7b3c7310ffa1d8a7b2c6990d793d8e0b68f618e623d7e3fe87249ebb11dc3474f5b855611c409b473d80d6154639e87eb0e01153e2a8854f08b901760cf855100b909fe286851101ea09fa7acc03f01493d5e3f487218f721c827aac5270b793d460d08f509ea7166c7a8c08f04253d3e365852f0b813d3604b84b69e97182c293854903de160a7a4c5350ca113ce222844709e53d1e26784249e8b12042bf8690985300fc0528c2905f13d0e77580a49e83068c30e827c8eeb1eb43ba4f3f8d960be20f6c1ed03710dbe1b780209e7b0d0420a83529827068c6094f198c06161202ec05d03711a560238f188d1b1a3422386948f8b1f743e24f3382ca058c010470b8fda1c2a37bc6f7000930a636786c71dd51c8e799826286ab0d04291841506a91bfe0ce8c288db31bfc39146d38da6128436c436386860d8a79dc05d08b93ce60ce804103513c860ce8f208b8706742e14f378fd61cf279ac5970b3212da799c73d0fd61d32798c19d0c3a14dc0d7800b04f91d1e3f687469e5f0d0c024853906bd3cb61a180490a720d82795c477084d1d163f587449e53166c2de470d8e1a1dce3ee87729e4f187413f4f25833a012429c81ac9e47169404c82129e4314dc30e827f001606ba2e1c27904f6002c28081ae8b7f16fc27f85c28363066402881b09e3f1ff43984f1d8a621b422c5c2a9055624b21d3c04f074d13ce26f84f30dda12c41e845898b1613f42c44c2b839206f46154f0989c23c2278dc3950716117235bc59f0bc9187e22e84b70c3e145c35886708d6b1adc35a8516874f14f40d943a1874e11141d04f198686107c29a83628b3f167c2ce84b69e2f120c0a645638f6215863f9879689ef158c27b85609e2b131c20c816b1e271e643f387289e2313040b584eb1e1f1c9c786c7f30f613c2e57f85ad16051e361d483ba8dd3138c22e86e9096d1bf637e878c886f10f421b86e29e130dac1eb4f078d661bc2782cc31188207346224f038e621ff438d4f018dc63bfe39c87b910093bf60ab82c89df7169425b42e585b2025c10942e385ca12d41714ef98a76164c2e74ef78252057c0bf4ef58a521602779c2a106453bc622b844701020e8a777c4d708be12ec2764eed92960a7c5654eeb811a024425b4c878a2213fc614c045035d304e078827c805f30a40178029182530a664380251851) (q (ReplayFast.packedGroup 6 0x428c36a47a78cba404a2aec55d0f4e1f0a877c03d06b943b629785baa1d711f427a50e981820f520bac11b02a205d2873c5db07a943962b18416a1c71b1c25b50e1898213b40a887af1e3e05d2860c07f21813eae7d584eca18312042bf90c0a1bf15843d884ec8f370d2c84683b90f021e6a86ed08d0ac2436e3d884ea9f43130c1a58fa121191bf61e485fd0dfa1f6a86cc6990dc5435e83786bca1ab0c5c80c4fbb890215fc7dd83a2a1a71fd435e46598a6a0d7a329c6590a02194a813c4650c66131420d8f870ac210f481350d189d6158c20d50cf825203da866c4cb02023c141a58f7a8df71bec3d450cb8bd20f22864c4cd1f6d422e04780a4a02b1ef480a908b0692189c21450c7809214e40d750919ed613c2845c5590cf940563bd87bd0ab20e1421c867aa0171a9c376500787520f227ffcf6f0f7d3fde26090c29f77115c3484f8f8772124c35f4f8b808e0d7a7bdcf8521193dd62e383c88ccb14ac1ad44fb8cca13ea7b1c36b07393c5601c803d08453c462508fe6985703e421347fd8a5e14c4345845707391fce26784f48fdb0f842d6877d87720f2409c877c8fd7190c7ba4421881610823f3c29f21151f962638f7a8fbf12fc7c744d789ae3ffa3eec4d71fed1f6626e8f628f9f131c7dd473189ae1cc23e6c4091e291f2e26b8f108f93057484847c189763e2a3dfc4cd200d1386270900a8f73135c80a41ed833e07b23b7c1c718550e9e0e783a682f313740bc44f189ae13c2106c19904190d461a0835086a70d041a9434f86820d3a1e5c4d90795106e204841a882f102420b44ef89ae13ba371c4db0dc505d626e817482f713740bd46e589b61b92370c4db0dc10f2626c83c8879b13641e647558ede1d5224cc7b909311be63dc86f88e5b1ee439640058fba0012382c7dd0e091e9e3f687a68def1fb437b47718fda1dc23c0c7d90f011d2e3ec874a887f1f9c21f47bd8fce1f923a9c7e70ea51e8e3f987a28eff1fcc3bf47a58ffa1e923abc7fd0ead1d863b087ce8f5b1d843e447938ec21e4a3bbc7610eed1c5e3d687168e0f1eb438346658f9a19923afc7cd0ebd1eae3f587ca8e1f1fac38746658fbe199227dc7bf09f51ea63e084fa8f4f1ef427d44998f5612623d2c7a709311e8e3d48498887f1e8c21f46f98f4a10fa002c6f90009431629e81b3832e06ca274c4d709d105de26e8176a18711ac275c4d709d51b9e26d86e69ef3138c7bc50658d4e41927f0c1a31fc10d5601a83549e4f068c7934f0789c63c1a0d7c19d035d0d6e1a1835a86c30d0c1b04625881e1892172c1a105c903de20880f6835706740d541ad833a06b20d4c19d035106e60cf81b889eb137c27a4429881610a2211c40b0845109e2058426875f0d1c1d7435d86860d721afc34306bd0f4e27083d286eb0d141ba42138342084a1eac4e107a90f4627083d087af13841eb43d989c20f6237ac4e30de91bb627186ec8de3138c378428183460a0213ec1a304f909e60d1827884f7068c13d46ef89c61bba379c4e30de5406635390189ea706847a94f2383423c8a77bc4e51ded4026347868d20ba199c804417f89ca05fa7e9c4e305f63f4a860c36b07ee0e9285fc4810af21a2a7bcc66f1ef1421e0819086a17b0a4c14a8d9a9f2318fc7c850bb899a3f7a857c63f215d3e4620484cd1f2142e63c287f6a16f05440b650b58b8a17f2859c6691efd42c634c84cd0d793e4635e81071f213dfe27186b31efd3e863bc83848173135c7d040b3816602e4010503788e2133481b50af899a3dea276c4d709d942b634f8f76a1573f7409847f18cba1a6426686350fe142a623186330fe319e43f187f30fe21af2853c4dd023605da3ebc4c702023f7a3b4c4e30ece1da43f387d90fca1f5c33d86010cb61714376438987c60e22801c19d2005429607c8feca1471aac35485168ef71f9c3bd4419881204047ef8f130831427e2db909ea1431eec7ef872f8ede1cba84fc5b50a2d42762689020a1371a9c7de508f8d4e423a819c4db0d4a40ca3fdc7fd09b61fec371508f89c617648474fbd89c63ef284cc6a7212f138c3348fbca12b1304352815706063e067c09093885e10b4780509188d21a941818f80a11f0c5c378508d88121062210c42106ae16f2845c0ff20d60ca2844c0ff098e421e31c8f86a10b137c20284f4a063137481850839ede1d92840c59520450e261b38388a0ff1f943f387d49f9311dc7e4507d8d26151c22e507b8cd21a3a83cc10702d93dee0838f7a8df700143d686fa8f3b1ab43ce507789820544800c4dd200141d62938516a0e7046c09a44258816134c212507186020c8a3cec31320c91c9e3d887f30e4e05ba3c2c7b90f3904e63fe8784826304e42178130a0cb138c832506f892e122c0b6506d851a05b2835c1350e3e1d9a7e4c40b1f9141a62048463020e18e4263841aa0cf135c80a8faf1de541962ec86f0a0c71f643eb50618892116c347505f896e40141d7505d8cd61594345505b88ba1a2c2bc8374a033138c33486ee9f9319247e44f0588ca40620f1cdd303c63c123dbc7b70f721dac194505987ea3c2282bc10102d93da626e8f68a0ab3d9433c9043a0861fc27b3c2fd02360c8c7b38f92a0a73e543b25051899a413e07f9007209b3f6c09a4f0189b63c027abc4711ead40b681686789f3f136c7cf50378812) (ReplayFast.packedGroup 6 0x88c6b64d23888e05c49209023002a48da67bcd231a5a365c1498cf69a5b0a441478d2c9a47399c69182951b1d4916223921b1fce14c49205243a48631fc10a8ca6a487086c10b8d7ca483007400f9022a47f325c6f582211ad948f629981aaa47700fc08a4171801a003c811416982d212340b852398a8a19c291bc10f00420d0c211523588d213b2919c4bd09d548c60228428a45f01140248422a45b0d5c1d1522b8b8a3c1a914c0a102dd424617d9076a01f11a41f79091201d47368e687b0a44f15a42ea8614a44b12fc275522388e204d2910c4930791487e3de9010a43b14bc328521b9fce486c7f6462384f6188c31086eea437011c08752198942128c174521789a6407435384470de23fb42ee864d20454856201857d0749484e1d6802089670f5c1ea8459096605fa908c599075d483e23a83a4a41b141c2c0520b807e010c21152058a4e081a05ac0b501760082038c07500e20082812c6ef204a1bc2901d0c7040d46d6280827a8f1b0d2c25d878d0efe436a4bdc2231ae50abe90191b5055e064c1cc920512f618e425d8103083615843f1879f0db2440a4bdc2af12f6241a904c50d0ca9477603f91dca40f091c0bf520592f626c2901c97b056226da900c63f0f81437e25d90dea19f057c86751d58cf2410c36051b592f629be0c989b292f746d44bd8a6f03260abc14d91baa09f054482751bb928e2bd48ea903ea36b46d426082af032625ec1cc84ed0f6215848348944a36b29bc14d811b236125ee53782b1055e0a6c4bd91b51296046c26b51b58562064c5804a6fa4020abc15891bb12f6064c14d818714de46d426b5201a3760abc158894aa3770ccc19b91baa3ff157c03591fb8e0e1f1a8f2c7b10171413607f84c1209a411a8ddd1e5055e46ec8fd51fd87be471e1d483cca37746ec157819323ca0ac414d83990c72131c083911b1ab2196c80e8652a3770a6c1578193073247948fd8639020e47f44a391bb238d47f683485610fc61e7c36c81070c720e6488151fb928a47e607f8d3e9eaf189c7ab51f788c641128fac4b10de145be2e386e682c7058c13e50cba03a1a9c33686d522de1b5a4bdc97b140a040c48b497b81fe041c4bd4f7587d60ea41b38f748f370fac1d490cb0f3525b6231846d12d947ce08d8982a3e319744dd46f98df219ea8f7c30f0ddd47b60a890a6a3d71ef433d51e98b5a1a7c35f502da05a105a8f3c50d0b7947961578112a3c718d485651e189321fda3cbc797083532c6658821b1be9477e2d986bea3bb15f420183a09bdf47748f091df1bdd478610a82211935477e10d8caaa3bb36046b882171905328e10a82211945476e076812aa3b301148ebc537035d475631c8af4873311a41cc4f0382363c0c85351d3891613b21ccc46308e225e21c6c399071a11728e8c5470a8a11728e7c4bb083547363bf83bca34714a48d151cb9d8639b41458db2a39314cc0d751c78976446a8e2c6390986446a8e1c34b211942e685c8f64a383410c7b251bf8cba2bf28dec6791ed73dac27551bb8cba253a8dcc65d160946de23887bd0e3e19ec21e8134a36b046c51851b382ae13340b750b7898242da8ccc4c123321ee28d8c0ff09ad46be0ab816ea35b1c7c78251ab8ff61eba7dac72d0eb9158e2b19068822f3ed48c34113822e002c089429788361e7c3aa8296a35312042bc839ca2e3131c8cc8eee86131a9c177830922e23fe28d3d0c91f2a1cca8d2c7a50e49468e29386d2a3431a647c8519fa176467678780b8a337040426380b923331ec47b790b6a32f0fe48cac5db0c29464e01e8362a3230d1c25b511d8c6a44728c7c5d90de546362ec8f06a31709b48c4c3070679461e25d84eaa30b18fc7db518386963ab28c0c30d0bc61bca8bfc5431fe945f622d817ea2f71bbc379907b0d261ac435785430a52145a8bcc15d06061a947c051778a6645d602081aea2e7197433c51718dae14bc80e90810de145be2978654a2db14bc2ca8516a2d71ea43ba8350855b0ab42ad867ca2d315fc349511982ba44628b3c1d31c75459672984151a41458e2bd868ca2c33fb47f386d1021a457e298835ea2bb05440bb515b86ea117237cc6f90fd1456629a835aa2af42dc8aacf0f09d9454e7f284eca2a31ef433c514f8d661bd28a6c36b07a1452e3d890d79ede3e5486b51498fee3f94277514787521e928a2c04306b9450e1b39006a28312142bd82b50d25437625d845f07d20d2c86e513f8af60ad434650dfa1be106a89ec0b302fd16462c887a4a277176c27051399f6a13aa89bc6a7226b19a43765133888a11640a651318aee145a897c485056a0532896c53906c544ae3c587b4a2530f7c80351278b8a1bd2892c5e10bba3dca891c5950b7944861a486271fcd447e22b83d8a23b0a9433c511ba05a106a88cc303214d445e021835ea22b176c1e8501f8792407c37051138bb21bd2888c627082d443e26281030c7e106a886c4750c960d5c7f34fcf8d4e3f3a885c57f0aee0d7a884c69921ff197487f5107862e441635986ee8e6f1e2c39b4f8782063e1a881c2a5026a440621e8678a1ff171c37050fd8aaa0e8a7c2cf85026143ee24b86e28fe711cc3f950f988e20a943f850f78d3243d632e86e0a1e7005c08747798ef2105a852c65d0dc5167e31390a4879f167c1e783aea1e30dac1e947c3a0ba))) (q (q (ReplayFast.packedGroup 6 0x188a826c03b209925b6238896ca56f11f483d510f88ca443a93dc47324f543ae26890eaa56b1a9417f90a4a567118c7c85171820e45c294dc69906023e02909c2c90eba1d6439c87ff25350dce1eb83d506e6484a958c3e306ce0f221e7cf1f09ba1a7c7c9815d086a1e9204ac4b7012a0f3a82ac65d20a91df61d4877c8fdb0ea426487ec9f2342bc24b8f9087970ea41e552af881a0d14242866908b94ab6186817091c718e431a88e2a55701ec2c247978c7e1e5a954c473099e3f9a953c0c107a5160e1a183450a16140c23d8401073a0e7c03f8582a54b18cc77252a3856619a45ad52a18686144c28184790ca23f9a94fc46108da238294ec2b3090a41ea680ccf71a6e0a0c68041f783ee06b2942c8210ab2205a8dec4bd2379434686888ea9843100c944476f98424a143b78d6503a630da6b8cd711c0d4a6e0ae929986064a5e3719295887a05da949d2911c02088c6f65291842a087471a528f8d5a1b5a946c6ad096d4a2e1a180f901fe108c23c881491930f6c8d488bb91920f7c1f488ba919323241f188b8a39b12f41ef83a9239a461a944c343068a01f4241839ea50f0f748c14cc19952330410c8c98a50b30846228d870382374a8d4c343068a46a2393c4bb0e4e461a941c1f917154a0623b8422a4ff3fdc787cf0f208d045e08b8176a4fb02840b45223915a0d2c4574fa1843a089c6ff8f51197d3d8e1559222875b02dc1d683d28f370d9c265846f069604048468fa10f2a04e43cd43f587ea3d8a93dc4cf0845107e20f8360a4f3476c0768007021d44c62b691308f9f11943e7459d8a86167428b46c188fa19a48bd46bb8d76122c3604bc58b5e17fa5dac48b092e40025d5cbc517562ed293bc3071ea549d60218bb78a620d8a5d7c5d50ba2145a1d3c24b0411065e0cb83a6975708545d54ba78082432a5c5c52d008206b25bfcba716fe08745c54ba78436089c5db4b7d96fa2e9c10f8bae97232eec10d8b90970f2e1c5d58221178949ce5e68b91042e2eea938c15d214d1e36236878c83e714b40ff803b035901560f98054a4df1614936c5070b7915362a681b8a4d705140ca5269959e0c0c55540558a9201540dc4ef987863be2933c04d00cd498e272926324cb0c0417f8a20a4c7138c2728abd05fa28d2930c2fd14f506ce02781b2a4bf17c429d855ea4bb01440d9c5410365431602890c4a4b705340ca518788be461a92cca9715260f7c54852578abe37e63d6874296b71214349470d851e36c2018c03106a21c340514b518eee1c221e5c36707c60f2a09ec13d16960f8c5ad4b4787da2d1a5a4c3e107ca2d225a3c3e707de2d1a09ec3df07d22d42029c053027a37e2912c47709a619247f351bb88ce0f8c275501d88ce4892722c46709e1200e1f385c70f161b84216843909d644ac1e4478b900620143c58fe5079210ac2754d81995636041138e44872f00f4295839706bd32de2cd8c318a6616f2311c041014917764258559106d05c680e866d2032177461886d302e2188c28186a70dae134c32a46078c0e16f2618d06502e2188c44681710c46143c28185e70b7905c60d085dd034606740b88cb70033003400c80a48c47177480c826b0c4646ea612c5310a6a1b4a3c6c3e90f19308661281d5039207846104c25984a076c0e18c30a483495c7234c25a482309292bcdb30442334292ac5370ca9188e26986229bf300e40414cb79b2237e410d8cb69c1349546d94d719b52086c6644c9b9c1235c464d821d190535c610f8d709c1333346d6821b1c1146f623483ed2379485e00d800f014943464768559117d432e29981ac91af235c86588c107da22e2865c3ef07d2233a46bc8eb117e0f9446b4d2388be4342184c2c31c19045e22f811682e309d42ee901d089a111c35386f12032138c184921721961b5c57885951a4605c492b826b1e8637ba92bc6a70de2177436b85950342084c00d8622a4ab3344929c21b1c1949162ac8ebca46f14dc0d5521789a6177480c92168eab18e43aa4d71844e35c290bc26b23770cf40c69081855e0af2311c5dd203a111c35386f12032432c36b8af121010c262ee901d088e1a9c378901905c640e40d085a121960c2431183430466108c0a2833c9a4716542998171035d188e22386a709a62bc469145dd85de188c19b83390bba3c767158e3b050e0a141418e611a4247646c64af189a6193478e8fe68bbb1a9c378901d20322bc40c98b01110e22244d985dd031a061c9228947145a0a948dd4d23a48a006c69150db82ae1f92578d21715e21a9c3789019246d2bc617786a70de2406490b89b7157213040c685e312962bc4235904707ce3dbc86d5217a03a196c35386f1242e20cc417818d0bba241c92282a51eda26c290bc46905de130427687b11ede1584834921702a2055c0c38a20a42f05b40b780f901fe085c1109251242e06344085251833a06846bd5217831a485c4a24755a0d2041c3cf87550531370e6bc8dc30432362a927cc8d1b8608946c5524d85163562925cd8d191e08946e252499c060a0c6bd4e119c22491e72882150432085c6db8ec922ee33527b5cf6b0cf5491626986a72046193492286d0a483073c6ae52378bb22c1a826c1f70351399e7158d99044639fa6cbc46b209934b66968d971c4a08546ca4d97843208746be4d6d802e0452696cdfb1bd6) (ReplayFast.packedGroup 6 0x4b9c19e535188d215648a983ef0f664d4480a5025862640929d0d18b053641ca9cfc0dd01b6185a1b8c37109c144ee1b5913aa6cf13049b384eaa71f0fbc9c7539d87ce2c922b1c5631ddd455e07c9156a73715542fe53998b8e273a9cbc1010835422608d9088a72b040485b5089854a422200ec00d003a043a9c9c0a115814e463139172a03f0fac7ba85c707520d9c3c4901f091e10fa9c7c3e3166d4df67cf937d06454e360228114919b0d2c4664ef59ef2160477a86d0a7170aac4a3441f808e107a9c4c25f06494b5e1f7846d09a640528a9c3ef09e142963f090a50fd11d0e3b087428cb3108c32c8feca2a30d9c72287af027244a238dc71b06453d6e8a9876a8e373da48a887668cf701140d4437b8556046c23684dd0cba4b5c1808f010fc21c6c853848f0cf63d6c1bd8734a7074e0c7795387860226ea9c1c46927054de69bc87baa70b40bc7f653838ec61dac852cfa91fca42929c0c65d1ed94dfe07c8fdf09962b829bec7651ede41ba9bdc4c126ed4de63b685d6a4cb0c0493253778e620c8a9bac1511ed14dce3138f46a6e3071c0d9536f898e3c140808fdca6db3c7c7c9536b86d60f5a9b4c103140d44ee060913aa6cf1ec47b790b6a6670d24999425184a2095402cc05903714d96298852f1fcd4d8e07c90b69f7b12847de5041899a410298dc457088e15f498d50418b6648a482086bea6c3100c1d2535f8b360b929aec5a91982087c1128deca65f13149975001897e40029adc55912154d6608d894ca14b474c8525357a10648a626592289553097c12d8aa8a427057490946378c6e0c8a9aac0a112814d4e48382ab1ece269a9a8c0f9236d4cd699a87b0a69f086435f4fcb9dd60eba2ebc25f065113ce7e5817687f313cc2eb83f9093e12841e884570dd9450e1ee9142a68f1ebc9a38f00a69b11a496f534b898a3eda9a4c2ab1e054d1e24684eca6631a5c7bb52df897e13b28f5c63505420c8c3b387bd22024b7c2468f68a20310bc8804bc584be2f1231bc6371ed1454621e91eaa0230bf455d4f4988463d247f64f8f89923e3a3c7c4030c2d18de3b3842f266118ae397878e870b156423687bd070a10e4808410584c20ca204ec4cb02a20a8432e830122a219f47798f9f0c5618dc08f81210ec61d943b386a31f523dbc3de86e702da05bc33d853b020a027437d534188c618e49a053459fba3d8a9a1c5ad14114d060a887e4a67f0bf4779533d8a620d6a190c25b06414546180865d25ba0c8c21791510ecd477e26491dea67739c46a182891b6d4ce6150815d05fa4ce42178f68a6730bf40ae82a11de63da49988766a66f16941d753318f7a44021dfd331077d4636189918c9e8f11cc7a3436f868a0dba99acf950d750dee1bd843ea2431714803467d8cba4b721c2c7bd0ef619f4890838489e7175c1fc84f309e94cce3f1877f07714cc61a4862725514cbe0818796a65b08546d945818a4e1602995c30116094ca60cb804f0e794c9e17e8ab4a64b096c194532386463da4990c765092e3fea98fc64d1fd94b5678f8fa925a94c761fb8f08a63701fc1d247d58bfa1bf43ea843923d541fe33b907f0bf910c61d481390f4a10c4803531985563d9a98bcd9b1cc60a2469853158a06144c32853138a9e06e2338c50b0a2619c496553118a06142c2c0511b88c6446a987cbb3174a0a245eb530d9f521b9a896c04922594c2e612835aa61301140d65307808a4722982c5050a2216f2981c4731e8e196493d53018d5a0bac17392770dad479e28091e6a5ff3c8c25b52fd8b36084a97dc20b0406152477a52f981e20b9a97bc5ad1d414bc627f850d0ca13a76978921c9d2f38d474b85f11d393a8e71d8ea30be23a6a97ac443096d4bce297853108514bc6280850d0b712d4e231846d16a51d4e1ef923285331d4c14c52ef8a6e06b2976c3fd0bb643a28e2c2a523894bae0498256a1cb11a425e863921c94ba67868fb6a5cf0a6c33c518f861a463a972c88b111a00821d6c36b07594b8e0608256a5c30d2c76750e587d20d2c87284eaa57314dc3285031854a40c2904c4ff2411108623a8420a087410c33b526585fa2af2521d2652572290a96fc3231ed21d9424b8f95207540c68e2843d2061421e180908725af3c7c7d492d6a5bb0c047b484971f3d421e1558f9ca063130c84343278cba0c0419390310ec6125c3fd52db8c6a4b662d686baa5af0c0496ad0a5092e429a969cf1f1f5205e424b90a4a5a311c4155867aa59f18d431c8b3ca59b084c27f81aea5970d14206845c9d2339741ef89de9cbb0f741f489fa9c2f07f41c8804a9beb3a4475083b71989370e6e18df50446085470b4df59cba08746fa52c9824603da963d23d035614dc36852c59d4a34e420a8e90a5730bf495c52c384b62a0a815c463205520f620484c30f451de641e8841004101be419882f004101b63bc8384800301b4000806e8cef19dc216867ca583215c42c8020a05b11b4261834b0c7240b27e7c4471f9d43c61fb90f0a57f1a9c3779025088e2bc295ec5ad0ab20fac1d483670df94716238810323894aee17f89ba87af03042f183d6a387130c8e152b985fe28d28f4c4c923d10ab623882ac8ffb149c3fe47df8c7e1f7a09ecb4702792d261f38b489a4712ec691470d85261c327c1c1511f054abe27192ae883f14d420f4623811e)) (q (ReplayFast.packedGroup 6 0xad454290791ede1d94190546f8d4e26d489a946ea8e3519c4da888b111a51b4a37d067160d51b68929136a8cf26d40a882fb2032519c58340b7945e02dc4da8151024f117c85740b7959251ac51789b502a202dc17d8e4d229e178c5778ae307be50ec9ee40b795ee11e44da84c102a21cc4191832505360964a3687331e3e3dbc3d7816f27be4f7404d846707b62b5c03e8ae32266053407483df073e049c0918aef06b202dc972546d936a13040a8873106460a6c57b847922ba04640a6807b053a2a12a1dd43b0f6151ae5178669160e51a64da815128cf1ee43d88f6f24522b8aa32c07b0299518e14f81031e050c9e08d82ab064d51862d98ae2a8bf131c7268574a8bb12041d253098a6e4c22373c65d0dcd00be015802ea8b70c5480c5459862e030c37a84b1096a0f6422c817ea05313143199028a8af0fa48c35455828a3d1a7c2c2a7020201947c2511b8c720a9488d4f4d9e46166c7a68212a8a70bf455c52cf850639f253bc1a303420bb2535c40f0501238e471945294d329ac53b863f14d129ae31a863914d5393617e8ab69c93392472685e91c953f2e7e584b69ad7087c6b54b45a59e2d1431f8b3aa8a7238431f88fea8a3067c0d08252a057197481545898602054434c8f9f0a8b10f47b443618a8a474478d836108ee1622a27ce8b1b6606fc6f150bda17a34c26c8d44f050e0a446c8544f9b360a2c73150bda17a3a22a26c1f920054fa69f4852925394db60a890af20f210bc9b68724a0f3131c83c5169890a0ad48b4544b8296050422e544982723ea480384390dc14e9e26693a6a82b505491454479f2a4ea28cfc0ff233d511626687d0a8871a7c77e5441a8820cb41958e3aa8833a3c19a8e508f4f11a43d34f5b9eb60c9295ac29d020943ee15a8f449f5711a47d592b48fbb1d8c3ee87311f5210b487d543f9d7e36cc10e8e0ca127424c94c87aea87b0aac819543b9ede48a278acf150cb148ce1ef9233228e1ebaa1cc0bd02fd45ae1a0916aa86f0c1c10954358cd21bcaa19d2f308523fb423a9116a8630ec41bf83509cd717ac1e183f280b701740dc805b08b936c67358cfb1b620a346c84e6b9cd634941458d3c9cd70a541448e6a8e9302bc38b8748a85f0c043ec542d880211ec27a430f861e05c2a15c5db0c2550a62d684cd0d323dd47fd87869f0b3e148e15427a84e0a3c1448e68a84f34e41418d2ea84b07040e98dd4a84736cc69f82891cd9508662d83811d61507e1d583d8a83b17c42fb8ee6a83703bc0b354198b0622224f6c4bb097a13044f65417899613345af4f6b88d23daaa0ac4970d7d504e7b787b109dd504679281ad0a5a0e8a9b3c46926cd481e18a8161220a3c1c22d9206a81f14741c0800116a32d441a8540d8a5a06b208ac41108160452871c6cf21c5502e30e827aa8130134a03c02500d545f628e819706a21dc439f43538a4a1dc41a94caba0d2041c3cf872f02d1320e6558c82812b02548be52eba5d6084a2d1c5a3042550167358db105063a22a01d39d17a91fee34c830102a213cc192843d0ff5500623484f09dff0c0434c86e51dfe429a9ffc4c50ae94dce07c9372a76f19ac33385171ee64eda6d6c4850d1d367632b92810ca1360616a93ef0502005c9664cf99afe36740e48d5e999b33e41468da0995732ac6c08221199932ae11382231955320e6d68c831b014ff62a7915a9f9b1a9c7e653fb86360a8477647db975e18423e8c0ff0fb112263e887db02723f9427784f1091210ac1e4514789b212f48a353f989a61a9c36853f79ab23a941478dc8a7eb03bc08753f38816103c32b53f18016001c13e850903710d4e0818352a7df002c00482d50426143414053ed804a14641db838106a14fae0838c70a7d30acc5ad53e78cd245029f2c30127c70a7c19153e182023c0a9efc4c109d915d608087d882f30c040bc431f853a0c7a2b5c5750ad63fd2849c15d0d4a424c27841799f523c7c0bc53dd897e13ba932c7b11f2a12fc9d45081a1020aea521d26514851ff624087fca39f117c8e7441788be105a98dc40326352d4e2348b52a38711848e1505ba0ba416a82fd19120bd40562369014a20711c4881516189a6458294dc4bf2535433623290cc8f370f843cd518f8cd2463a88fd11f0de54ba625f92e925bd4f6e30e86569e1b12fc786529982ba3ea478f86a525314f661899018a7af0c0457e53d58bc64f2a0bdc56f0d2105e60bc817b092e10da9e9c1031a454f4624085790d161a3498d82b6a79f406457c53cd8b8a4f2e189914ea7930f9c5e253c78af61a4a3fdc7fb0ec54f1678f8fa90dca1b9c24b9294a3a714dc32b47dd86021d8c3b587dd1f523f948e984369907089464153c38cd61a4a3cbc4bf08be1e5a9e0c52d0dfd4efe0db8208a77b15ac34953bb8d321afa806d00d026d4ee61118db2a73b1044207827c816b09bc05a538fa73a4e3c594539d87de4e7205ac0b501d14ede2b7868ca76b046c0bd53b18ece175a9a3c2a51279429623490a4976b2ed408d84690cba4b549a3536b87ee4daa1d6c3f7075942d62aa90b48ae315c49d853b3897e40f29d8c5670a2d46462069190a61b4c343d753af9af6371410f8c8ea75b140c2898654a757103c32a4f0d9e1a1afa20bc4bb082d4ea634f93a78b5e1afa9d2c5af1d7d405e1509016a74715f41ce52e78f7a) (ReplayFast.packedGroup 6 0x4b2a6f8c461215d129e25684a708b90e262338388995b32b4110821b1be132b665682151939532e35694caa99f130493f4f87854a3e1aa66c471054a5252a65d0390dad48be917940ca993134c7f354c781421c9aa62c4d109e91d862c78760a98711f434554c18d763ac41db8cd0a29702e407f914aa7b714dc9ed54bf85aa4b32654c1fb25dd32666548c81042a32623e1c7c306864892a5ed2df085a43623e1c4770f8546d68da81aca97707446ea46958d2a1a32910d085088e426a77ac6a71de943d61b383e50b8e488487a511b81fe131c88d54b9837e38caa5bc65d05424df2a5ac29f26e952ce07f90b69f4f2bdc7d354b189da10bc7c953c788fa4f1aa57c3e10b5a1a649dd85c728921fba8f0d1e123d13fc601f8ff1022152b61558b0aa9570c049f05021853e040c839453588fa40841ff85791f5a133c34684570a6952a608d90cca7fb48bc8eb5193833e06741024535873a517429a91929e773cec9fe406d88c20d2c1ee836700d9529e0a887cea607003400e93029ec315e4a53417782a242dc7b08176a94f12145ad84570d1a0e741d286490c8e464a77dcefb05d952968a0857b04d24edc2da85d10c21528e30e8c12a2db19ac2b286928d2b116c77880810d2a3c5a7d2c61722da185212acfa504a9522e269840b244a19247e4868d1eba0d0c2958047003a114c335866727ea145c851948aa943134c23b86492011527e3eb8fdb9fb63c12a4ec015003e04ac965549b8cd212042b58692a93337640ea8dcea2ff19a4a1a917f0ddd2a163348a84a7c3054423293e08f87489432484d3184a1f0a0b3c01b003e059c8c85497a47a48dc3694575898e15d257fc46515fd52560a8811b20a13c0e0a88f02a92710143f9549187fe1fcaa47c10315ad523626587d0a9173cd4368528786ee4cf49435489809a0e0403591fb09ed181e2ca8606a90f010c7a154858a56445aa41c08b07861d263a4820c9bf314f40e7855f1bf206c23b0c5eb0a820f0c05785cf0ec21c62a3ec4791fcd3cf60e78f3ca4af01340354f3d8a7a0e04015852122fa065c2d89256806b00d479e547b8a5a45d2a3cc03b035151ce3058f5483ef00ec0fb5463807a457a9e2c4570d1548c60fa923ca1131c0479b8196a04f1b2c97885c09e2b07d43464f018a1a170220ec6ff23ae195c6ce841d245d2c2e080902696130a7c8d84b079e2a053257fc2fd02ba518a57bc301278910d621a84331e012b8e3ff87330d4a10dc7c94ad7a8f6470a564c04924612ade263810105fa1f62517c15d09e526d60a884f3064a10f43b187651f523dbc83786e292930404846488b89a63f2432492250da2011c8af43bf816e25244da80ff156e2bfc1df819315910efe55b8aff28f20efc5178b0b016e25244da888b111a2b5c17d9019160e4afc8448af695af26d40a880b712922adc57f83bf09a250b456b846f053e3c0a517c9b5016e25245848a2f15c6132ca174b09956e062457f4ab7816e25244da8b09159251f455b9473161651fc5178161053e46c47d8948182320beca1c547f860241daa39cb0928fa2adca3987b30e3e1ec47b78ac9016e252423589b509820a7c839813502da28bc08c814f062a50e2a3ec0b7129226d4260945fa33a3f7a584c0b7129226d48ce89b516122adc986c4c11fbd2c265848187145d2c2605b8949136a0efc177811b20ee135c17d829b04d60cf236cd30d01710226042808902d50efe05b8949136a2c2426683bf15ee040423286d915fe4b7c3d88f6f0ac23e548378169211a1afc1db8ae2a06f001438980ac823b013408e81328db326d405b8949077e2bdc0808b0928be2c1c31990370f3e158436c87e323ea2b24a2f8b07077e2bdc4da80b71292062c8448a2ea8f71e5409c9142a8bf26d405b8949077e2bdc0808b09099a064c0c48ac9145e4ffca2f942f16160beca0ac66922090efe5718b09136a505426685b3014251ec395872f0f021fe435f86bb09260efaa3dc9b524520544a3cc189145d50564da8b09099a02dc4a48aff08d62b8c96f87b11ede3e542d99414a8ef48a424b91dea8eb05449145473816e252405c89b4a8e3467485b546f896a50e2a35c4c7272d47d615591011ec5434e3cc849721a5447e2f191f5223d51a632286ad18260b9a0b5c4c7020205aa8d2c57f28b93d163348f44a2f719a48834aef89b6131c20481570fae1a948d247b789a612da05bc9b5016e2c2c3db8aef1612063c57f917b2537054494d4aef936a1edc05b8b0b15de063c57f84c1030228bc180815122e22bdc7e480f9216e1c947b78f1f0f6205dc21784eca8cf3c7c8ae54618e4a3dbc7d487b10dc610b42764aef960e2bbc3db80b7161626d4833830122f70604517512582a20c040b787251e3e3ea48ae843d21b11ede0c68ac885531ee415487b6816f060405b44998d3e102431984990fee4d2a05bc0b715df063c57f40b7a8d62bbc05b4e4d88be1f92577c88b111a0c340b88b09150a2c1c9a687b11f2a18d4a3086ba950b0c34159848522f502dea3589b5145e13040a88ac9016e03e454282fb1c9a453c2f18aef02da3dbc3d884ef07be2b8a542c0f9136a13040a8888b111a46640b68b070e4a3dbc2428f1f0f62457421792df161251bc892814520f502de5648a2f016e2c24a3389b502a251c4a348b07090a3f2483d8af70536)))) (q (q (q (ReplayFast.packedGroup 6 0x210625d88908bbb10d43b483bf097621fc2ee88ed118623fc1f39265203917762ee815709764c4443f840711ae2ff476c90d10ab2231445c869f1e55177625d931110fe211441b85dd07c6101c76c4769897610d4988887910fe0d0c007801f11960efc46894d50ed20efc44893110a26140c327884111c64a1440d92a51049238e4718559118a52b445e48e38a26140c32788e31dc921062ee880b10a62104155863320864d2a3b4c3bf11224c44007801f29ae04444b686a7275a23f4155887b07ca156412f87690bad23f61a1928510363b946a884151da1234616085130a0624047b8864f11a22242470c69f09b20ea48f048d190f6156446892a51109234616089011129232e25d843510f2232c47b88fd287a063c40f48cb8976224428784350a16179425d931110f221fc0c488cb0b8e063ca1e92851dc5232e4359319031e209a431c1011aa112666e28cdf0436386221ac879097621fc680887b29b6218c202815709be0b0426c818f0fe6126494f818909a2059c34b8ff70752132c47088cb104e10d440648cba87a4004474486389be0b0424c818909a21a9c0b34499880a1fcc0c782c10932218c465815711a640d446848638a26140c3278821104a206c31982f51d8512663f9929f031e055c26c83a90996238443188250932206a431c7f320024c640c48862a003132c80048e189964a7c41088e120030d2c20c4ff791a22ba4a1e88189a0321ec43f888910fa536c23387530f623dbc0ab922899ef383472382191d7d335e93d91d9255128be27381949203138c26886a7030a059a432c3430fe6488c66b43ff86860d1423d83ff274512ee517890110fe219447984bb104e23d442a927f07c60f9c463855d11f912ee007801f003600540378a2f097633dc666c00f003e043c6664cf7945e204467b8101110933de480888902ae240451784bb0cd2138c4798187293a12040b68f6f0f6222ec7fb4ccd8cd2138c1a18477084612848f7949c91f7237c2ae88bc916f340467b82870516333225dc865097622dc51784bb102a240445882c110fe20d447988fb1156120405c87b11ede3e5480088b520320c5ca715001868642ec86480f90202189c21388ae91f70f8c93f48658976219443c48c98f5e1d4a432c865001e007c00d8015030e4b02432d1a912022224181815d08d640048538f1f0e761ebc403887f10ca3bbc27888c911f546a65178810995b32b46c18d73042e321289ccd912809424e89c915c91e73e0442284cd098e23ca7c4c343117a48944624f81897e46aa517c4bb031a21e2480c4bb032621e23d1d4d7115d12ee3d18811031e12ea3bcd2b70c4e432225dc4bb11111b8e0c4888889771b8c007801f00360054960887f0dc63e2451783430976227433492af02323e4c78f87af1dde1de48d484ef244a426c480477989821de225dc2fd10fe1b8c7c48a2f212645e41f388c9097623ea517c69f097e28bc8dd82fd02ba3e0444e51bb801e007c00d8015258128be9578119001e007c00d8015258212fc34f82fd02ba3e4c51787330eb23e549a782ca9f131e8c40846e38f461b8c57188109e570f7c8a387af27b91b8e3d1887f1e56204434f84e5090a04949658f890dc61eba7c4c48509ca0494965869f1dde3e2439286e39f521b8a7c4c48529b612fc8dd84e5024a4b2c32d83431fbe13bc07c83db25120bfc7c48627084e2212944d289118d3cae7958894a357130425d8778a35321fc8dd88c509de0f6c9444f2b8f46204424284e5024a4b2c32d8343244a227444286a505fe46ac7774ae3824a4aba47dc34311be489447d482987fe46a23d2c4d108fa42123d1c8290f4a21fa21ac2ff15c610d43d1455d880646a21c3c36707c60e2409b83870a3a0a9c2ae490187ce237a432c6a50b8e1b923d2d4db0f4a055c79589010d4a219447980b909821ec47b793e302dd24061a188e9244a24029f1c7bb0eda1ebc3ab815705fe0b2c10b832491e70d0c4794f2b913a219e3eb8f6f0eca0bfc9f147a58f4a2194007801f003600540378343099a517c4428889113a03e417f8f2b1f31219609694d711091e96007801f00360054037869f098a102426c81570fae1c943d283a910f91b8e32d889d05fe1b8a414c12d06360b0433494d929c220a40ab94e310ce537c3d880b910ca42bca6b8119293e218aa6fc3431ede3e543eb90bb2192537c43154e389c604b4353816709a20652a70c34305fa538ca7294e10ef241dc479c8f3244a23723bcc343001e007c00d80150ef2489442954e19fb23c7c3d78ab729c1539633484e3025a11f4a4e54e39fb21ccc7ca812d1ece0a6ca7194d7256e189c9a590c91081538e0ae82fd20023f643998f951ede0d0c42287d72176432446e94df81f23cae3138f2aa9b35364a6f94db0202131ca2f54e19dde21127eac6691fa9537e33490af02325364007801f003600540378157293f1f3ca4f94dd8c4e0a6c95b54d9a9b22212082c2a70209517e007801f00360054444945f00dd536e007801f0036005403754d98cd211dc27192cb068604b4007801f021e108c250817d0ddd535e1a1800f003e5356087927a9fbb05447ee9072a9a71ab48c8532f88ca4cba716c25b1c59534623c8422a32313940b091909ee3133c9504da181f2055c2608f709a0333dc680828505123682857c4df08fa) (ReplayFast.packedGroup 6 0x227418084df031e2044a4e811b0cb645bc4028739101505e643e882910f60f74414887b10fa063c202834329ae4b84442406180c222220aac4c9295d054e03086e2826f46b43b34063a1662242030c891026e0184410917b113901861878875112204dc43e887f078e0f7c0b084bd02e60cfc40481810622061ca1c881110f220cc08c846b09de1ebc3d887b302723dbc3bd871f071205e42e385cb0b920f141df84330cc21b742ae914710f6054c0aa838700c2018c81b417982f21b621e3c3c70dbe05e21e3c2fb02c20f7c25e8343030202f4408817f106611ac86181190f5e1ec43d981391ede0e241e2878b092e1a644068895244a22121e2c4d9078e10fc248922887130f7c1d483cb079a21ec2e3855d077d05e61ef84bd085a10e4275912b200d04de43e830f10ea22440bc83bf071219a443f83df06860d147be93d92796171444a85ad026e12148a88489078a22ac2fe807d21f904de2d683df097a0d0c1a284ef22a212243d787b30bfe17f409c871f0aaa44a421d842b078a205445584810746017c03f813703be21ba1e2c3df08690e261c483be877701f478b43898a1e142c2f2889d10fe171c273887f07be0d0c1a284891daa3b7407180dd080e338424083b727360e8a0bcc00f003e006c00a92c110fe0c3c448855d11762184420838910ea212c43c889d1122157443d830110fe157445d83431c8a1ebc3d88fa902f21dfc1e2887d097a09bc412843d21b2225491288850696394c1dd82250771209672287af1e3e202e007801f003600548ae806e8713157441b887508ce20e43a987af0f621ecc09c8f6f0ef60f2c0538389031a51d4405438984e6143c281830704ae209417785c10c2215542bd838900ca21c441581510f7d2096183850b002a209419e483988ce20e2420c55d113e212c42f88411142119c8a88839831a206441c8f8109d520e63d88f6f296620e2450c55d106f22e425e88369083210445c88c7115612f446084ee9083454442088c31159217e2ae885e90c3157445d887f0b8a228442fc86122a2217a450c55d114222e423385c51176139c1878841118622b40c688f310722064462c4eb0f623dbca5948c39c8a230657b87ae914317142ae88bb10fe12f48a888a1106f063440b90c30f623dbca598836914317148a8855d1142104c4608f8911564a6c2ec88c69183454441b48a18b8a15742f388a1118204e43d78753230e119c47d48c18b8a15742f3914311f617647d388c6914322ac45791432256461a44fc8a1113e2146233914302722322425c6692795210645090b311a91e2e25e83a90f16512437087af085a13aa41ec4810745209615881b886d30da48b54821861e21d23f4c2fb22b9144e3d88f95274d12ee24483bf112a2f1443c443589122f121ffcfff0f610c3e42094db10fe0ffc21a846909820c3c1f384eb0f5e1ec47d48f6f0976144c3f49047255a209a406c4c120ad1fa643f8435061e130423483e709d61ec47ca93a9098211a41f384eb0f623dbc0ab922911a5144e0c683fe89771a9487f430f877e10d425d83ff10fe11a4a6d87e9101a144c0b882fb061e49c478f87af0ea621f2289c89d030e144a406c46910324ab441386a50ea61ec41d4815705821364919883d16de206c0c384d3101a059c84a86a7104d1fa640f882508d20d0c9a687b10fd2206240fc0b909823c3a3f4cf951ede13040ab869f236648cc35f83b717f10c3e007801f0036005418792c08c9f11d42698343001e007c08784228977536c21a83ff097621fa289c00f003e006c00a9095258112ee0c38c2102ae11a4007801f00360054960887b07c641149b3888501f211e428944359112064c1ffc841086a21e425d87e910420ffca6d81570f7213043d88f6f02da03e42898c21103d144e1a18423084e134c31390ad11290ffe007801f0036005403788891096214461084130a26140c84e864f07fe0d0c007801f0b160afc08892c490a3222442894911035214684e8f711109212e425888529222222425c157206a225484e88889043120c23d84751112207e007801f0036005403787b90f623dbc40887d711091fa64208435001e007c00d80150fd201bc2348157208a13040ab87b90f623dbc0b680f91f2a0d0c1df888508ea108c43e84d323d222523f4c4bb283210d23b4d19d0fad177626690bb0e5e1fe47db4435897621fc21a87690bba2334269881f0fd223b446183e710962084a6788509097119c1a1847910a2108c26080f92142454a3f4c87f097621e421a87690bba233440f84d30686212c23c8fe70c4e23043f488c50ab221ea462c2a10ced1fa6007801f003600543f48fe50f7201ba460c7691111212e43f84bb10f210d43b485dd119a207c269931105820d0c42590d1118a138c353816711823f3c21148c1903a0aac07c91b72761212e43f84bb103e11a41f384f110fe12ec40f83e70f623dbc42580f911824c3440548c189a60aac9a8930d106d212e3d984d3068610a4313884b055640543d9871f0f7a47d407f88369097205c15092d6903f134c46088f711d60f8c467881f299e212a467c34308f2212c6d08422919b1da421a8841119a230447588df21ca233a466c769086a235c203884109764c4443d83430ab23b3443e834b1109232e46688dc918b143c28588eb10fe23d42f285c71dc5)) (q (ReplayFast.packedGroup 6 0x1abc44286a706360bcc35884b51122224c44a8181129a227c15d82b7226222844468b0291431a9c44a889302ae2024a1a86270f9e3f0c57d489f8d4e253414f8e8a911b2234a1c48918d661a9c55d488d823204944a6829f1b2d221635389b890bf377471e81bd0392071c6d28ea918a200ec42f487f882229aa43ec25f077d21ee180929521b121c62f6881690df0edc5f448658d9643b2206c5690342103c206859b20e9218e0e490c490c314b428b485f83fa503242ac40b08224e3201ec03d176d206e1c0881a822b00fc08a482b8d9620aa429cb99025e2de2412c44125e91d0e1d888248a83150492e87430b9d212e10c86ff18d121069ae8cc1042e380241cd35d1c6920de41b8221044a085c6bb4837906a322c10a8ca0906b08641118c7a90670a44967482b8a5e4fca414c2b516b5120e24180811f2d209e4138cd91d9e0ed47694827904e3b6c1d98cde904f0ec41db8cda8ec3380c750821f19891c3685e870d19f60a4469e405180a21d82412c52106fe1dcc3c88e6a8ec302143b044f19e1a13c2410cc99104235fc10b8d6e9043088410d8dec8fbb0c043ee481d8d66409240dc02b22f90d4e015940e806700cc1a94819804a499a0a9c45f02a5205e26693ba80db130c036481588ca2522290c5212861204633493e890174fbca5f48098cd2530a017c05f005d2016232946a806b148c01a48018982505a3e5c03b19511e9e04c93368f1b018482d478b88064f423c1c4db203d1366238934888631364218477b85de4c02100c2011c2d1ce623c91608e6b11c488e472789ce3a42371c4c523091b7e23391528dbb01fc90a46d98cd615245ad46718982424a330c04324ea483c8af40f585ae03d4793464f85120a346e445ffa2ca39820f1c2271965077e0ef81e31b0a07246dd41e3838606f472a41df9bca37440ea8d62839b07342ff81e303be077461b45ff839a30cc6e781e11bb107360e685ff038e072462645ff839a31040e78e32839b07140e681cb188907660ec85ff19f207140e68d8683b3193ca4c81d103b2374a327cd5f1aba077c6b245ff837a070ca5c45e5989e07046d145cb820626c22e4c59b1e9d160e9268d028abb06ac0d484ff0012084a25dce751a920a14749448f98de31d41438c6c886b396466d82251db50dee66d8edb044e36f20bcc17902ae130405c87af0f623c7c7b78fd902de0dec515442b8bc651620bcc94508562bf40ab84c1030228ac17e8731064605e43d787b11e3e3dbc7c98fdf023203e4150829d15f22a041e6c07b225d05e626087b909de2be41e68179077d10ae84a83cb830228aa1bdc3cb15fa10ac1df831701721eec3b6837b24ca02e2215c0b909821ec41e58afd0f761db47ca908f1faa2bec57c869f0d7e0aac1128328879b0fb456f43cb8d4a4f8a1bdc5d715f60aac9e741798cd24f9c540829d1fa60c8a05bc45728b9018e8248af880c305e444a94db10fe018c0bc837b00c2208443c929b113a1acc18980b68553096c15440b78de20e642e285d9016e0f9c25d439982e628ba030c179112a0dec43c806129b60e641e583cd10222c2c44243cb80c2018ca6d84cd06f60e641de8151068649ec95480f90c4e05b439487bd0e3e47d440843bd82e606521ccc18f11110dee030806329b6064c44487b90f623dbc1e5417986f605e4215882100c6018443f94db10fa054405083bd1842193c1cc850b001e007c08892171162237440e82ef020231c21dec3bd07be0f7445f43bd8142054421a83bd09a62d4c247850b11ba232c3e68101031a2072285d43b0ea5123e05088bf0e4e22f21dec2ef0142132c1d486ad0dae16a41de87830e5e48a221ac151116222ac234878d0f9622bc269928a86f705e4215887f213a485c0c98405106a22b445580a107ba21920bcc87f00c2018c410842b091e536c0bc814f213a10140c787f3086a142c180837b102e0aac2c1437b86f6157440c4583917a4f8440b455d86860f741bd8ecf0696206a285cae9118e209c474811b05564332247c06100c610d44448343091221542b1919911d203e407f84d3084611e4413448986024e0a21ac8210f3a10ae030842b111220cc4468673001e007c2c1818f262221eca6b881102221564431888488570efc031806110fe11a41f384f10f623dbc41983cb82a248a443e40638796018a1e6c2ab10210f2e0c491ba80c7018c44443c58f12200487a4063a376061c031433f8686003c00f810f262a109a0a9c10121bd018e8dd882102a6227419f83c700c221fc1e280630f5e4d343dc885280c73ea41a1850b002a22543d3910921ee0efc17d85c504de477405e8062878b0f1443d43c789a6534a1e2c87f00c20f8c72287af0f661ec47b7836708d23ea432e816109b2003c00f801b002a0c4405e943902321e842478b930dc201bc1e2887c867f0cfc224838982c20c44a1c433f82a6018441988850f721ecc38f84e50ce619c408c8125067e20421c3c31502c23dfc22d9438867f04047b1887882a71acc8c884b9062a0584030846910fe441c378845b0b8a05fc05384ed0f5e04e48fe887c80c3054c03091ba80c706e412b406180c2018c43c406183260182187c465098e1ccc39a85610e3e4e5ca6e8f0482f3137c1a3840d09a24a32031c89100c211f40a9830f10fe003c00f801b002a21d40bc92e500c6) (ReplayFast.packedGroup 6 0x22847ae864b0a2e1a4c8e8917f02fa49e20a0c6690d5e1acc25684e3090a09ec0a080f9028a04ec6d68b5b255e47442948ff5033a3f1a0a0c6b30d5e09ec33486b10d4e12840a082c916b614a46ce83432846067445642c98d661abc13d81410d4e128415a88af2845050624286690d5e1ac425684e30d1e1a2c0a092af10c102060a486a70d660c6c1798081082618fc29c40818d4e1acc18d82f305921ba4164831b01023bb2164c08100c6052435386b306360bcc357869709420b244db8e8b0d4e1a5c266833f0d7a1fdc396847f0a73194c761447f8d5e1a9c35984a100f203e485d8ab8867f1acc1498287157242ec7da944285930a6c0a2832300f21d8c3b28b1f140a1d5c7b78f9502ae0b240a5c4cd20da4322040c06302921a9c359831b05e61abc34b84a1054247ac31a83230eca3e5481d84c5099a3a2c19f814502963d24040433f8d4e1acc18d82f305421ba2162c63520761fdc3fa87210f7a440a0c2c4731e9102ce2a583748103263450281851eee280a03cc4791e91018e03c86a70d660c6c17981490d5e09ec17d847f01021ac425a8697067e018c37182bb27f606547319439058a0b0c2248dff016614e2031c8b9110a018c08385dc80c7018c57a48858c6a18fc57c46e38d4e1acc18d82f302921abc35884b5094211e4950889f1e92042c086814502761b8c15086350a711b8e89e8a308a733a2432892b90a5e366c7d08e86867f063c03c86a70d660c6c17982bb27f63a2a059c4a10d4e1abc7a480f9067e0684359827b095a138c31386351b223f9c90d89b71462252c29c8f2501da3bdc266823121563fd40db805f23a2082203cc14908fe020434b888500f2223405989b1265e241a059c4cd01661cbc3fc86e3112b0624515488d91721334059872f0ff21b8c45840b382ae41e4823894480f322140a4847f0d2e063c45c88b108fe1a5c0a486a70d660c6c17986af04f60bec4428081031e22e40ab8895024a12d40bf8ae3111a4b24334863f0fbe041c6f888871a7a2b5405986570a5250d48b48079049a22a245cc9b30fbe26c2454c8a9116305e457a48a98fbe041c5418d051836073c69d488d910a223244aca2b0fbe28b2446c4850cd21abc35381450d263ee434748858d4e1acc18d82f30d5e09ec17d847f010211dc44a8885111a22a2456d1311e49223623b889f09423f9c1a18fed111a14e40a29138915312847f684b5243624740769438910b128423b88851fda052425a812d243603b4a1c8983233e28b244ac6a70d660c6c17986af04f611fc040889511520684407882f003a03fc69282c31a1522a632584a101022254450888c914f0a7c49648a1803e003c1a1810f2501225644f889515c6216244fc18110ad2256325888d85f61abc7e09434910b3fb47f38809256e0d0c2959455003a45fa379c119236111fe04081490d4e1acc18d82f30d2e28840c0893b053e11fc379847708e62ae48248ab48de7269c49d80ff02262acc698863f05761a1c69e447f8d66052417d80811442060449d869708fe4cbc559447f8d661a9c18d82f308fe0604359887310ea1abc35886f30c963efca1a46f38d6624ec14f831b0dd30aec745447f8942060490d8fed01da51ba040c2fb02921abc35886b30d2e0bf443a89a710e6133423f829b053a0a8414f926128a624ec8988669090a1b043488ab50c4e1f7c35e8ab30fee1bcc3258fe5155a145c277808106da0f6ca2e447f8d660bf44d3815110e621d417d81490d5e1a9c250847f12761ba45568df1156611e43798ab5110a3d247f68fc3286922160a884cd0d660bf4439887505f61a5c07c816d0e5e1fe481d9453028a1b022cfc4cd0d2e12847b78f950b3e05b2379c4cd0d2e128423392df0f623dbc7ca90b70b3f167c35e46e98d660bf4439887505f61abc34b84a1031e2ad43ef90491566514c334910d1f821bca23fc6b305fa269c250949508d611bc55a942d1559052635386b30dd21acc446831b02920654250942d08fe0a6c44286a71142253444f88b10fa111fe35386b306360bcc446847f0292225445386eb0cd21abc35884a109c60654456847d09ea4214a4e80e701a251448988aa91c8d229e741829f129922560a4888d08fe1acc353831b05f6228417e88a9114e1b040ca41498d4e1acc0e181490dd3404445041c38d5e1acc13d414988fe121433486a702921ba4349889303862a22374c2b51511070e35786b10d4e2254898414988fe121444686690d661a9c18d82f30d5e12d425884ad094206ec14e81491d0622b46d685290cae48bc98b8d9b028604ec62586e9038201746eb4149837611fc24286690d661a9c18d82f30d5e1ac425684a109c605140a0814928964b2c02e88610386378461a81db0d1622bc6b041c38376221423f86b30d4e0c6c17984a11172073c0e18c1b184e041c792928115f522e60dd86690d5e1a9c2508c5703821a2c6d588af9e4a14dc6ce48618d0a47446d8819d10c11366022940c88ff2234353847f14661a9c359901088ff1a9c58688850d4e1acc18d82f3111a22bc0a884d9129a419c3538b0326821a9c57d847f05421abc35384a11f8a3d22458c4cb163122be3538a3289b303fc26c48ad8d262d6c23e819491570a0c6d948a18d4e2234519489f81fe0bf43e88f03099611bc5a648918a664812446c3170d66))) (q (q (ReplayFast.packedGroup 6 0xffca2744e98cd2151c1b6868b157e189c23392e887ff4c2445743e3831e0d86031893d00c60d8456381490276467c0e1436180f204ec0a481c302ae0d843df872f0ff21de4031807902920d8409d81c302ae1efc3948799221e1e8c1f1847d0cd212b427183ff08ba21dc7fa854b286a0beca22818914450ffe14d806302920d8409d81c302ae128408c905108de50b455f43e3827601e41b080ff094211f433486a70d660bcc1f181131a7d0d86031893c8593041c07f8960830b00248794079827605240e18063030a133435786a709422b2c81e92b30fee1cb485d80f900f22b120c2c13b0292070c0ab84cd00c61a5c0c2836102da1cbc3fc903d0591061609d81490386018c35786a709422b2c266903d25661fdc39690472176258407c818486c303fc4b1904912cd0b265a0919f12cd070e39082c903860efa164d18f05910cfe23b83e285930b240a4813b067e15aca6686e910110cfe359833f0326255a19fc6b303222ad2164c1490d661a5c824918f1571070e39081930a5604ec2ce815102921acc0e188a522e2228c23b859f0f6202e40c68812838714ac33481c3230201820e1c797027616740a491710a5605442f384cd0d66070c1649435067e0cdc19d8e4707fe11dc1b0859f0d0a1ec475e85fb09dd0ffe08991f912a90cfe33484cd0d66138ca4d86c1162a25541ff84e885931abc3598333065e09ec16441c38d5e1ac435384a1253a4a8c24282b310220cfc0e18657226248bc1978e6d11563a2a3cbc52b150a04ec29581490b3a05442f384cd0d66255c07f87d90f7e0bec39494350f32443c3f5459d8b3a1e5c404c6b315691fae58e8fc306c11e5e39086e98d66062c51043e387c6192c345459d80c61ba42ce472180c61672374c1870a561acc42e885b150a1acc42d8149027614ac2f384cd0d2e247c07f914b0f2e189c1b08a388a57018c295859d8d662aaa295c1490276133435786a70d661a5c250852b0b3a060c0c88b21147618d40a886bd0fee1cb43c29069163a40bc03c459d8a56133435986970ad618d435e87f70fea1cb439087850f7a41a42ce86e901fe440a374c9570316247a2cec56b099a1abc35386b3094253340a8895712aa40bc0c2456b8d6614e60c98b208a571acc2958ab882771acc4d385390dd2052409d89b723c626ca09dc59d0d5e1a9c250929d254614a432b813b0ad620bc19f456b861a167229cc90700c614e44d443618cd212b425084e3199a11dc7ae8fed1fce1a2c90d82b1008e15ac1f180ed06c2161229cc5390cd246041869435025a1fac0a48697265d1fae4d8882f06af11dc2f080610cd21abc25a84a109c63f043f583571fd914e629c86e913651bae74783371d551ba60c9859d80c626a22a9c10313a114e60a489b70a5718d499844d793620a9408186391a6d0cfe3579435254620442ce41498d4e26e419f81490306154a0a4c33f0d4e05240318acd0d4e064458141498d4e052451943e38a5614a47f34149867e05242a9830d286a1a9c1f18f6f0f624f7c2348b0c87c750d435786a709420f8a23fc7af27bd0f8e0a890b720f203e403c8afa867f11fc1f1833f0292135c26080ff0d4e0bec3ec8a3289af1a9ca1a85390d4e1acc26080ff0172135c3d8811b1ede411c520447f8d4e154c0c98b0287c7018c1f1833f031611fc35386b30dc713048f28f6f208e2aea19fc6a7129905263538149067e2532360c4b5094211dc7ae86930a861faa19fc5530d5e1a9c25a84a109c60cfc94e92a31022150c32b813b11261faa2eec28f1b2504ee1a192af02764a0219fc55303060cfc35786a709422c0c2608a33161a0544234904515f6455c03c455380c60f8e3538acc867f018c3538acd02921a9c0c8894c8293018c35386b302920cfc589819316450cfe0a4847f00c61a9c19f83e30fe6064c1fd8b3887c71a9c1f185c500c61a5c2188193166510c60ab84cb08621c94823435789fa12b4250921b1fce004c076835722b50cfe07f812d0dd6018c35386b30942044ca168193031222cc45a8b3d067e2cac52986c102360a6c8668b328a730a9458643e3829203fc09680630d4e1acc25083db07c611fa19fc653067d11fe3538b0287c71fcc27a847d0226194c0c9833f85e62d1469e4149829217642f186eb0d4e1acc19f8abb00c21a9ca678d9708fe0a6c1528b6311f22db41f1949b16ad0cfe35386b3096a046408d817f14ea290423f94ce82931a9c359833f029211fc2ec83be88ff11ac26086a70d660f9c23f8b1a867f11ac26086a70d660cfc23fd155208d0cfe053846b017e290408d90e08293533c55d4141a26220a2040c2331c19018e35386b306360bcc0318eab08fe1a9c359831b05e60524031808102820cfc15b829b06461d947ca83170dd63b0433486af0d621284271819508fa42bc27a942d0a72099c84280e301ba0344a288e47226220241038ebd0c4e3cbca1085f129822d2a29cc4ad094211f427a942d07f63cea23fc6a70d660c6c179808102820cfc15b81c30cd21abc35884a109c6112422c847f0dd605f40ca949d09ea034413380e328a244c43458539036a079c8ed94228a73081c2a9904a88ff1a9c359831b05e6018c755433f8d661abc13d86a70d660c6c179808102820b261648e6d1d160a1469f42c98cd21abc35884ad0942138c089801d08ee) (ReplayFast.packedGroup 6 0x24ec55a8a2101fe51c22b5d3fd1fcd08a60c182ef045206340c9818712762ad483b8a20845308a42e1818703060a3c8638337065e06340ab86a5123a064c4a384c10f9205bc4a587250e5248943ab8799022625142b58efd1a660a1c8e745c38306055c352822906720cbc07f88d502d108a60c3818305de08a4510818d032624ec83b8ab484530cbc19b833905de0a3c2e188dd0306431c352815705961d6c3ae874b0e5a41e411482250bba1bac3679307085228ac46b818d12891bae7378e8d050e3b1a2eec28f065e1b2c37591d91a820a147374229851e069419c8337065e0bbc7178229115e16a436686c50bb9237610b821f115e1b2c72548d782ae1a9407f91190e661d6416582171a2e476445748d58e4a1d5c92382ca91a7458c36587da919b085410c8dc4919308541108ca4917323346c64829905222e41138d6a917331f410e8c948d8f4a4c363428f851e0bbc7f082ef051e0cdca05818a916b323410b8d788fd7002c05246c79ade08646cf4539858e086467f428f8a720a3c19c8337065e050445a8d2d17aa2f5c3f586cf0d8d22d61618db705860a0c375453985de0cdc0c688ab0a7206140a0453985de0cdc45585390283509c0a08d028a730bbc19b818d115614e436586c50d9a3c8c19c8113081622e44558bb3116a088c5e9828317c122d65e08283177914e645b8113030a134c97e85a30da10a3e0c1818d11920cdc177948b15720bbc0c38539051e130491a88b50f620a947b790b7123d0a3e29c84c1030e232419c833705de03e407f8fc9031a247c4ad8151246a22d40c5828f0f621b2c4468f6f1fd114e61778539156a064449d453991920cdc177812d291614e415288b491930bbc4648107156523264648337067234840c58d030d9623461118d56919f47442c348cd9bee086c65948cb83c6397a464c18d0225231e0048d6c9187023c7ac48c1991e363410b8d7a8d8f1b1c3bc48b586720cdc1778be31b4638ec5f28215116a380c36786c71e9900e60a18039021d22fe1128bbe917b15947b948bb844a367a459c21719e5227e14a8d13042a34220c5d3f703160a441498d02831734e414a8da28307227c16682ef1fc2060c7e489a7031626c20c1c2ef113e09e400580171156170c1668339066e0cbc4d389b7014a32b44108303054a260c0c18906913f0b3445988bb117a1b2c36286cd06720cbc17786eb117e17765e385dd23b2227a45fc8bd0d961b143668339065e0bbc5f98e1117ea3b2439e8225044613fc66a91751b6d22f616688b311760cbc76586eb050e39c245dc303030e260a457c8af1c5d22ce17789a68fb71904323857b0fb5227e68b82851c3d17762ee88bb1b062eb46da82251166227c791808f117322e425b48bb8506387c1118e6e9173061ca0d48b59d42088c6d148b3843225ea458c53722e9177645885dd1a4d22c6141828519f922be72782871c3d22b678e8e03042a086410b8da31d4245dc66248ab84f609e42868017042522a610e8d1a914b4a446f642cd82e226ea163cd0d1a0e088c679418b831a229448388a50826044c3528339066e0cbc0818d431a723484181818b13663bbc3e087af05220a1c3ab8d031a5e0b341638d0f1b024fbc28081ae851f348478e828f052636347908e60914b104c08986a506720cdc1978107098e055c6a18d391a423f7c18187250e52062c3ab8799059a473c451c805128d062e20981130d4a062c4c18107098e055c69c8d211fbe1c9439487570f320b34402891c859b0a441438d03059a085c10c8c7722ee355a450c0370149227e66982231909223612c924b0446088466f48858672397a337c5e10cde4f2a42ec11b08d619c2377c85d1511049e33481270ddd21ee26687fb10f644943998f95044a205a43dc15110f5217642e8a1890c312fc8f483ed229121764cc8a7b0d3e05448208a7e8b231a742c886be90b713349a24829906e36246f9821b195d2046262869905561974854480f864a1d8c3b588099f523f94a5e47eb997a366410d8dfc8f47514c518479785060a1c6e44171865e05c239ec2e525fd167e2cf873d1ae6087c642473d844e087464e459f99a636d410d8e0e8b17167c2c5873c8ef33bac7ac473d854e252a04ac44d01291c86390873d1c520a0c6c5473d85220a1c6be47219c7235fc1458e1c8dd3388471882871cad1b66269931e82bb057417e93768d8318e43e046b1899a435a357d2a91f163d1a32bc10720f23c4c8e1459f94fa162c543455180ce15440d9459d84362ea22c2c4fd24d9151e0e783608a5719043124361804a4ca21abc52d03f216120e1c04f032e0e0c013873c82931304a09816882770fec8744079824e151c03c81c30276052434b835706c2467c58094cd14590d5e0c38062824f018c186852b0cd2460403c943506ae151c09d8149038615ac0ab84cd02da1ca43cc8127221e467c57a4127928a049c4a3456b81fe041c4a245478326018a295c079027605240e1852b233e203a295c0630326221a161c2c3249113a6a2084a79b6e0a0c73843ff88e6486a184ceab061239b21f1c725085e519a1b0c94b2092251a0a0cda3050a366203cc18d00c70f8c03c8361090a19a435386b305e604ec0a481c302ae018c35786b1095a12842718877158e21e40938ac5067e145c27484a7028229f4a2590610db2)) (q (ReplayFast.packedGroup 6 0xc1c36b81870b6a16dc36a81a104e6001c005800f02563d0417384af0952024c34286870c823dcc2a78836812f103436b91c904e64902049c5b704e60af484088a5213e20a42b481b70fd5020e20686d7030e16dc36a81a104e63c8c97e80110012005c00d809702562094041840307fa18240718567012606e205ac94526aa4faa049c1b72392081a041cf230dae4bf404b8825030e004400b812b0126006c00486d5034209cc05a90e7010601fc91385678b6a16dc84f8f7306ea103c0d78b870c3d020e36b85b7035a020c2b3909f081e2e1c25b45678baa159c30a440d83421ab435486ab0b46004400480170036023c206909f0d2618242b88569010602d2349c40d03421ab42d186a90b6e237400d909f0d86005c140808f00121aac139861501c61a4c199823f0412157489c4693a5d606dc0dc440d8d5a168c047801b0d561aa40d082730da6103430885d511ba3dcc32688f2881b1034641448780ea241a1dcc08f114101d603a8171030e121c1dc8692897b0ac434643b988d606844d68983097a0ee491a8753136e1f0c4d843b9a55a26ec4d686270b521ebc3d887b31e3e1dfc38f9119134e3fe426989b1077226bc1fe913b13564cf41f49182877312f423583df07520ee420a93a08d274ab40c3817100ea11ac0d08273135a260c25e8693136e1f0c4d887530f62158408191ce8ea7515c3a989ab227626ba349c9bb08d647c45da923505f64b9c3d94659888a4f12284c8290c29121e0b8807504e61b4c313821308060ff406e8061190609143088555071e103435586d709a626b44d589af00da26c2206c6d30a6e068428b8569246d0e3e29b85090a1a229447491d7067a0024a1b42458da614dc122838f0c820e6e84087e8871f1b4c29b88dc848b229446e42138da609cc309861711aa091c0b580e903e6320a0b5d1a30b42068490b808f0a2e22f4109918b114a420203ac171118a16d42db81a104e601d47a992fd0012006c049816b048a0ccc47b88a5055e06e2122c8c50c0a05ac03a92fd001216d42db827306664bac12281e703590b7e3e182b111c509167a9924082d7231403a92fd00123d4c2db8273067a08fc0b5860901c608240dcc1ad248105ae462807502d609cc19e824525fa005c00881870256024c00d80091ea63c8c2da92ad09ce03a4873861505be48e445281b885bf07cc2da81a1071e020c2068569213e0dd4452848705bd0e3e0f9857107360e3c20782df970e11720b5d2fd0126006c00480111ea616d42db81a104e63ff47d6816b0c1215ec04180e882d71a4c346844108861b0c3648f4c80eb23142da85b7034209cc356807507fa182403087a70cb23ff40b5833d0d261a3416f86c9104905ae46285b70b6a01d420186050c120ff403087a702d609cc19980dd11d9196646285b70b6a01d420186050c120ff403087a702d609cc0dcd081067a50dc93b8009239249020b5c6ad034209cc26987c3114a145c32c943723161fac0db82bc80eb23142da85b7034205ac3e188a500ea068413982470c2a462c06082bd00c215a428b4075914a06843e185b50b6e09cc03a921724ee23da03ac4d31ff203a4183833d057a1f2c03a88df27ea51a20b5c8c50b6a09cc0b588ed286e002400b81112392237a0b5c16b030e23142da85b7034209cc90b9277011e188c052918b000e00dc06382af11ee14240dc82570c061dbc50c416b918a16d42db81a104e623d404d921724ee023c31180a52316001c01b80c705360abc0b588f70a1206e484082571ffa19042e286030bb642fc3b78a9f1536214455148f78a2e20a412b85490c2923d64628273212223b619e82af11c7044c91e88df81fe33ec68a822118e123160b888ed11c609cc36988df098211ac46248f3a4aa320a471c8ed11c519660048097030a209432c48ed84e605c426988eb0da61b5c32685a30012023c0d78c8291d70bbc94748e391c605c436948e9855e1a142c348e391c6061c51548e382e209cc31381011a46237e1ed861311be09cc3f4c24506791e5608d903f100a0a6c3ca833d1e3e1fa246fc6170d0a420246ec1a11051235e414861091ab184c2a18616915f03749cf85430c25229626986a90c8a1b52420c59329050f4e1a283d300c11f2606e80e308061f2241cc10727d633ec1108d14906f1fac414c5db00c22eba3f5c61501a2095a3e4d30b009505ae0a8811b1fb605aa3dbc0e9048e184a3aec21719a11d6e00b87ea8a7314e467a472d88161eda375cdf704463862363cd7b119a36321e9c3fd07a517764d9894715c25234516428f8d8e0a3a166c48522da3dcc9db8dac853338746c782231cc90a3e4528d7e830711e40c14191906e20a20c1c4d3218e4ff4a644171851e431c19c8171066e0bbc0c182cd157a055c0c891d92782011498385dd0d1a2c3c8fb8afd299211e40c2894f259a0a94114419182ae1bac14c8afd23ee41e458787290f321cb431387cf239e253c0c88b048e5b1a34801857f15ba470c57442998dd6431c0d284d3244a335c21493fd161e2c1431384790982253c7ef82a505321ca2375d0c7020e03fc57e894f09a611e49fe842989a610a22eec18d1fe5170e1128dea86070c0c10b821f1a350c0e635821918e508a64208838830708a40c681870b860c0c0c1891d0326207c51645c383060bbc0c68193030e) (ReplayFast.packedGroup 6 0x62457e8589145502a60bc83650626062426682ab08e2220c4408a2b02a22b7c2d68aeb01520f841d482ad15022b4c23d840100fe03ec2aa87d50b8a453c22b865b073e4ccc968436586260fec2f183d708ae453a156cadf02f20c4c91592bc82f32acc98c889482eb03f40bc84cd055611c48df8af515be02e41f691bd201e3dac2d687b10c6218a42ab84f11ede1dfc7ca86990d3a41bc7c788e511ce05d20bcc37102f20e1c0ca417986e2052a0bac7a90eea00d20a5cab302f22bd207ec371158903ee1d283a108ae0d941a493cb0b8a1fb2055c759029502a608d885b01fa03ec26e84cd055609842ad83290ec61d943b38f1f1f2a1ef40ba82ad25a202a405586310c5210cc32f85910df5173e82985d686e306340c989b1128a061c1b88af4829302840a4458f81721ec42b8cf951ede51da2b4c7251ede3c7c3d894b08acf01f495545538f5e1ec43ab8f6f02973e540a5417982f22b122a7cfaf2801076603c9134816b02d40ec4509853a38b227cc2a1065112ce10e8e5e89572bf494d8afa890f0f64030438f85f60e3c0b643d18236413a1e2c7b127bd0e3e0a7943886e302e43d88f6f296628aa04ac6b301290c5690f83c4812b05842728315220e0254783415b856a52920a5c1570296510a0acc11b06021a649f2862f0c7a0a7c3b187650ece3e7c7b48f1f15ee3e5438f842d0cc605640ad93b527764034839858f009a009c37d423f88da1e0a0bec2db05b21e9c25b412b88e63a749b286ae80e30e143fa92da801b0ff405f812b071e0604243817d04e21424038800d0bb602fc1fe837102560f5424f84b1075608fc28b85c10daa1874a11423f8a0214bc13e8db0801b09c40d0800d01aa37ba006c00d04e20ff405280e880e306748bb807101d1073611f806c82fb121c0c0838f09f2176c1fe80bf04de14240c382b7096613840be805d247a12ac0e682b70e1a0f447a0931689570ff405f84e1247a115c22283d50956416415b84e50a4e233c3478f41262e0a741e84509821e00e401f80e886e3174c1b841cd83b2073401d90ca89f313e424385db04de061c05f812b07fa139425983d520b2138430a817d09560eac22284570a4e233c2e0868f10ee22f227cc181030e0ada243c26f07fa50aa164c2c90aa6242222ecc5b1b66076c75e440d843e38321c7c0bf07fa0e6c1c743d393da13b21cdc31107350f464538a7c8737176c259438f830e0bc2199cd131c720a3470e430b8af60aea175c75b24750b7e25182ea855f0b7c157822310650b7e1418287249d09161228e691b320a4474042bd98ce22cc67a42af98fe35f41128d94802f063400b42458f2e368c1458ea48427490c91f40839042020c39041df8b6e48947fe8047217e457a041c283050e22d200bc171002e020c02081dda392475c3694011800e004405241d1809e14f48ff41c58e4643120dcc75b04f905ae015948882570d1c1e941118702151a00bc273002e03ce72380bb8eba383202cc54900b102d605d80b500aa03cc71d81bd1bb503ce0df94ba8177368c6c681dd038a30bc02a8d68816b02d462781d1188d02d60eb9166812713e42e7408384e6005c036ce0d265a391a02bc345068e0f44030401784e6015c0b886d3002e020c0368c831e620c1ca65408380ae05c41398082802f05c402b8273002e020e9cf8611048a320a00bc01700db015c0b886d304e60374457816b0c25005e0b88555016a015c3698627030e064c00b8273190607cc3db840307fa024c4bc897312ee01b44b7405780ae020a049c9b315ea1e54516405782e2024c15880cd0b6a16dc0d08ffd04e60ccc07981110426180c2b285170176428c3128057115502ee22284590896114402e8257017603043c640f383421f0c0c982b1247a005c13980dd03be044c0dc40578666061c04982b1019a16d42db81a11ffa09cc0888ff90936127481c82130c061a242b2845d00b603cc095805704ad084e00b829b056206843e18193030e03342da85b71ffa42fc157923d04e61854121821301aa1dba157caa5143a268c49b8aa129522a72109c1a10f86064c08982b1247a005c13987c30372077e16f89b2837325e441c891282231a143208508812703340d09081016a0bbc1838092819b0d141a3806107fa445205ac0830666020c0b881a10f8609cc05a92fd0036024a05ac8a509a6068436986d70c9a1aac2d188dd00364bac30885490a2d025e0478f530b461b5a041c1710326005c139833d05f60c2c2ee401782e209cc04184d3002e1b4c1098403012e18448d180dd1906525c1c7857b0ca9025e04184d3002e084c1fe86d304e617542d0806103423dcc1cd407582ae012e9148940802f020c269848700ea012c7a992fd0012005c08880b4809716dc1398097009606bc920404b812e16d40418009286e40e404184d304e616d40049437067a0abc00786c90b6e16a424f848700ea06840899081247a4fc43e48ffd217e4c2c02580cd04ae439c30181b9107225c20dcc0a118e206e4083897483730f7c8e681df1269025e0c380830d9216d42db84d3093e127424d8075034209cc90b80dd24ee023c0638623014a0354873918b207223dc003800b055e188409582bd27e242fc3c682570d1217143b7892f126621444984083881a1b5c041808f1ea606e40524083881a020c04b81b9a316))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ce180810713690f3e26387cf21a620121e5c2311c190b2e30f8a34826704cc0c7813309f60b2c1e58181157628cc84a8b0287970b2c09984fb03020efc1e584c705fe097c21943cb94424a6c55a42cb80c604cc1658b6b030245c453c42cb80c604cc27d8abd0302018c2638a3505fa0f2c8d78b051dde155c3d8413382660f3c27d82cb0a2625fc4ae82ff031224ac94c87632711144e099886709f60f3c0998abb05970b2c49d851303122472289c2ff0d323e0c2c4828724250b2e34c851302ae1f5c17f87251ede1cbc3ab87650ff20b2c1928219102d144e2638101285e0624510413380c62c441e783bf00c6253c0318133031228d21e7c4fb0b220f3c5818eef0f623dbc4a687d715750f3e1df8699079e251c2898eee879f1a6426383cf156a1f5c17f87250e5e10cc2e7cfa90ff221c4372459180c60efc588894f079e2c1229fc19f033a080a20dd0b9083513ee2ee818f00c6177427d8b11129a04042638189285e28ca27dc5dd00c60624083863f1f221ac421684610eca1ffc27d86991f061b841df8a250b8e4ad451490c1143113ee31f8a3502a241e41df8ae909bb1cbc3fc92d8881305a40508a2686f3173c9d3413382a2137403184c70812040423294a70aea046c0b686270c5a18ec44d88970e4a1ca4395872f0e3e1e6483187f920e604cc40a859105360c74153805f06922a2c7dd8add06f20dfc1c087a10c0214fc27d45dd80c60efc2ee84c70ae20c0431286298fba4e22312cb0304be1fea2b8cb051dde1ec4588857115d1188694d894c8c3f187c8cd894e8c3f4cac2ba897c8bbb17741df8a2d146628d477786990a2517760c083bf0bba131c30f86250fee125c31045dd8c4e17741c44625898e1f3c30f894d129e1fdc7b246218d7a2c0c0a9894c8c3f3f943c28eef1145177608c90610536097c19487670ed61c7c7f28f051dde251a2e9d1711461156e2be878e8aaf1a7c0a884c70eb23e54165821f0d7d018e031818f0aad018e2ad8063098e2c0422f84ed0f623dbc2d3ca3102a248a4572455b8302155e031810706360aec9fd8413022634e2285cef704f90f8e24f85a687af0a7450c43d3943228947c28a26811311f43348fbd2109018e044831b00c6425a18fc15107a50226044818f063d0f4e83c83e30fc90c9e2f180611f810c7e1df8089098e097c18f845f09da1eec3b68fd7024d0c7e093831b00c644d411d82fb21660f4c0a8832720f22c0c7b783d70eca0c7c541443b85fa10ce19294470ec90f5e89b85e300c2406412584850cd20ad403d868f04060674a3643d3830228b2193d36d15690c3e9ff8b02827702e48cd87b11ede0c9a044c0890312022409d83d3077e0c3c334831721aa10ac4a6845f098e13b43da90630f623e5433493a9274e254c34b912727910c3e083945b129a117c26384ed061e1ec21e9c089128e04ee8bd813b01721ec47b787d7077e0f3c86a8aba879f02e43d88101061f3dbc7ca830e82770efc09d90d5160504ee2638ab50fae1cbc3fc93a88113022409d894087971c947b7872f0eae1d943fc944306460a1c7db413b8276289a187d06f274d04ee08d8ab7069a0c3c8f682fb282a2aba044c08927b20f2c09d891f1252055c1e790eb0802195c49143cf924e0fb4a63413b82a20f3c875840102750f3e89b85e302a2251c4a1845f0a150f2e044901905f615d41a690eb08020fec1df8a290f3628921a6c31b032904ee32b893e811342cc044411d8c4e4b62044c089098e102408e834d123e24ac494892702ae238409d8924869b0c9c39787f9146628848f483be864f1f5c510411d823a51d439787f9129a0efc8f4893a8277178c09d84b1226904760a884c708ca040455b816d0f9e1ca4313871f0f3241cc8e1829b054e4adc5468f45162d022633483270826117c1e987b30e3e1ec42b08f6f0f5e04e41e583df07ae0d349e684c7102a0d2c08083df08be471c894811d087602221a6c41308be0f4c3d88f6f125624a42d683cf0aad0226263881502023c141a68133054e01ac380870f011202b21ebc41308be0f4c3d88f6f272a2534209845f07a61ec47b790b7077e0f3e7ca877f0b5a0f3a1e5c3cb07da0efa1e7c3d725b10f2e209845f07a61ec47b793cb0bc60f2c53289250ab6299a1e5c41308be0f4c3d88f6f272a250a193c41308be0f4c3d88f6f0f5e131c19383df075210cc3eb83cb079e2532219c41308be0f4c3d88f6f086628f448f8a410ab704042d68557a0de13c2219c41308be0f4c3d88f6f02a22034209845f07a61ec47ca877f1ede25744ac85ad25b242dc1ebc4151f1d0c9e209845f07a61ec47b7832702ae41e21e5c92b10c224a2193c41308be0f4c3d88f6f064e254c9ca8a36864f104c22f83d30f6215849b582c5898e24ec556834b102903f657c894501fa0aac1b88113057603fc69c42ad899a03fc16240a995f20ab40c780a8855b02a41e58adf02a22bd40bad43b0f7103ee841816881530efc4a28af901f606240ba847101fa0aac07d80a91456046c15691bf15fa4f5c19392d523da1f8439d92d1100e17c437342ad9456137426883131e0e44142f1865b285a2bac5698ef506ce15645ff86f882f34d5c2eb417581f6062407e82ab15663d9c51540fb877e251457c80fd05562bd49bc80b881532be44a283bf15f603f40ba82ab0152) (ReplayFast.packedGroup 6 0x4ec0c08fc901f204dc17f80ed12750bfe17f84c10d4a51847ef413b83022534099894701da24ec34c84c105fe154ca3094bd01561ffa076c18101da04dc18d81810712253409d82b7125a0a7483083118c4e42c43fc876d264904ee4a6869908b2130418887b11f2a42c4313813b05364182188c4ed09de119c1ed893f00fe469209dc94d08b211dc4a0813b0dba24fc23383e90b6613c209dc94d06f20efa09bc181128d018e08e8063026e02e43d88f6f098203fc14f816d1f62053c09d42cb8946053c9c24137826e2ad435283d280c70b2c02f811d026604b407f8477017a0c4477b806309a6192490d406396061a6457080a100c504ce18d813302950f4e07f829f1f3e0c8c21e842d20d504ce0998181128904ce1658af4823b062402f811d02660f4a190cfc90c92134c20584e502c21ab419086d11e6a077c2104133960a2bf40c080ed1f9203e4099894e81db3f2432484d308ee03b21e9c11d03022c145748b110b1e253a024c04907410ea61f683a909dd0b2e14f82ca87531ec47b7877f1f2a0f8a08ed0d51faa45ec1d480790cd2060418b842b0dea018408e8947077e0fd41e988231f850f4e0c086690856250403083f510c2204c7e1411d88ee0fdc20c80b908d61ec47b7877f1f2a0efc371811d07a5106633480790dea0efc58185c515da2ad41f0869f08610fde570881f155d0fd6400894108ee0fb427787b11ede1dfc7ca83ad12990f8e96c8627075b16b41d686be87a70fb42d684f1075b3e3c837834918550ea68bd80b686431ab4445431f833e06841274133898202e43d88f6f026503b690d80ed071104ce7ef8abc816f017c18d814a80c705a439787f923bd017e02f818f016d017e0998063060215d402f894a826702dc02f8189146102de05b813300be174a187c31b1dda252c165c6f3071108ae1808a3082af05440ab8a3e8267017c05b8eef0f623dbc0c0894b020205a40508ae4816f017c580406380c62c3c02fc2cb031e02dc099805f059608ac8b8822b06020544083831f20f2189c3928f6f1e3e1d94570915d0142195c21787cd15aa0d242bc90bf1de209d41908a8285cf121415a914108b65192115c22b145a3bbc166c7bb0eda096c14e8328852f01f4201945c8457286415a91632282116c242857b04e201ec10591d9029902de165805f0266018c0c780b7160a28d455e822b0af2117c242807d0806517422b868b0c4e436a115c151061d02de05b818f160902de16682b5016e054422f84c7020e41e454587290e563dbc3cc874b0f6242342758ae907620ecc0d3825b045502de173810710d621a453090dd14ba09bc2bc807d080602dc14b42cd831e0b9c58283a902a2117c35684850fca227444c8627059a40242da82110ba20f8a1d4c2e7020e298486e8a5d08063d82187cae90cae2b72173c18f0ae10b2e099805f05ce0b2c02f8063061e253c48e829b0b122532187c2cb0536017c031830f2956119402f91a114650c3e23281010536131c7ee8a34859704cc02f82cb05cf1e941a642cb8266017c03183a905960b9c77787bb0eda1ec47ca8f6f098e0eb4519891d14324eec08082a707ea0ca2173c0630266017c1d482cb061e14d4173830107a62534263935522490f4e9ff93e1054e2a22173c3d312390b2e1658a3505ce14d44a78a8b15d23e1456e43ada53651fc4a643a98752018c02f82cb1dde1ec47ca83ad07ee188448e43f79dde1ec47ca8f6f098e0404a3f8a33101e4eec1fac22502d10eb61808a330d32477c51342cb89ce0b2a1d4c13300c60eb4099857b04d2464c02f83a9061f0fd4516830f128d0fd61808a2c875b15ec1349193160a0ea623e9163278e465c202916d0cce01847d242e7a65629cc5b593ff12f90b1614e8a8a84eb0a74541413785fe2ad202fc18100bd000627b91fb0001017e0c4805e82630be4173405f8266018c02f8131026e3bbc3d88f6f098e24ec9aa91ae826f251c098c4c7020204c47c68eef0c4e1ec47b785611fbe20541a48aaf058a15e424090bf08ae100c1ce4131960a11942638ae1156a055c57784190cae0ea41a48ad515da15e424083f480bf155c031813304ea058409b813302022b8414f805f0c4e20143cf872f24f9017e2328101098e02840b487290e3e1e64098908d2386017c1a48ad50af2120480d90be84eb09d44a742978af2120485f83a50c2a19042a58fa484eb2c1423281070826044c263831b15d2437456e829f0f16189c9e9829707be09d457990cf075a00321b5c119071104de09b813b853e52048d84137853e04049be8323087a04da099c3bf0266063c099818100c604ec1b5825f08650dae2638a2d08be3bbc3d887bb0ac21db408392b50f82423450c8627069201ec15a8fbb144a4374513413b946a45c458241338266018c289813b21d60624073831b0632290c12f8e508277144c031836b07ee04ec2e7436b8a26018c1b583f7928e3bbc3dd876d1276253c17f938886d702f40318101098e16442e78eef0f621ed47b7856120c61f5c837816d02d2205424a834910062ac455783ed058a0edc24083f7263a0dac85a839c8b9f018c2c888671569164658287691579144e09984130a2643ac08980e704be041c690451384be0d342898557928e3bbc3d88f6f020e4d540b445138712046423287e689f71a64392872f0b9d)) (q (ReplayFast.packedGroup 6 0x2ae208ec05d161d042e02e8ab880c7017458040618c923f2426990050d5a077c368405d80be018c02e8061031e11f484284a1212e524c099811d1455041635a8efb0a2d018602e818f00ba0184267840b09be018c18d810b02920efc09b810526b22c441f1894c820b054408286271f06253c57484dd0f7d04167a392a901f20d240824137a9ae133c3348079067e50b43769303026d04160a884cd02da1cac7b7872f02f61e043b287f9129e2ba408285ad15163e3c1f083eb027505ee18084fb0ff5042e02e8061099e102c26f80630636042c0a4d0eb0c923f24912942d29160ffc023801d056e0fec07380ef22be0d7c885888b09fa1ab435b831914860efc724941d1d89042e1df806100ba535c26780630fe650b4981810b146a19a403c833f0dda04de7e186ae821728cc1fd8401144a28a4a148a2680c301740c7806081db1cdc8a1406180be018c02e806114560c6c56f90eb01ba04cc09b80ed27ae0c640508cd481db03b40854137a16604769eb810b823a042a030c05d031e017402f8061026e4f5c0a88afb077e251457e90a70ff63bfc39985ed1f2a205a09bc0ed02a242cc09b862715f6251455991a7214d04de85992b7053625147b38ab28267132c56f410b8fb22512076c2fb05fa5054559406180c6017c515405d80c6017403080ed1f9203e40858137069a00740bd8899026504de1a68857026748941a18fc9028a5282085cfc901f219241a6913f003a09d4516932b02162c12076c05d00c2018c02f8af5098204dc515909927ae03b43ee8177064603e414e82e7150103b684c8afc80c3018c02e805f01da01840998fc901f205240bdc30102ed0526260801d1f9203e41df90b71ede1d943d892b509de1b7c54583e702772b748608af282670efc7e480f9144e04361f6814880c30074030410b82a215149be401da44a0d0c7e4864909a611dc20584e30cd2406489b86a727f241ec19f868b0daa16547bc810b0a56145c00e82b5027e3c6c78c410b859e3f82076c0ed15ea130456f8a2b02a24f5c09b83bf0e620fb427787af0f623c7c7d48f6f22ba2bf408c8437256a41bc09d8a8081db0c6c859814a80c328b49958fc901f20efc582825f136901760858063069a0174030810d0602054407684c125361cc414b410d88b60f3407c830102ee196c1808151160613347af90d880c3042c02e810d05360c040a8937b05360182086c10b00ba0c041d6826f00c604cc1a681d90636043417983191d0605ec14e86ee82f704b42f38254821b0c6c0bd8301021a130494d87dd052f0c8c14e8a88821b0c6c0bd80ed84ea01862c48b0280bb042c0318133075a0d340ec8477052e0174335866701da043434081450d06109c1e98f2504de0c6c0308531273e0be4641410d80c60eb40ec810b069a0b14076c45b26360f3407c90b715ba3dbc23383c480bb018c09983ad069a042c14b81d904de102c18d80ed05e60c645218be7021a0ad4a2586ef00ba217a086c12d0bce043412ac1bb00f615ec1058c511d5200041c083771e5e3a9a076c26f063605ec12a82cd01da190c34280610a0e17542e0861080c3043418d82fb11320182076c14508ee102c7f684270936127ca2592ed01da15942bc835f000e0dd2166c26f063605ec16642c584de0b32086c4c102a20b12030c82900c20432162c731058a0c8a166c31b15160be4284417b84de11dc03d82b50af6082c29f820902f61a440db86431052018435a851704220be479882df27f9018603083fd00ad0a5e0ec8b0484ab11dc325856f0d1505ee23b864b02f506d641482548217018c09983ad069a07645168a35021628cc50c83d7059a06d418880ec836b28642608457052e06d2166ca19098215e40daca2508ce0b34276410b88ee0ad451a810b146615ec7cc86270d22196c98d901308ce2892085c57b04e20ad403d82090a7e0c6c17d8a43036e216408586430c96043635a851704220be40b1410b8af609c415a807b041206d4105853f08ee1a4422d866726360534085810d18260084799820f1e5e3c4417643f582360a7c7b441d98bb207621d6c13300c60fd41d683f708420efc260842b085a2c4454487dd256910b615a8b11060210b456d91690afe1a52216c46707de1b7c33887b102323dbc9b183cc885711dc94d82e915d110861df80790cd2018c09983f5075a0fdc0a884c108ee049c37690b305f608ec2f085e30e620c8c19280610536098483d8b5b0dde192c7e185670a7d106608c83cc87ef0efc519847705d2289a1e9c31b05e60ea618c8a431d550ba626083a882c70b8c0b182e8875b018c1d68a2d07ee0f4c5b243f780c60eb4516815126562c0c2668b050b123e0c3fd829309f605b21d6c3bf00c604cc1fa8a2d075a2c0c55a84cd04be10ea1d6cb030cd24f2c2f1806108ee13344438aed1f860fdc54192b50eca3dbc3bf8f95075a2b821fbc6692796178c03088871f862bb42e28477056a43ec3488ad50aaa0f941b385af07ed0eb61f083ac87ef17f437e87d309263fea1fac06306990f8e18094b487a70bfc5b343798c86192c19393ca82ef42dc0bb8f6f085e0f1209bca2b026e251217fc4cd02a216247c1887b05263d7a09dc0f9079904de08d8b088267018c02f831b029642cc57a84ab1455047607f894481db11dc34540638312047402f813300c6) (ReplayFast.packedGroup 6 0xa8419182fb1486498c03c906900ea419405484d302ce215c95f4075805a077c3d88f95059a017c51093b31465012e016807d00960c0412a404b809600b406181de809702dc016807d02ee03e40ef80750f661ef402f846900961e74134889d11320a8412a827505f64f5c23c84250db2189c3229101105243840538257036e06d2061c3bf0f761db4061805e81f718d408540b7805a01f40ef87b11ede13040a8816f0f661ef402f8469016e3dfc32d901701422b9a05bc05f005a077c3dd876d09f21ec47b784c102a205bc7ca8b110c6a089435d407d805a077c3d987bd0f6215847b7805f08d20b3402582a100fa45cc31390690fe228ac519842501f2102203ec05f005a077c3dd876d059a0a8419182fb0f62158402e807d016e28d442c885720d24afc05440b780fa0b343ce8a3480fb00b40ef87bb0eda017c16682a10652096419182fb0f661ef43d88f6f098211a402e831b146a01e47bf84470cb619b433c862714d20b2c07d8a7704fa304c213801f0cda19bc03c82f90eb6431c0b182110a2e14c4641407580ea00b402f82cd04aa0c041548a1880eb00b403a807d10fa017c3ce82a91515027632d901680fb00b418d807504aa0c7402e82b9016d00b602f82a1009601f419f809d0602054402f865d01563e7c19192dd26fa18dc24586a30d421d8c3b2842f023e048407c862715ee4b4c7b7871b0a7605bc28d802d010a109413a88d911b61bea04ec30105fe017c05588ef11e24dd4217809d16bd01f603e833f0276012c055805f064e2ad413a8af508f2134c99f93390eca189c7b7937f1fd90c9e055834485fb38ac1448d8c80fb012c055813b00fa0cfc1ba8385160602ac1ba83131e0e178c2e28f7f0cda115c223805f05420efc4438aed04c209d431a832715062bd403d8ae107c23c2c95e907f05fa2b521bac0ab00be4c9c1ba438580be02ac1508f7f088e115c32d8b03099a18d457092c30dba2b5423685b323a90bf62aa922c80fb017c05582a100960cfc581837504ea18d417e8af506522ad423c87650ece3dfc7ca87bd08ae196c35d8677202e15542368ae115aa3c2c03e936086eb47ac581437394e61e745364345862622244438275257e2bd219fc0ab145a0b360c0804a82af02ac55a413b81562c1203ac1df0f761db427c805e80970c6c055819500be01d4025833f0156012c4ab807500be4e2c166404b80be01d432e84db0712112408c845902ae11a40ef82a90f621ecc3dd8f6f0eda24b402583bf01870a842eb404b8dba24fc061894306ce10fc248804a81870ff406140758276055c0ef87b11ede01d449d433f89823eac49d41578156251a09dc387129d04de77a9244826724fc1a589408263131c09940ab831e017c055805d01fa41a43cf876d05421d54655822109f102ae0c780ab099e50b2055c05f068a055c0989087031203fc15581370156295a09bc05f068a04ec0ab413180be0d140ab82ab2606524c0988473099e017418d81370d4e3bd427a8af101ce1abc32282bb064e3a8a09bc05f068a06240ab80ff05560cfc238871f026e41cc2ac8a5c867f017c15593b082af062419f815712390cfe0c4805f2606524c09894d708e6133c02e8345129e1a9c77a8af10d5e189c40e833f12464ce44a8433f80be0a8402e831b0ab20cfa1afc38527610d1e2ac8e9a868b524c1df433f85763a6a02bc05706e50c46138855a8187030c1cd430f8636162a174c02b0e850b9e112883485bf17bc77c42cda066017a162c6670a550ab6a1e805e852f00ac2904275a682017a12ad06700bd08ae1b889d083bf1ee402f405d8ce601720ecc115185105ee29b841c82f314bc8134177a332017a086c31b021905761e185408263524c09841578602017c15094b71de64dd407c8767085e3d1c3de939082770aac2ac93b1026f1ef48db93730ced04c63f984cf285a039c06e831b00be19cc267812b05f2320c08ed0c719ad043615d80b6821719dc2fb86ba80c7017c1558635055a03fc24b86b110b61f8c880405f80be042c0c480628217042ca4980628217018c0c783bf00ba0c6c77681df027605440bc40fb8d660c4c09840b785f23a2a055c0a101f6175a031c05d1602018c02e81d90f46055c05b81370156134c260810d021604ec8bc8731023a426c22d815c815704dc0c0813b02ee018c02e87a3098215a4586855309da10bc7c980ab0e6505de02e8063157102de03180b682bb11e40bb832301f20a6c1dd8b0680c701740ae81d9045604dc02f8479021a018c2608a310fba05dc19180f905360a74543807b029a44cc08c86dd22ba05ec56c41df80ba2b920aec05d02ba2c3a0bdcf1f08ce11fa0aed18d0219017e02e805f15f104361df805d03b2043408e822b00c613043148a3082930d141a38486821b0efc02e810d00be02a409b814909a611e40ec8063098205ec07c86d91fda191455c888f14620574193829b053a2a1c03d814d08b6402a0bdc06300ba1e8c0bd41d9830204da0bdc177146104361df805f00ba02a40ec813709a611e4086842306860c4c0bd92be821b018c07c805d021a2b920ecc3bf0293017c02e80a9026e11e40a4806282f70174447414980ba2c341748ae482770174518413780ba252c031813701721ec47b7805d0b4d04de031805d0276252c02e8136827701741874137903e))) (q (q (ReplayFast.packedGroup 6 0x3ae40728e472482089401d91c91d7d01961da83b31d7e518c758403d8b6203cc9208cb71d7d00ce01389e319a2316c019803d1c8e49041128f2f1d7e3ac4a10837f1d7a182475c403d98b6009c4f189ef04e2268c01e8eb90c1e3af422e8f2f284100f61da83831d7e182c75e403398b6009c4f18cd113de02241608a0907d63ae420383c100fa027c2d88ebf006616f42c6803d0b3603ca01ec0d319e2013479487491c1900ce612852702dd009e04482c1018610140c787f31d720194a16803d01b603540638e4718b633c40268ff11a7e009c706921910823b041258de3038e070c10c8ebd0c063afa013c065007a035462d80c3080a1fcc0c78ff11a7e009c0638cf101b6391c1bb808f0c4602946d9804303a63ac48ee9257120a00cc381403d80ca064c06184051d721fcc66880fb01c201fc01e8e47139a096c4cf40fb80ca030c84e84050112095472380e90176091c30986150422149c2e0406580ca316c06a80c3080a1fcc0328c5b21de3ac412a8eb919a203ec4ee837d1d7a07cc92040658186101475c87f3031e019466891451d620dfc48589e11fe2040c69f40658186101475c87f300ca03ec4ee838306fe3af4758857306b5095613780c384ee0954723808917de2fc406184d10d5a1b5436b852f0b7a3cd42cd8165114202ea13bc27718b609fc66882551c8e03743f98eb9228a3ac41bf89e50bf617cc2fc8ebd1d823afc29385430b02165487585b884ff0954044809b0186134435686d50dae14bc79480f284ab038412a8277a85a134406142558112030c26886ad0daa063c36b852f1e52383412a8db30436036c66842558b0a316c9188f2f23b20d5c7458d3f1d7a04bca10890a80cb063c07d89dd121a01944cf403d84aa0ecc75f803d1d6109d61e58cf084d3089c6d94255876a0edc75c83931d61016e341805a81f71fcc07d8eb883bf01fc8ee857d240505660ac8f6520a64f9207dc3b5076603ea0eec32315ee1d8a0cdd32b158d02260448189136506169cc89da82ef26a495d89a682df508475e410d96922d3c1f58b58811304345378983011226ca0b6d2ed0182176c270849f088a4212044c16d011205b41fc85d9031e524c4d4816f04d2101430a86130afa4d4c4f989ff140a4a1c4f3416d875205b4511416f861e0afc7454137974e1172086c0c3021a29bc0ca8137075204dc268942d0d4e3f3436b852f02de448c89b416f89a23bd475e816f02ee271448a9319141905de0bb8185138e15644de4185a63226da0bbd35b122d05be4c889930ab2261a09bc4d1285a26140b684d11f9a04dc3248113059234fa09bc9cb13aa04dc4eb416d863249a47554167941a171c4ff4163843633420afc2371bc5047613f84b6821b063c4d9407d8b7e01f475f40c38b7e030c75f40fb9d7e4cf475840f18b5a26b2061c0c313e216cc50740c38b5e16c44fa407d80fa2d942d88b5e8157282c9a189ee812f001426584cd166501d629c82c7042a22a202ec0750072043409680ff1a7e044c269805d015600fc08781dd27ea03c43bd809701b601b2055ccd101564c1c08f40ab9d7e1b4c11380c280eb00e4086812d01fe34fc089805d00ea11dc13580ab1fe64902055c1850226431c8ec9307008a321c7f38cf7021e4fd4a1b84a125f24b3203ac10d025a00e407f8d3f01f62c0c0558039021a04b407f8d3f01f601d2055c05d021a04b401c80ff1a7e03ec0c380aa80bb0434096803901fe34fc02e80fb8226047423984cf0fe6101406e80e701f501f62d785b316b900e603e817100fa064c0af8b05160600e4516415f830e01f20abc1c71ad102ae5b48a73299a2daa03ec10d000a2b1c17c86b901fe01f40c48005159e02ac511407d85f2134417886ad01fe04b403e82bb285a34e40898473023a1fcc5788da3080a039c07186af034e4bec09d414b844222ea09dc00514f9047e1359240821b043408f818d128d04a62808f008073054434c8038824311e486393fd28f9047e02e810d8326043208cc5bd0b324532086c18f0059042e6d78ccf0436382a07dcc831bde4d9479440c3a3b236ca055c151000a2b3426890eb0f4a50b41fd83bf157e2b0c56084cb1eea18ac0b6407d825a0a947764075a1f22c02031c0051581017e31a80ff0d621f8c38e910280bb0014563402d927a001600280ab005a04b418d83bc807341045704005800a01f403a4005805a03fc06186db0636018c178805f055604b402e82bb00ea34c418b8fe1017a02dc7418e6319da00e4087819b1896008c01f8047009a32fc7428085068202b43898715000a1d7c13b83048187018c01680ab02ae0ab4582406381861b6c01680ab00c603ec085838704be0dca085c38714e1030e01680ff0186017c155812d015601748dc911b01fa134c516812d0712112408c81291eae486a07dc02d00be11c405587e702320e2451640c380be00b4155812d00ba043205bc12902be50e203ec1df0f623dbc260802d00be0aac8d8825501fe04641c74075815600b4096834c809718441df402d809601d403e802d03be1eec3b6805f059a02ac18d825504ea4cfc17d8a43029621cc43a92be80fb012c01681df00ea1eec3b687b30f7a1ec47ca805f08d20b34150825509f20bec521901100f2405c07d865b22260efa03ac04b005a077c3dd876d0f62158402f82cd00ba) (ReplayFast.packedGroup 6 0xc343a08f3719a21c1c38b874d010a206405680af04c621742e38b0484bb32dc05d40eb81d6097213bc4fd0a0e170213acceb0436339a0fbc1f707d20f7c592413d827a2d545ae83dd16c109a60cd8a4c84bb3acc62a83811d5904365a3810c84b7002c13c42558af648f20fbcb2707ba2cd20f4c57b056208120e8c44f029905765dc859d170900f6293931d24dd009e01e81d10486009c01e815d03d63af475f81d1045a184472385f7077d057601e81d104863afc01e81d1045a391c76085ed077e3afc1168e4702ba1842013cdb31d7e009c0e8822d0079074601e81d1287e3afc706821f1e7233420e8d43f03ca33da0ccc72326e100f601e8e471d7e072467b82250c4633420aec225044633445c58db280a3013ca03403d9d7e378c06d8cd101ce033c75c8cf100a200f47604125824a05fa07dc85317b103ae0758eaf0706314a075c37d06fe315a072c485056d034e6778c65044e339a055c1e903ce02aa01ac773006902ae1d3833c813f2fb45f484151731016e2a4868900b502261118eba8007000c057408787020392032c81b1d6100f6119840c806f06641a087470ee21bdc106835501d60b047618f211cd900c602680ae804f088c7234021804e038401040278042074401885330076009c03f81ac804f009c668803d1d7200dc75e803100423cbc0328eb106fa2772013c03d006e00c401081d1174e01fc013403d81c6008201bc03103e60082018c0312481009e7238eb91d7a17ec01081d1004e518c758837d13ba27948ca872680630354010c1d118b60084018805719a200dc75c809f06ee00f47588f2503f2079475e85471bc5015e29986071d82188c5d3928301be383406481bb03ca3af475c859319e2378c2f7815c806300840e88db3010e334401880891d7900c662d80371d72021c668802103a200cc1c180311d6214c402b40898c16149c7949252810f00dc75c8c5b1b6600a401081d1019233c4026808706ee022475e845d074201ac02185310e02029430387ab011e3b0416f8e0c811333c475c81d1004e182c7f18ec11e120f0c4f583ed13f9021e0e88021006e3ae462d8027015627741f689e50c1609c422e899c806f039c010cc5b03a2391c010808919a200dc75c809f01a60e841a1912d08ea0e941b680870b3602ea069cc5b0042022466880371d72027c0e88e47017632dc2be923c813f3cbc75883b306fe277201bc0890042074401b8403013d00de62d8e47011233440e880210a663cbc75880d31d7a03ec76085f1006d034e0e88609013f32dc0794089804245dc0e840878a66067404f4021a482316c069808700420e84021908b00d900860438eb91c8e36cc0e981d1004e149c03680190eb6004490b808f0b3600842de804323ba44ec4cf83df1341021e1bb81d12482391c6d981d30052032c67892570e021c2479b87ad010e3af428f886324be022403640d3a482034c75c8c5b015626aa069c1d12482030c0658cf1010e034c75e41d183ee3ae40e88cd11d7e0ed44d641f781ce07da125ccd104d23afa0fbc1d103ab334475f82251c8d074675f81d101be032406b8eb919e2316c0ea86232506383475e85190bea0e0c6fc8de303ca3c9475883a1076227720eacc5b1b660874706808f04660294760804305d23ac20e8c1c90c4633da0e4ce4727723afa0e1c5fb038904de2ca86148233316c758942101c903ee302912281cb00ac28e925723f6497a069cdb30a3e316c72381d30052508492b87010e1201b479b87ad10c6497c044cde304863b02043c5270c1201ce2de859b00d9015e6d98c5b0436181c7068ec10b3608c4794947319e2179c75e845d0a3e14eca0491fb0abd015629981f6807b0d24a2683a0806f078410b8e0d004a0e0428e925f03a21f1c6f1870728120904678403186fa0ecc28e80308067021c0428274804f009c4f78033007a391c044803700ae01fc4d18073174e36cc0ea81bd1d7a01546f1407388063ae475f878f07620e5c7584057811200dc201803d1c8e00cc0138843108a316c02b80730afa477430a92750a6219842ca836d013f145c45285c080e7268c5d381d31b65015e62d8089006e100c75c803d1c8e00cc01389ef1d7e0c443c783b113463ac40e98043072a0e2ca088db2806f022401e8033004e210c4f789e300e6036406280371d72397404f915f1d620df475e86030eb6015a04fceb91d7e185c1d8809e818714c488b407398b600cc01389e300e602ae1c1837f1d7a027ea428eb0811300cc06e8eb9004e282401e8e470bf217ec2f98ebf1d7a3b0403ec527224501ce06e8eb8807b00cc01380d7007a09c44d180730c1604da039c0270066037c75c89ef01123afc2d983b114163ac435686d7008630942698362807b00cc06f8eb901ae032401389ef17de2fc450483eb07c2278c4fd90f1093e12c41d5803d28e6521c1d0403d804e3afc36b80aa8067009c4f78cd1006600f403f8073134601f4723809f1412100c75c83b31d620e5c75e8615039215346f1409f84ba268a03ec0e1007b00cc668802713de01f401e84031d720ecc75890c7248100f603e802713de00f4504407d81ce334401389ef1d720ed41d98ebf1d6201f4138860b13463c9422e407d804e27bc6688eb9076a3afc1d98eb10a6200cc50483e113f6181c08c403399a2009c4f7803300ca)) (q (ReplayFast.packedGroup 6 0x2712040c0051422421c4c8406b8cba0174484806b1399019e5668067020226a203ec005130501ce002890310222632035c6350e6a13248e0406788c618cc262841a80b30aac0028a1700b22652032c005120d016608d867c80af00144db403d8602260a019c0fd045500ae6068c15043a303a014c633079d009e262863308c64152010c04d1081000e01580cf005600dc62d8021000a33c402c8eb900063af41c180271d820f0c2f78056804f08dc1198de31c1a073c014400380b23ae467882a91d820f0c0138003006e0084002803d1585000e00180cf0055000e015803718b600840028cf10006378c0f78ebd00663b0402c8eb90bde0e0c1e1805796523c2459b40338056057c001cc5b19e201340dd802b00ca3af40198ec124ba039c3a08eb90e0e1c5c1c183c3000601aa019ccf10056316c0198eb9010200a61c1853d009a009c0d883610e82334402b87071b6600a4035403399e200cc015406598b633c402681bb005600dc0fc8db30052016475c80651d820f0c92e87410e0e1c5c03380b1025a0ef2032c02b004e149c303405981ce00ae0328e47006e316c0108005005601cc6f1824d1d82016475e81e10be22a62039c037004200140328c5b1c8e071c54b8a990056034475c83e701822a4a015c0651c8e00dc62d8021000a009c01580591d7a078454c85f11d82090c0cc405980ca391c0138059174e0972015cc5b19e201340328e47006e008400280271bc6071c54c802b1d7a218c2f887411d821c1c1568ba7224636cc2988029284201aa015cc5b1c8e378c0e380270a4e448c015406580fa01cc75c8e471d7a17ec01b8021000a316c59f806501262cdc1ef8b2e81273ae47238ebd0bf600840028383165202fc2418399149d01f6032807d03d60904036407d804e149c0398eb90376391c62d8021000a09fc6f1407381a201960328ebd1c8e316c678804d037600dc0108005004e01cc76085f1023214ec59f82630a621d343a2870f0f5606cc7068593011608342e69095015901ce0398243004e1654055407380ca3af47238cf10376008400280271bc622440e285f122463b02032c1bb055200ac0f58059804e01b42cd8f548057391c6788ec1004e149c62d804d004200146f1925d04f21d0475c87070e2e00ac7948e0d0116032a01bc26b006e316c01080271c8e01cc032805903a607846d98ebd174e1524301860919a23b0475c807d19e2090405d407d8a66179c0268085078602bc38c8793014209541f983770b0d01660328073006e01f4678824d00b2034430a407d80ca01cc2f38e4718b60084002802700fa3b04131874f0e9a1c1438780931d7a04647928db30052495c05382ac8127013401385270c123ae41e181c3015e0ddc1bf80851d62445c668407d809a179c0108005004e18143018eb91d7a0e0c0e187070ea2098a032c037019206ec03985e71c8e00dc62d8021000a009c67880651d7a01f476086150232098c3a78705012636cc014822124ae3344053c3770185024e2018f2e80fb019403e40739c8e00dc62d802100e63af40f08093032e029c1268ec10be22a9c0c3818d143e24e408d846b21c1065e0498e4718b601cc75e81e1006e009c67881971d82046429881ad03673ca401341ad9c8e009c0ccce0d00da085c5d38cd0832f090c0368027174e0b2a049c037012603261208249067a079c03640939c8e316c0398ebd03c200840028cf101923b0429d85f10232098c3a7874d0f8a1eac0cb8eb907060f0c049925e832f009c2988f291c8e037405d40c980e601f401b40ab804e30c4036407d848602ac0364073806e009c293806505962e9c039406583d607c40e6833c806f00dc13680370bce378c62d8021000a391c0e3806503323b02032cde318b600dc72380651d7a071c2f38021000a009c0e282bf19e101960e38021000a009c30186091d8209e475c40379bc6316c129807d006e3af40cb8ec1035a33c41188e0d00ca032466840658042086c6d980a11e4a01920d6c1cf009e497407387411d721c1c1c181c2832f08f462d81cf009e33c40198eb9070642240e1403381be33440198c5b039e013c0cb83610e820ddc38b80cb815e0f04203403780fa094c62d8de3009e009c29382c70462383411e8ec10b26032c75c80c919a200cc012821b1b6606b479280451d6234fc1d980370e7e0cec0d981cb1d15032e1188e0d01be334410d80ca858f009c293807d1bc6316c67882cd1d82039c75c82c70786013c01381b30e821c5c057808b1e523832166c0270a4e181c03e42c78382032ea268db280fb094c6f18c5b0042001472381c700fa0b1c76082791d72032c165c02701e632dc92042c79bc6094c03e8e47004e0afe123806d22ee02ea0e1c027280e01ac6688029174e36ca03ecc5b1c8e071c0108005004e33c40e18ebd0a4e01f4760937104f21d0475c8707005649ba0e1ce4718b6071c010800510c6070c3a08eb90e0e0374156cc5b19a24904a048f25284101f603e802685533f8c013425384ca06ec62d8de3004200140138e471122094c75c827f84f23b04891802684a703441328021000a378c0dd8e4718b6094c75c82791d82009c448912284f317cc0cc402b86ee0e4492b802b1d61094e1ed8c5b004e22440dd912319e2378c723804f004200140138ec104a6095c9b8927705f6) (ReplayFast.packedGroup 6 0x21e4002806e84ab018c8384253965a00144f7424d943600144c0424996fe2df211fc29d0542269211ecb91176508de2ef941e8443087c6fb420da18e15aa0a4c233046205220f1c0a7067907862b693be83bf241c016894683bb376c61c81d71ad107162b693c2837f301c5fd8415174506f63358481277906d60df8c2e8363096c8da4199805a01720c3cde7039e3b620abc199030e50940ab41ad98c6317420a8c1e8333061c61781bd1871061e62394251b190616811910482e7140413e416984d6462207fc10721b900b60c0802c817315e43c7402d805a061c00280b90f623dbc07f939302d100b60c3802c82cf09bc641415f8b3614cc2e0415999ba331433a8ce280b707c402d415584e2077a076c22501d90206002808080670f74019413d85424d1a098d3fb03590436086813c810f0784043412b86e2071208dc6a90589046618f81b48203096415740fd8522227a076c84b05cd0326335907c817f0f1c19040bb994622d2058c9ad135621444d740638602018a02fc05f158d02b64cb800514a9029e925888d03c6221204bc88d1196492a03cc0792775024e45c88c9118101e63f788090fed01ce65282271af501ae5268005131d018e3b187dd1e3e3ea4246848b252d017e00289b280b3030488f40399cbe233470c4029842e3862013ccc51c760894750401d832600e402c80270052134403190eb0312063ca1683fb003a049c17d8005026201ac03987d100be2582039c0051242293c0e28a490f36070a035c00512be291c0358ade80c7063c02c8005031206b403184cb1596001449e847101fe3f74511402980b2009c01c82f3216600a202fc00500e500a60c78189000a06b415d802901521fcc26784010256017c565809700f2024c97b800512d211c41e84093800a257ca668b3280f300145a194cd12c9017e0028a511242017c0b94029800a104c014815e80e724f4035c11929ba529a01cc1930072029c17a40598326009c03c809309a2063ca1680ad226a43ac2e283fb00b2273403589cb139e2b5c00e822a80b3024c05690eb07f60f6c0138079226a1714268942d031e007402c890d12162444487834b2286118426180b080b3024c268818f285a02b40c4802700f244d42e290eb07f6007405d812705f601cc05f805913f2270c4f080ed24e1016657f8058817f26fc57f8ade80e701cc05640bb9312240c0e1898b291e0712058c0330f0e16a42b091110da1016602c89bc815b26a404984d1285a02b40138ef5031e0aec04083bf13560d1c4db40ad8126029e2689221004d024e01382f3231a26e44d683bf012626a41508100812742cc4db40659966019472f40338696130c0194073a166009a01cd18d004f064c01c802680e3199499e8616804f26ec013807121d60fec23e8189031e1344842942d00e6273448489851396029c4e7846f22861e1c3c485610e3e01ac8e1907304560a6ca454073804e01c487583fb08fa06240c784d1210a020401e80731f39020614f890680e7260c57b80b1077d01c64dd89a9031e241c03881891372260c05d83be80e3241c013847d0312421425c9493007a26b48f989b90b6606c44c193230fde0a6c1538fa91332436432d93c680d703e47e482c880cf2fec60183b7171d0166237805880cb0edc729403989ce00e2014c413000a0b22013c02709ce0172013c027005100ce1b3877c80532854019802880b3130c081834b1ef64082019c4d1031e245ca1680330fe610141fd818902ce264c02c819313ad016614f830103b900ce4f3891713e6281408981030696351c8ac912d06b60d7499e8d591a06140400586d105161ab41408d2e805327cc0c98a1309922854427884d13ae063c48b81590312264a013c1930312009c268818f285a00cc3f9847329260f6c07383fb0052276c4f4819906be2842014d4930cba00a44e68985139624244ea89cf023608fa014c4730542020401480930d5a2bc435785b104be1b2c72f403380662ba45039031123500ce32e8033139a08ac8e2890880671974150802900660c047cf92dd092e046c31b8639122100ce4c3902d131900a64c490871219009e0c48059004e1fcc23984cf07b60fec2028401031e00a45748a1113d20664038402989ce01ac03280bf01920552013c6530052009c31a818f006500a60c78066804f063c014802680b3063c02c40679212276c033822a80b301644ec40338226246c9b48d58805300a401980fd038a281c41d883f015900a601484c50c6601cc08d8f8680e72614039899682e7294c0028994814f06144ea4093800a024c81980a680b3016448c4027800a24441508026819305cc06440bb82360c0405d4155800a26240aa898a83df02a411541d380ae2b2a0d8c69923be06c20e6c005134d071652580051319070e5228005130d06ce1528b3083634eec2628ade835b4d1c7764199854a246a0cbc4ff2419057e5a28653022634da08cc11b02a24dba080c18f120e16b4264800508e218d496d836523aa1fbc4d7865b087204e41f091212795032e00289aa817716bc12f9389017613ca064c005130620c441680ac817f00144248847122a02b44c8403d800a00f205dc48d264102c62e389ae815f00149c340ad8602056424683f4815700144d640a7939226f44e0865d0629020600280811229024e0028a112066)))) (q (q (q (ReplayFast.packedGroup 6 0x3b3a053c0e101aa029a182c3050ef10c4e563802d13510c4616d85a286171b44182c4d305d50bf60c682f885f7129c74742df85be17cc2fc8ee685bf3b6c2f68edc859b0b3416f8e351c4a0a1468d42df85be0bec1428d1d0bd2346217dce330bd238da16fce270bd2388a166c2cd0bda17dc6a78e79050a3a62166ce97059a0a146a685f11aa50b3673b85f11cf500061c08000853b00740ef40e58d1a0394345428b86160ada13fc6cb00c909866bd8d0f052a386a12acd8d1a420a54730423f9302017c4cd41cda8062ec41458c0682b718746ce411785fa3482032c0651b32045c74041399b7a3b7c14a8d4a822f0a546974109a2e22b7a078c27f000a0c42058c01d04fe017c1df801d01e202c41f28a5a81e30fbc1f38a5881630074531805f166902be00e8a5f00be2cb204ec09d1aea089c64f409d843a087c644407984ce0ae202fc05f05820c6c1784063800a08fa02fc1cd063e001404e848500c626e403c86b3212e02740e6831f090a001403189b900f219a4359801d0636017c41683bf01620bec37a93d50b8a26bc1f393dd0f5e1ec43dd81390ac21db495a8999056a02bc4d887df060a18fc90084930d3a1a6c2d585ad082e042418e40af803a0c6c02f801f05be02ba058c3bf000a018c4dc801d0636017c25f80b113320a741308f5b085e03c499140b1800a0efc00e831b00be018c4dc84bf039a027418f848500f20ad405889b108be1f7c18292011eb6125c07c85f90832045a058c669003a0c6c02f801f06f202be33480051e8a4f2c9ea85c5016101e600e831b00be00144dd80af04aa3e6c03c8699101e0a6c14e862702b60c5c1df415b8af61a4432d901308ce4c6c4d54063863e073404e801d0636017c002801f27b226ec057806304aa0c9414e825f02b60efa04ec09d000a0c6c00e805f137612244db409d839a001418d801d013a017c4db82a1059a196c3ce93d5077e26bc2eb83e70a9d0b360e68005003a0c6c02f82a11eda26c400f8313059902760e680050636007402f89b9136e11a49a687b31efe1ef404e42e985d20efa18fc31b003a0ef203cc4bf060201e218ed2b106d20f2218cd44d0d190c5e7f585ed15ed0c562ed92e2810302044d44311862227ec1f289e286230fbc1f389de8083010401d80e8861f32f463b828d19c50c366908e2b051a3982184d3650b810c16777863f26690c0e132828e85ff2ee45e1821517510a3e0b8949683c709b405a41859d6a36a41118e4080eb0cdc05a8273030a06443ad8075051e0a141498d2d1e82370a0c2c07501f20b5419b814080eb0cdc0c680b504e601d416a82d1031a078c7f9814080eb06447f98074801f003c0c24061801e018208cc00f02310416007810485eb003c3ed42f3801e3ff2174c00f11a50b9e007909e82b7003c0ad42df801e3f0a166c00f257d0b2e00791308593003c79942c7801e51b2162c00f21450b0e0078f72857f003c35a42bd801e145a039c499275e087403940899b560224721410f821e044c02394c885470a8c56542af993608cc64142ad948e00144c4427fa71e2c9c59a83e5167d03fe4cc801d000a09fc54b8a9501fe2a3a155c13b13310aa605a82f884ff0074002827f152d098e1318be4854f304c122429d93520a744cc4299833226a213fc00515be45c450d427997ca2ecc1418bd684c72ecc1488c0884bb386c68784151c25096e5dc8bcb042e2e3a109cc13031507766e4821b19c5072e66e81b59b82086c70a411d90fe047207ec1dd0bca072c0da40a78322208436580a701fa0a4c15e416382c636ca076c21304b60a140768d0684b7170c64b42138606086410f8285194d081660b8225188d080e114814b050a080a0f4c1e9040a39941468e9e840b07a414982851cf9052e7128cb9042e37ea080c14b1aad02d608080b5066e05c410288851d420bdc0148d5723b21bfc7748501050e304c73f402985260a147748e7f11620b540148cde840b05c40a44203860634320f4cd551a560a1c69a419f8a5a4f040d78d5727de052e1428e7e820302d406282ef04d605246e280971cbe085470c82d5118604047334149877e16c42d78ae682030a244688d20819b0cd412240c582e20bda05dc72102020a640a58cc30516320205ac1710b7d020e0418212814f02ec6588d8a80df086c6d14039839e308a00fc039003e21da032c64f0b0500e6002882e803f007c01c83350342067400c80928073007c01c82ef034206740d182450d96019412c832d09d201bc6cc8dfd043a39fa037c1a1033a0b0c43940658072007c0ce81a3048a1b2c0d088ad1e3a34b414188cd24a100e601c801f00de0cac032819d033e02d44364039833a007c037832b00ca067c10285110a0a029c2bd803880df01940ce819f00de03140f480a7912614542828651014e223a062c1a1033a067c436824f012603140ab40a78342067431a8e611c3608546e4406f80ca144428280398b7606840ce8893077e16bc01c4065803e14440ce850503460cd4449826d0b760efc2d78e7f1d420a0c6e2401f803e06840ce81a31b6639b4036828306623a2a00fc01f0342068c1718872803f06840d18308803708249e08202802b01942ff8ade801f03342878503002a16f490b801f0036140c00781ae803f09ac00a401b814e326c0a48c82802b003c00f801b002a) (ReplayFast.packedGroup 6 0xedc56f82ad015e017c8b889cc8263103c208827d02cd04a6207841104fa056a07ac67b081e1044140855d02b6059c10f8bb8813f07d491e840b082203d49c6809e81eb12b424e853701e9027e0fa923d08160464796809e8233431c08c409f97d6102c094809f15bd04a64378b84823304640948855026200ec8eb91c903f6053c0bc817316f60a4c5c641318882112c1cf83a310aa04a408c81310882112c1d1852d073e215408c840f0816113c0d79003040215fc78b86550816027c07d80d6826314b422781af200608042be857f1e2e02d40bd8131029d05ee65b825a82f3053c5cf8293180105ce2d48225029e2e541498bc882cf2dec5c6828d1701056e5cf8c01051a2f42097cbf717360a345e7412988961104826944d074504662258441023251ec1d14119889611040f980d9073903d636b93f281af0dc44b080051221005e09481190252035c00b833901e904a600b80d7012605ec19780d7002e056c0b982f7025204bc90e8277003e14cc0d79307218e0afc0b38ac906e217fc10b825c82cf002c0b3417382e203ca097c01702e605c40974173802e035c2df812f066e024c91e800122c5056e06b8179066e33140ad817302f206bc005817102524c1c06b827d004d05e606b801701e609b40bc417b802e035c07941798b7e056c147826501ae005c05a80f282b7005c06b815b01ae005c04941738a66005c06b80930a66005c06b815b8672056a0b5cbb1176612da08fc6751b81005e2cd811f0b7a005c2e0411f82d605c429980d7023d05ae29980d70b7e09cc0b58337248105ae139852f0a66490417b82d50489059e251827d05da0bda07ac3031c11035e0b383b901ae03d48bb806c82cf03d40c98036823309b42df40f5a2ee05c417b818d1fe60cdc07a82d50b9222da07ac337031a3fcc8bb818b016a05c409482f7031a3fcc1398f4f25e214bc2cb859501ea030c6ce84a302320cbc176411982e204a429780b504e60bdc13b82cf018e04620b1c27518c9056e0b18ca4829706a40d5800b02e504be0368cf722ee03ca07ac4031f45015e1508056817309bc18a40ab8346187415e4071a67a44b48a28c82809710143f9816d04de012c00289b100e2001405589ab135e01f61a583168097012c20290eb04de15e405c86150ffa16542e0404b8096062403e40eda67a44b48a281668097015c8438301000a10143f9818f1222243400e804b213a4c2c485834b1d9e0f740b6890e8097001448890291231003e62c8c430446309a000d1d90a6e475c458803b01da05549f9815b0096474c30d8001025e003c60e8b7301ea05e2097c1291a35003e8ec923701da055402593db23a61434007829b23ae00ec458812f10ca080c1df819f0412090c166412f8002055402591d327b600a433980ed001e0a6c91b81bb23ae00ec86388b123b2179c2bd82090252080c6a28d4d048205ac67240f585ee0b640bd400182aa012c8e9861b0a1a4f6c0ad853727e603b400788b1050a0004432814b17a60bdc16c84b7003a1352000d237218e03b4014815500964f6c8e9800f050a03d409786730376179c2bd81291cee000473940f582aa012c9ed91d70076060c61f404b82aa0be405a8029218e476494084a301ea03b4007829b23ae00ec45892370af60824798804b0405060e0ad853702aa4fcc07691d7007622c49ed91d318922dd4608861b042e30ec9af817b81ea12da0adc155093e05ec094815a82f3306410b8c0a82b7055424f853723b2431c0ad80ed0202003a025c29b0095055601480ed001e0a6c8eb803b116248dc8ec819d0d9605e479882030b4a05520bcc1790d9a1b1436580ed001e22c48ec8f310536080c09e82d9096e2f4c1428ba082f31b2c0149237033a0bc417a80b4827b2f441428b9e805303b400791d9027a05e417b82f9110a00a46ab413d801e0074313813d02e2015c0988b41005a275c528818302a2393459d404b83d6012a076c19b01d904f600782a1003a05c409e83131352060c5119341158903b62d4800f1162476429b8f3101d900b64eb802d1681066e8eb80091016003c45891d903360894013419b85363c72013ccbd050a31da007c00f1162475c01d9237004e079c0fe81e11cbe07bc45891d7007648dc007802703ce07f40f090c71cb6066c72941ef9162475c01d9237001e009c0f381fd188e07860f0820518c1078686381e119be37a477081111da507861128cdd19b208940e8cf3d1925066e79e8dd482c3329410c8cde804f22c4007802682ab0784161414f970622fc5ef404b84860b3402540b388820742007c6cb001e02cc07ac6cb09420be417b832f0b923cc4176400f8946003c36580b3825205ea007c00f01660b6406240b391620cdc114400f863e003c07a84a3024248dc458920905ca08a40fe861123ae14dc32a8619095212bc00381e702aa185c1fe80b32895003e07a84a30a6e067431382b10242482417280b502c2053c00e82f105a6003c708831b00be066c0f7805f08be1f944d4431b815a00f451142b1816a03d445882b1063608a2158c0b5057503d625190c7116248dc8ec9281063a03d415a82b1063f0584174c01d032905860b082f081eb03d48eb803b116248dc8ec819d0452082417282430a1a0b3417491d2863b1a142bd8229016a0c6e16c82f083f707eca3c431787ba)) (q (ReplayFast.packedGroup 6 0x1c174402b83ee00143934021a2ee51ec9cf401383f23c52003c1810042001c03d84852816528c7a0939d05aa0b3c009800b0246505497782fd0d9605c401c81110d0a036c2cf8249007a4c4c53e80e1005500e63ad81908043008415982f9000e0084342801f0d96191c320815b000e1b2c32480210d0a0acc03d8039077e014c91b811d003a0604030933b05a2019c0d38131049a08fc02f91711529019e6e08dc50d8e17a411d8dc680c300f44d48a7d034e340c6e281070b622b7a029c167004100e6033800680430084859818d05e100860c682f1031a001c03d8485003e060491b82f90d9a1b2c36286470c8209e40a0802101323d6404b807305b208bc116810505f603240de803d00a603f453e402197622f541418be2800f001c03d82b30d1a400c6d6866704261a348018244802b0514122400785f201ec0108f25244a3ce40d28061010605c424280a70d5a4b1c0d4923d029607ec07b867b0356127c2518007001201c401c865909fa00540f68233046220f40c083d901ce01dc07d80fe814f01ec010855d036200e679c923d0cf6035a010c061010601ec05382c10d5a073406881a7176602b416782d100ca04fc0a3803900420c140494021834e30bc6bd8bb3046a08e411d80f519d2371c34180211b7a037c1c68fef00e502b606881a702e200740938db7030200f413480ef135100f602f803d015903be0b8800501de03c48b88ac481e300140b88181144503be04181451f91034603d8171030204ea01cc07b02e2121427e850723a200e2030c17105e2007c242905d00f605c403085b50b6e0b9c01c811b0c0651cc16a82cf04a1018600f806101a203bc175806505aa0984466826f04a903be068826f012d034603d8f39247a052c33d807104de0c32053c17105e1020e03d84851b5a1a348308667010613641534083829a07cc45b827b05aa029a03dc485056a020c03d868d20c205340ff818a80f701ec1338083056a44bc0918f4100020502041c267056a04f40a1807b010619fc0aa820a8107050c09e8667182604bc15a801f0d1a15fc2bb82cb058a1ce406884a301de1b4491d93070b36020a068c2b50d1a15fc00f813d0cce04bc0a18577058a0b2c89f81711826115c229844d003a061c07880d1046e101a078c6d1093e0efc00e817b254e03c20c3c6cf1e6905ee37482df0b421bfc18580828287050c0bd913f055105ee15a813d0cfe4764105413da2820aa48b48485056a1a3c20f9225118e3d6424282b50d1e04bc00f82c302e21b2c0aa82f104220642095c4b5095212bc25182e11e99043e01d91c88057069c01540a9800a02a202ec06b00ba05fa05bc01d032a02dc087838880d7007402e810900be01ac4c980ad02560c6c852902a821f1124087410982f6275a02ec00500ba061c084813c831f070c02f89ca827704ec11f418985ae0bc2072c2d51e4603920bac113003a26dc26b81de82cb184c1fe817c8133059477584b7013201ca0a8c40b27550426084815102e905ee00e822b02f6276a0c3c9d7005a2cea02bc17f00ae02a20c1d3fb13ae0a94484417f80ae26a20bdd38113a505ce0f48173044a05fc199417382f6123a054c0a9027900b6002801d005a05cc5284161940a001459d411181c2053203ec29b09760a4c1438d2880e30964446804502c2337c6688001218e338c03e807119b206bc280852d1b02337465e8287198a07ec0f381d1182d011612c8225042e3afc70c80011dd2044402293ef013d04461128ebf218e3b4c12c80011dd2085c70c81af035214042968d811dc239fc1438ea103f6079c63081111bd101c6022807080fb06a433d8071a7de0c3a025c0050fe6012c0b68071140e27a44fb807d140105fe0bf8293050a38a20bfcd1f050e34420bdc17b19760a14661417b85260a3465a40f783fa400a058c1e7029501de00f80b107420e7422c80f700ee0dba0bcc4b702d60a545d140d781ae0272054c01d015205448b891f7168104f600e8a4d14a226142b1812a823b04f408e82f082e745c45a0411d82e204720b3c2b305e1056e13788d6829f30145e68223176504f60a2811d0d961b3447581130c920aea08ec2f9023a0bda099c59b0d9e170400b85b705f104c654b8005134504be24282b5038904a60ee8e1a823b078c00b8119800201d2024c03b009103d60d380f480c7018c1518a7c81f736f40c3947918bd03d66e08d69039e30ba072c11d0e79035e187821f1dd2027e73f828d1aad02766fe8d0f051a386a01cc01f05e60392015c09f0056027410f80391ab502ce7e886f0813f359c6df81cf185900ae6448c79039e00aa033c01f058d015606d840b00aa03d456f811908163cb40334055a60e04a402a809f01f6027c02a80b301ea102c06b4129813e4c1c415810397c62e8c1498c0681eb2fbc07a81031056102c08c8f2d037d040e98380f5a73a027c07a8bdf17a204f414391d9180103d62058411271a4134057809f0166102c08c8f2d289a03d45ed8b8316ee2e5c5ee83b70702040c4b540f58816046479680f50252040c1428133179d04a620581191e5a2e6c5ce8b71076e0e0456840f5881604647968b8916f6040c09940af84ce3ce204fc09f03ea3ce204fc1f50816046479684af081e113c91e809f246e0cd433d80f5025204c410f8bb91b020b44118812f02fe) (ReplayFast.packedGroup 6 0x8c121861503e200ec38640238002489c013806d0b36490402880ab00024904036808f1eb2005c3868255014a0ee401182070c060a2c0968c5b1d8200e46f1405187722242013c001004d013e000923d004f472c01394228093000462d40458002391a020c0011bc500c61e18030807f016c15c403d86fe0ecc5a89408807714a40554039838e013c2a8403580023afa016c001248100a600080ea804f00048ec9241118600048ec806c8043000420782ff0342166c15e401f8002134c3968825041a2eaa00ec0010c0a182406c801b9d62391c6788ebd1d82021c62d401580022fba009c0011d71004600093a4801b000467b400b80021b4a004c0010495000e0008002800f0754000c00100420bc417c8011000e002c006800900261b2c9838059047a014c122829105ae0b3c5d88c8f030e00e4a39811f002a00140508b30802b264c02f89d68027008417c82f10d5a001c008800100e6476436884d3002a19ec0098271001a00240058056801b008400e800724d6002e003801100420be4178801f0302044c26980bf012a06640c182bb001300043b08cc51c064c1c037400780420bc400682d700220be4000801b000e096c9398093030e438c0168533001216f490883fd01820102003c02105f2006c365800d0076009c0c5800b04e2001a005c02105f2006c365803b001a009c02280e70272000400882f10d5a1b3c16b800b0b3251cc0e58383019e0b3c01c85bd23ce14c4979850b074202a40c74027819e0be436782f1059e0b5c356801d247a14cc02a827103ea16f48f385991e6a142c412845524b5006e01082f1001a0b3c01c801105f200ec0008073002a431c07388271e6210a456f81ad029600040398015289a431c0dd81f50ec200a401e8353053e06ca006c01100420be417886ad000200340398015003648dc0fa8761004e018402881008037000406b400d803a1b3c365827f258e00348e4853304e207d4a2680cf01ce181c2de80490b320f540868062802300d4008801b116200fc03380af061a017410c809e80cf006c8ba80658a0206e201fc011003622c48ba85010eb6000413e809c803700d400d4011806a004401082f905e21ab4000801f022a00fc18282eb1fe60b2424d84a517763014090821d02d500d601082f9003a45dc365803503b213949358262806b008417c86cb0d9e45dc17886ad000209fc02282612866062493a800b012248441e08065018e037406d813904aa08546748db91a06022c018837f006a1c4a032c02105f245dc365800104c2372410a80db04a9002e00584b702f2301a00dc0db0035018e03e8e94801b0004006402182e20bdc05a81e3002e01d4010801480a3431c000821f1c26513470a93ed0eee1c241c081bb03ca01446e640618076000461e821f18c1011601d8c2f183e0a54631403b81aa00ec022405d8002386c77482191cc1006e00086c700361baa02cc0010125014e0008128800f0adc00382b8808b000407080928077413401d802c807b3b941498d50805b472400a40299dae0a4c6a3401b80021b1c46684b2802b00040388e5f044232ca006c09d061e085c186400b981205ac14a8ba48003000400d82f11e7e002a000c001001a0b54014800b002a0332014c00d05a20b54000801b005200e40168079028100b601c811d04ce018c6d181a7055500a60008267246d006e19c8000801b031417840018052003479f80290002006c04b4029801a00a200dc00d003600a600582f08037023c7ac801b001a0bc200dc00105aa00f400d82d1001a000401482a90d9600e4904814f0d9a0b6416a808f062212dc01c83af00b20efc0a0811704be0a6c084819900d500a600682f90d9600a429480dd0c2d00a600680010d960bc416a82d100724c3c366815101ba50ac0be401b801a007c205801b00521b2c32686450d9a0bc4845920b088620a40b24029801a0be200dc2a91186000400686cb0c921b340a7840b011e0c44072948729a20aec0a0400d802e006c062800d0232031200dc0c5003600a403a401b802a0b5400d83370175006e00a82d511860cdc45b401580160cdc00582ef05aa0054154802102e64f0433d86110c2e038c121801a802b0ce4005400d8016003400a833506310056005800d002a0b54016868d278205ca016c3370015005679c947b0979003600582d5019a0194461809680170b4401c8015218e0b6c168800b01f24f0498382f90da20c2c26980b7028a01140ac8161005a0032022c01500160be416a82d10cf602dc0a29307008a099c78e400d82fe37d456f801d04a61b044f9400b80a6026c00a82d500160034137918d061a01c48e481331592060402e400d8016014c00a90c705b20b5416882a9196e10a4022830d046208cc09280b300b9002e00a90c7003a002c1548429032a0aec903819902e9002e16a801500a6026c108820f05b60b6400e826f061a01c429991c902661704005819509ca0aec006810320bd014e00a82d50c460c3a00ac2d500ca0b4417c80b705aa00540324039824e00e201ecbd517620a245d1403985e200e400f803d017e0be201ec039000e00740cc803d00a6018414d81df1362066400e89b308ca06647778fb30f6605dc38f836b026901860038113007a00e40cc80811a71014e14c8038807b00e401e8007053900f60cc85ca8073))) (q (q (ReplayFast.packedGroup 5 0x17c02e8045006a004c00780551e5e17e401d405f801a011402f803480ab00d4031808f0432188c02a405f800611eca628148808300a48ee8b8a801f0174009800f011e01041c194850111003600980370c460032022c0dd002501060078035010e00ea009c013000d00e62688002802f04dc2e040158942165c1628308802702040098cb70059004e00980150806017401b8f2f007d005607482470c29004e024859b0026017400a80e90482005a012d42d0005005e293859b0b7a15f40228041038e00ca00ac5270125004e293859b0026024c0744013808a004c1bb809b017a091c0608241004a005c7978014804b0ddc293859b0b7a524c04a40138136004a00bc017021a04b4030806f00be009401c409b8a4e166c049c6090b79021e047822306fe019a01fc03f0125005e00b8194805300a41d0805c80ef005c0e9405d8196005c55f4057802e2b3201fc609002500ee031805d06fe01c2009c07700920dfc00940338556005e01d81930066005a01dc26b00760c1c06380170c46015c12780b1010d005e1358017007d00de00d803e806700dc82680328003000408540998002034a04ac00101d9003e000800e812700040b7408f80020612045c001055d02260008088810f00040b44083800235c2040c00101e501f60008c9080f7000466540798002331a03bc0011d6101d60008e0480e3000471f406f80023ada036c001199d01ae0008dae80cf00046d340658002390a031c0011c8101860008dde80bf0004664405d8002310a02cc00119cd015e00082e280ab000470340538002372a028c0011bfd013e0008cd0806f0004003810f006d012e1128034807709ac00b803b007f00040e4403b8002005c1358cf703aa3d4427f91748067000401b402b8002058a013c00102b900860008e08803b09bc1df401b8002005c2d4924100da023c7a9918d003a006c00a80a51eb20ee402181570042101493d816d0c2a0e842e2804b151e2a4454a803315250086000801b248201b41dc8157002a007400b80dd000204c4920806d011e029402183b90c2a004c1d085db00550056000806d0b36149c2e092411ea6007400d8603011e3d6401086c90d5a2fc400a8027009d00ae92c802b000a267a013cf530b3604ac16e80b91f9500860008db105ba031c12b401b80020074920806d0b3606840478bf1002e006c293854900420af4027861d007e3d64386401b800201b412082432482185406c801b0047100c061401d800249040118609003a0364103401d8002008c920806d0b36009c0d08241036e019400085c1057a229493a801c80470004920806d011e166c0138f59244e) (ReplayFast.packedGroup 4 0x6c0ed81d7038206d4028801500b63d2a00dc04f0092006400b802b0436003403a8525005e000c01e80e70105006600b800304620082007c049001a005c00180350032007c1bd803500e6006c14b87730f220dfc1d88e6b001d007e0738002803708c404c401980f2089c0334009802e002400680030c1a182c0144017801a000c00b80e70051005ea2680028027005c001400d800609bc00180db0019003e119800e801b000c00f83bf001a00d4001808b001e17ac073837a801f01b4113806a801b008c298800f0b7a006c00c8013001a0efc012804706b23f2402e819700ee15640e54025801e006c01c802522bd008e001801f84ce3c9200dc00f0b7d006600785311e51005e1338032802b014c10d807c8027003c0068531225a3ca4010400f84de000a006c00301860034007860d0c161982007c5bf00720092006d2750816030c0218531000611441b6826f0b7e4c1401c82c51e85000e009800d0006010c061853124ea11d400c80a521160234048801f001e006c228836d071600543968016803f16fc2c282c5003d006e009800d0006030c93a8475001e1b743308b8b0035003e009800d0046000e0078003001e00342df800f001a161402290eb001a003c01c8029285a1602007c00d002600fc02e8403008200da006c00d077e)) (q (ReplayFast.packedGroup 3 0x5c00a8009000e002c04b8019246d001e00a8009012e01747978013000e0034007400786fa001a00cc07f0001005e0878000802b0384000401380f2012c038400f80ca012c03d400d83e60002004c0d50001001e21a80e3008900164dc800500ad000e01b815f000d000600080db000500060068049002e00bc004800f009e0064009806700b2005400f80290106149c891800107660dfc042804d078600c438987110e321dcc382870b0f260d441a7806901460fc42918152802b005c001800f0b36099c116801b0065004e009800f002a166c00b8003045a006ea3980f4802b013c10d800f002e01240018027047a) (ReplayFast.packedGroup 1 0x7000a000400480108003000400e80d50016000c1df400b80160efa004c5e70011000e0038002801709bc04040098b7e001e0048015005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27485 : (runProg 6 (evenMask 217) (s27485,get4 s27485 0) p27485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h26 h27 h30 h64 h72 h78 h80 h87 h90 h91 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1035,(R Z5177 u78 78),Z1035,Z1035⟩,⟨(R u72 Z2093 72),Z6694,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2865 u64 64),Z7593,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z187,(R (R Z4489 u27 27) u91 91),Z187,Z187⟩,⟨(R Z1306 u91 91),(R (R Z5357 u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2276 107),Z6936,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3082,(R (R Z7732 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z472,Z4732,Z472,Z472⟩,⟨Z1582,(R (R Z5699 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u113 Z2508 113),Z7200,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5057 u78 78),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1853,Z6058,Z1853,Z1853⟩,⟨Z2675,(R Z7425 u30 30),Z2675,Z2675⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4112,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1107 22),(R (R Z5247 u27 27) u91 91),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2202,Z6779,Z2202,Z2202⟩,⟨(R u113 Z2934 113),Z7637,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4524 u102 102),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u26 Z1426 26),(R Z5392 u102 102),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2316 109),Z6967,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3117 45),(R (R Z7765 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u43 Z530 43),Z4927,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5744,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5081 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1886,Z6220,Z1886,Z1886⟩,⟨(R u113 Z2720 113),Z7451,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4168 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1186 87),Z5266,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2226 107),Z6819,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2973,(R Z7654 u30 30),Z2973,Z2973⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z4608,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1466,(R (R (R Z5664 u27 27) u91 91) u102 102),Z1466,Z1466⟩,⟨(R u45 Z2333 45),Z6997,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u80 Z597 80),(R (R (R Z4994 u27 27) u91 91) u102 102),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5780,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),Z7268,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3505⟩,⟨⟨Z992,(R Z5141 u78 78),Z992,Z992⟩,⟨Z1996,Z6456,Z1996,Z1996⟩,⟨(R (R Z2785 u86 86) u102 102),(R (R Z7482 u64 64) u128 128),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,Z3773⟩⟩,⟨⟨⟨Z150,(R Z4224 u102 102),Z150,Z150⟩,⟨Z1219,(R Z5291 u102 102),Z1219,Z1219⟩,⟨(R u43 Z2244 43),(R (R Z6880 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3011 43),(R (R Z7687 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4684,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1509,(R (R (R Z5682 u27 27) u91 91) u102 102),Z1509,Z1509⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7035 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3232 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z5015,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1781,Z5843,Z1781,Z1781⟩,⟨Z2653,(R Z7402 u30 30),Z2653,Z2653⟩,Z3613⟩,⟨⟨Z1008,(R Z5159 u78 78),Z1008,Z1008⟩,⟨Z2052,Z6556,Z2052,Z2052⟩,⟨(R u87 Z2831 87),(R Z7534 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3926 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1040,(R Z5183 u78 78),Z1040,Z1040⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6712 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,(R Z7601 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z4496 u27 27) u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u26 Z1315 26),(R (R Z5361 u27 27) u91 91),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2299 45),Z6941,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3098,(R Z7739 u30 30),Z3098,Z3098⟩⟩,⟨⟨(R u26 Z479 26),(R Z4911 u78 78),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1602,(R (R Z5703 u27 27) u91 91),Z1602,Z1602⟩,⟨(R u113 Z2512 113),Z7217,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3359⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5065 u78 78) u102 102),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1862,Z6074,Z1862,Z1862⟩,⟨Z2679,Z7430,Z2679,Z2679⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4124 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u22 Z1117 22) u30 30),(R (R Z5251 u27 27) u91 91),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2206,Z6786,Z2206,Z2206⟩,⟨Z2947,Z7641,Z2947,Z2947⟩⟩,⟨⟨Z315,Z4548,Z315,Z315⟩,⟨Z1431,Z5413,Z1431,Z1431⟩,⟨(R u109 Z2321 109),Z6972,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3137 109),(R Z7771 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4933,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5757,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),Z7242,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3454⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R (R Z5128 u27 27) u78 78) u91 91),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u45 Z1892 45),(R Z6314 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,(R Z7455 u30 30),Z2734,Z2734⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4175 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1191 87),Z5270,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2230 107),Z6835,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2984,Z7662,Z2984,Z2984⟩⟩,⟨⟨(R u72 Z382 72),(R Z4624 u102 102),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1489 u30 30),(R (R Z5668 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2337 45),(R Z7003 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3201,(R (R Z7814 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4998 u27 27) u91 91),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1731,(R Z5791 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2605 113),Z7281,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3524⟩,⟨⟨Z996,(R Z5147 u78 78),Z996,Z996⟩,⟨Z2017,Z6486,Z2017,Z2017⟩,⟨Z2801,(R (R Z7488 u64 64) u128 128),Z2801,Z2801⟩,Z3800⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4250,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u87 Z1234 87),Z5300,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2248 43),Z6904,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3031 107),(R (R Z7696 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u72 Z402 72),Z4692,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1516,(R (R (R Z5686 u27 27) u91 91) u102 102),Z1516,Z1516⟩,⟨(R Z2456 u64 64),(R (R Z7081 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3250,(R (R Z7851 u64 64) u128 128),Z3250,Z3250⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5019,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z1801 43),Z5867,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2661,(R (R Z7410 u64 64) u128 128),Z2661,Z2661⟩,Z3617⟩,⟨⟨Z1018,(R Z5164 u78 78),Z1018,Z1018⟩,⟨Z2060,(R Z6574 u30 30),Z2060,Z2060⟩,⟨Z2841,(R (R Z7563 u64 64) u128 128),Z2841,Z2841⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4076 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1083 87),(R Z5189 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6720,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2888 u128 128),(R (R Z7611 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4504 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1322 26),(R Z5374 u102 102),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 Z2308 45),(R Z6950 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3102,(R (R Z7753 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z507 u78 78),(R Z4915 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1612 87),(R (R Z5707 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2517 113),Z7227,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3384⟩,⟨⟨(R u80 Z822 80),(R Z5069 u78 78),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1875,(R (R Z6100 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u49 Z2687 49),(R Z7435 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1177 87),(R (R Z5255 u27 27) u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2216 43),Z6794,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2957,Z7646,Z2957,Z2957⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4572,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1457,(R (R Z5656 u27 27) u91 91),Z1457,Z1457⟩,⟨(R u109 Z2325 109),Z6980,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4944 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1656,(R Z5765 u102 102),Z1656,Z1656⟩,⟨(R u113 Z2554 113),(R Z7248 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3460⟩,⟨⟨(R Z959 u23 23),(R (R (R Z5132 u27 27) u78 78) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1955,(R (R Z6346 u64 64) u128 128),Z1955,Z1955⟩,⟨(R u22 Z2750 22),(R Z7459 u30 30),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4180 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1196 87),Z5274,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2235 107),(R Z6848 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2994 u90 90),(R (R Z7666 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4640 u102 102),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1494,(R (R (R Z5672 u27 27) u91 91) u102 102),Z1494,Z1494⟩,⟨(R u109 Z2358 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3205 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z5003,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1754,Z5798,Z1754,Z1754⟩,⟨(R u113 Z2617 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3550⟩,⟨⟨Z1000,(R Z5151 u78 78),Z1000,Z1000⟩,⟨Z2043,Z6518,Z2043,Z2043⟩,⟨(R u87 Z2817 87),Z7506,(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3826⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4308,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u72 Z1246 72),Z5305,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u43 Z2252 43),(R Z6908 u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3047 u91 91),(R (R Z7711 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u65 Z440 65),Z4703,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R Z5690 u27 27) u91 91),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7144 u30 30) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5030 u102 102),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),Z5962,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2666,(R Z7414 u30 30),Z2666,Z2666⟩,Z3633⟩,⟨⟨Z1024,(R (R Z5168 u78 78) u102 102),Z1024,Z1024⟩,⟨(R Z2071 u8 8),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2847,Z7570,Z2847,Z2847⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4092 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1099 22),(R (R Z5196 u27 27) u91 91),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2177,Z6751,Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4510 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u26 Z1333 26) u30 30),Z5378,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u45 Z2312 45),Z6961,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),Z7760,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z512,(R Z4919 u78 78),Z512,Z512⟩,⟨(R Z1621 u91 91),(R Z5730 u102 102),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2523 49),Z7233,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3390⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1880,(R Z6198 u30 30),Z1880,Z1880⟩,⟨(R u113 Z2713 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4160 u78 78) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1182 87),Z5262,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2222 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2962 26),Z7650,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4592 u102 102),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1461 u90 90) u91 91),(R (R Z5660 u27 27) u91 91),(R (R Z1461 u90 90) u91 91),(R (R Z1461 u90 90) u91 91)⟩,⟨Z2329,Z6988,Z2329,Z2329⟩,⟨Z3158,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z591 u16 16),Z4948,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u80 Z1665 80),Z5772,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2558 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3465⟩,⟨⟨(R Z986 u91 91),(R (R (R Z5136 u27 27) u78 78) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1964,(R (R Z6446 u64 64) u128 128),Z1964,Z1964⟩,⟨(R Z2781 u102 102),(R (R Z7473 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4208 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z5278,Z1201,Z1201⟩,⟨(R u107 Z2239 107),(R Z6852 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2998 u90 90),(R (R Z7677 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u72 Z392 72),Z4673,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1500,(R (R Z5677 u27 27) u91 91),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3210 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u45 Z631 45),Z5008,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1772,(R Z5818 u102 102),Z1772,Z1772⟩,⟨Z2645,(R (R Z7292 u64 64) u128 128),Z2645,Z2645⟩,Z3591⟩,⟨⟨Z1004,(R Z5155 u78 78),Z1004,Z1004⟩,⟨Z2048,(R Z6534 u30 30),Z2048,Z2048⟩,⟨(R u87 Z2822 87),Z7526,(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3830⟩⟩,⟨⟨⟨Z182,(R (R Z4476 u27 27) u91 91),Z182,Z182⟩,⟨(R (R Z1301 u90 90) u91 91),Z5312,(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u107 Z2272 107),Z6932,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3075 u64 64),Z7724,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z459,Z4714,Z459,Z459⟩,⟨(R (R (R Z1571 u78 78) u86 86) u90 90),(R (R Z5695 u27 27) u91 91),(R (R (R Z1571 u78 78) u86 86) u90 90),(R (R (R Z1571 u78 78) u86 86) u90 90)⟩,⟨(R u49 Z2491 49),Z7192,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3321⟩,⟨⟨(R Z748 u16 16),Z5042,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1841,(R Z5994 u30 30),Z1841,Z1841⟩,⟨Z2671,Z7421,Z2671,Z2671⟩,Z3653⟩,⟨⟨Z1028,(R Z5172 u78 78),Z1028,Z1028⟩,⟨Z2083,(R (R Z6649 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2856,(R Z7579 u30 30),Z2856,Z2856⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1036,(R Z5178 u78 78),Z1036,Z1036⟩,⟨(R u72 Z2094 72),(R (R Z6698 u64 64) u128 128),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2867,(R (R Z7596 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z191,(R (R Z4491 u27 27) u91 91),Z191,Z191⟩,⟨(R u26 Z1309 26),(R (R Z5358 u27 27) u91 91),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2277 107),(R Z6937 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3087,(R Z7733 u30 30),Z3087,Z3087⟩⟩,⟨⟨(R u26 Z475 26),(R Z4904 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1588,(R (R Z5700 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u113 Z2509 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3352⟩,⟨⟨(R u80 Z809 80),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1856,Z6062,Z1856,Z1856⟩,⟨Z2676,Z7426,Z2676,Z2676⟩,Z3679⟩⟩,⟨⟨⟨Z35,Z4114,Z35,Z35⟩,⟨(R u22 Z1108 22),(R (R Z5248 u27 27) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2203,Z6780,Z2203,Z2203⟩,⟨(R u113 Z2937 113),Z7638,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4530,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u26 Z1428 26),Z5397,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2317 109),Z6969,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3119 45),(R (R Z7767 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 Z542 107),Z4928,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5745,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),Z7238,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3439⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5083 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1887,(R (R Z6230 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4170 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1187 87),Z5267,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2227 107),(R Z6820 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2975,(R Z7655 u30 30),Z2975,Z2975⟩⟩,⟨⟨(R u87 Z346 87),Z4612,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1477,(R (R Z5665 u27 27) u91 91),Z1477,Z1477⟩,⟨(R u45 Z2334 45),Z6999,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3189,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4995 u27 27) u91 91),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5784,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3506⟩,⟨⟨Z993,(R Z5142 u78 78),Z993,Z993⟩,⟨Z2006,(R Z6458 u30 30),Z2006,Z2006⟩,⟨(R (R Z2786 u86 86) u102 102),Z7484,(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,Z3794⟩⟩,⟨⟨⟨Z156,Z4232,Z156,Z156⟩,⟨(R (R Z1226 u8 8) u23 23),Z5293,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u43 Z2245 43),(R (R Z6883 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3016 43),(R Z7688 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4688,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1513,(R (R (R Z5683 u27 27) u91 91) u102 102),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3234 u64 64),(R (R Z7847 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z5016,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1782 u102 102),Z5848,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2654,Z7405,Z2654,Z2654⟩,Z3614⟩,⟨⟨Z1009,(R Z5160 u78 78),Z1009,Z1009⟩,⟨Z2054,(R (R Z6566 u64 64) u128 128),Z2054,Z2054⟩,⟨(R u87 Z2833 87),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4052 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,(R Z5185 u78 78),Z1041,Z1041⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6714,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2879,(R Z7602 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4498 u27 27) u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1316 26),(R (R Z5362 u27 27) u91 91),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2300 45),Z6942,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z489,(R Z4912 u78 78),Z489,Z489⟩,⟨(R u87 Z1606 87),(R (R Z5704 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2513 113),(R Z7218 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3373⟩,⟨⟨(R u80 Z813 80),(R Z5066 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1866,Z6088,Z1866,Z1866⟩,⟨Z2680,Z7432,Z2680,Z2680⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4128 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u22 Z1121 22) u30 30),(R (R Z5252 u27 27) u91 91),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u43 Z2212 43),Z6788,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2950 26),(R (R Z7642 u64 64) u128 128),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z318,Z4556,Z318,Z318⟩,⟨Z1432,(R (R Z5653 u27 27) u91 91),Z1432,Z1432⟩,⟨(R u109 Z2322 109),(R Z6973 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3139 109),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z559 u91 91),Z4935,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1652,Z5759,Z1652,Z1652⟩,⟨(R u113 Z2551 113),Z7244,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3455⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u109 Z1930 109),(R Z6316 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2745,(R Z7456 u30 30),Z2745,Z2745⟩,Z3739⟩⟩,⟨⟨⟨Z87,(R Z4176 u78 78),Z87,Z87⟩,⟨(R u87 Z1192 87),Z5271,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2232 107),(R Z6839 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2986,Z7663,Z2986,Z2986⟩⟩,⟨⟨(R u72 Z383 72),(R Z4628 u102 102),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1490 u30 30),(R (R Z5669 u27 27) u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2338 45),(R Z7004 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3202,(R (R Z7817 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4999 u27 27) u91 91),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1742,(R Z5792 u102 102),Z1742,Z1742⟩,⟨(R u113 Z2613 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3531⟩,⟨⟨Z997,(R Z5148 u78 78),Z997,Z997⟩,⟨Z2018,(R (R Z6490 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2804,(R Z7492 u30 30),Z2804,Z2804⟩,Z3818⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4252,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 (R u72 Z1235 72) 87),Z5301,(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u43 Z2249 43),Z6905,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3033 107),(R Z7703 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u1 Z414 1),Z4696,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1517,(R (R Z5687 u27 27) u91 91),Z1517,Z1517⟩,⟨(R Z2457 u16 16),(R Z7098 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3252⟩,⟨⟨(R Z693 u16 16),(R Z5021 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1815 107),Z5868,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,Z7411,Z2662,Z2662⟩,Z3618⟩,⟨⟨Z1019,(R (R Z5165 u78 78) u102 102),Z1019,Z1019⟩,⟨Z2061,(R Z6586 u30 30),Z2061,Z2061⟩,⟨Z2843,Z7567,Z2843,Z2843⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1093 u86 86),(R Z5190 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2155,Z6724,Z2155,Z2155⟩,⟨(R Z2890 u128 128),(R (R Z7617 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4506 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1323 26),Z5375,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 Z2309 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3103 u128 128),Z7757,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4916 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u87 Z1613 87),Z5715,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2518 113),Z7228,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3385⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5070 u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1876,(R (R Z6165 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z7436,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1178 87),(R (R Z5256 u27 27) u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2217 43),Z6796,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2958,Z7647,Z2958,Z2958⟩⟩,⟨⟨(R u72 Z328 72),Z4582,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1458,(R (R Z5657 u27 27) u91 91),Z1458,Z1458⟩,⟨(R u109 Z2326 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3147 109),(R Z7782 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4945,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u80 Z1657 80),(R Z5766 u102 102),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2555 113),Z7249,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3462⟩,⟨⟨(R Z960 u27 27),(R (R (R Z5133 u27 27) u78 78) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1956,(R (R Z6348 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u22 Z2754 22),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4184 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1197 87),Z5275,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2236 107),(R Z6849 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2995 u90 90),(R (R Z7672 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4644 u102 102),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1495,(R (R Z5674 u27 27) u91 91),Z1495,Z1495⟩,⟨(R u109 Z2361 109),Z7012,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u128 128),(R (R Z7829 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u45 Z625 45),Z5005,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1755,Z5802,Z1755,Z1755⟩,⟨Z2626,Z7287,Z2626,Z2626⟩,Z3566⟩,⟨⟨Z1001,(R Z5152 u78 78),Z1001,Z1001⟩,⟨Z2044,Z6520,Z2044,Z2044⟩,⟨Z2819,Z7507,Z2819,Z2819⟩,Z3827⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4470 u27 27) u91 91),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z1247 72),Z5306,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2269 107),Z6913,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3052,Z7714,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z446 65),Z4704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1568 u78 78) u90 90),(R (R Z5692 u27 27) u91 91),(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u80 Z2479 80),Z7189,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3262 u128 128)⟩,⟨⟨Z724,(R Z5031 u102 102),Z724,Z724⟩,⟨(R u107 Z1828 107),Z5964,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2667,Z7415,Z2667,Z2667⟩,Z3635⟩,⟨⟨Z1025,(R (R Z5169 u78 78) u102 102),Z1025,Z1025⟩,⟨(R Z2072 u8 8),(R (R Z6626 u64 64) u128 128),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2850,Z7574,Z2850,Z2850⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4100,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1101 22),Z5198,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2178,(R Z6755 u30 30),Z2178,Z2178⟩,⟨(R u113 Z2924 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z247,(R (R Z4511 u27 27) u91 91),Z247,Z247⟩,⟨Z1413,Z5384,Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R Z6962 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3111 45),(R (R Z7762 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4920 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1625,Z5736,Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z7234,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5078 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1883,Z6206,Z1883,Z1883⟩,⟨(R u113 Z2714 113),(R Z7444 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4165 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1183 87),Z5263,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2223 43),Z6807,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2963,(R (R Z7651 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z4596,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R (R Z1462 u90 90) u91 91),(R (R Z5661 u27 27) u91 91),(R (R Z1462 u90 90) u91 91),(R (R Z1462 u90 90) u91 91)⟩,⟨(R u45 Z2330 45),Z6990,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7787 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4991 u27 27) u91 91),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u80 Z1668 80),Z5776,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2576 49),(R Z7260 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3467⟩,⟨⟨Z989,(R (R (R Z5137 u27 27) u78 78) u91 91),Z989,Z989⟩,⟨Z1965,(R (R Z6448 u64 64) u128 128),Z1965,Z1965⟩,⟨(R Z2782 u86 86),Z7474,(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4210,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1212 22),Z5280,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2240 107),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2999,(R (R Z7681 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4675,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1501,(R (R Z5678 u27 27) u91 91),Z1501,Z1501⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7026 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3211,(R (R Z7839 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z633 45),Z5009,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1778 u102 102),(R Z5819 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2646,Z7398,Z2646,Z2646⟩,Z3594⟩,⟨⟨Z1005,(R Z5156 u78 78),Z1005,Z1005⟩,⟨Z2049,Z6542,Z2049,Z2049⟩,⟨(R u87 Z2823 87),(R (R Z7530 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3831⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z4480 u27 27) u91 91),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R Z5352 u27 27) u91 91),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u107 Z2273 107),Z6933,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3077 u64 64),Z7727,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z460,Z4716,Z460,Z460⟩,⟨Z1572,(R (R Z5696 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u49 Z2505 49),(R Z7193 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3325⟩,⟨⟨(R Z749 u16 16),Z5044,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1847,Z6034,Z1847,Z1847⟩,⟨Z2672,(R (R Z7422 u64 64) u128 128),Z2672,Z2672⟩,Z3654⟩,⟨⟨Z1029,(R Z5173 u78 78),Z1029,Z1029⟩,⟨(R u72 Z2084 72),(R (R Z6650 u64 64) u128 128),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2859,Z7584,Z2859,Z2859⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1037,(R Z5180 u78 78),Z1037,Z1037⟩,⟨(R u72 Z2095 72),(R (R Z6700 u64 64) u128 128),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2869,(R Z7598 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4492 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1310 26),(R (R Z5359 u27 27) u91 91),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2278 107),Z6938,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3093,(R Z7734 u30 30),Z3093,Z3093⟩⟩,⟨⟨(R u26 Z476 26),(R Z4905 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5701 u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2510 113),(R Z7206 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3353⟩,⟨⟨(R u80 Z810 80),(R Z5063 u78 78),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1858,(R Z6066 u30 30),Z1858,Z1858⟩,⟨Z2677,Z7428,Z2677,Z2677⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1111 22),(R (R Z5249 u27 27) u91 91),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2204,Z6781,Z2204,Z2204⟩,⟨Z2942,Z7639,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4534,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u26 Z1429 26),Z5403,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2319 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3121 45),(R (R Z7768 u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z545 107),Z4930,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5754,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2532 49),(R Z7239 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3451⟩,⟨⟨Z883,(R Z5085 u78 78),Z883,Z883⟩,⟨Z1888,(R (R Z6232 u64 64) u128 128),Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R Z7453 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4172 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1189 87),Z5268,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2228 107),Z6824,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2978,(R Z7656 u30 30),Z2978,Z2978⟩⟩,⟨⟨(R u72 Z380 72),Z4616,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1478,(R (R Z5666 u27 27) u91 91),Z1478,Z1478⟩,⟨(R u45 Z2335 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3191,(R (R Z7811 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4996 u27 27) u91 91),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5786,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),Z7274,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3517⟩,⟨⟨Z994,(R Z5144 u78 78),Z994,Z994⟩,⟨Z2012,(R Z6460 u30 30),Z2012,Z2012⟩,⟨Z2787,(R (R Z7485 u64 64) u128 128),Z2787,Z2787⟩,Z3795⟩⟩,⟨⟨⟨Z161,Z4236,Z161,Z161⟩,⟨(R u87 Z1232 87),Z5294,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2246 43),(R Z6892 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3021 u27 27),Z7693,(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨(R u72 Z398 72),Z4689,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1514,(R (R (R Z5684 u27 27) u91 91) u102 102),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7049,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3235 u64 64),(R (R Z7848 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z5017,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1784,Z5864,Z1784,Z1784⟩,⟨Z2659,Z7406,Z2659,Z2659⟩,Z3615⟩,⟨⟨Z1016,(R Z5161 u78 78),Z1016,Z1016⟩,⟨Z2055,(R (R Z6568 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2834,Z7552,Z2834,Z2834⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1068 u23 23),(R Z5187 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6716,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2882,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4500 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1317 26),Z5368,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2301 45),Z6944,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3100 u128 128),Z7744,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z500,(R (R Z4913 u78 78) u102 102),Z500,Z500⟩,⟨(R u87 Z1607 87),(R (R Z5705 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2515 113),Z7223,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5067 u78 78),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1869,Z6094,Z1869,Z1869⟩,⟨Z2681,(R (R Z7433 u64 64) u128 128),Z2681,Z2681⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1175 87),(R (R Z5253 u27 27) u91 91),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2213 43),Z6789,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2952,(R Z7643 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4560 u102 102),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1433,(R (R Z5654 u27 27) u91 91),Z1433,Z1433⟩,⟨(R u109 Z2323 109),Z6974,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3141 109),(R Z7776 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z565,(R (R Z4940 u27 27) u91 91),Z565,Z565⟩,⟨Z1653,(R Z5763 u102 102),Z1653,Z1653⟩,⟨(R u113 Z2552 113),Z7246,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3456⟩,⟨⟨(R Z932 u86 86),(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u109 Z1931 109),Z6320,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,(R Z7457 u30 30),Z2748,Z2748⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4177 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1193 87),Z5272,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2233 107),Z6843,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2989,Z7664,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4632 u102 102),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1491 u30 30),(R (R Z5670 u27 27) u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2339 45),(R Z7005 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3203,Z7818,Z3203,Z3203⟩⟩,⟨⟨Z615,(R (R Z5000 u27 27) u91 91),Z615,Z615⟩,⟨Z1749,(R Z5794 u102 102),Z1749,Z1749⟩,⟨(R u113 Z2614 113),Z7283,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3545⟩,⟨⟨Z998,(R (R Z5149 u78 78) u102 102),Z998,Z998⟩,⟨Z2020,(R (R Z6492 u64 64) u128 128),Z2020,Z2020⟩,⟨(R Z2809 u23 23),(R (R Z7500 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3823⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4266 u27 27) u91 91),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1236 87),Z5303,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2250 43),Z6906,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3037 107),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z434 65),Z4700,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1518,(R (R Z5688 u27 27) u91 91),Z1518,Z1518⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7128 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5023,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),Z5869,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2663,Z7412,Z2663,Z2663⟩,Z3619⟩,⟨⟨Z1020,(R (R Z5166 u78 78) u102 102),Z1020,Z1020⟩,⟨Z2063,(R Z6594 u30 30),Z2063,Z2063⟩,⟨Z2844,Z7568,Z2844,Z2844⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1096 22),(R Z5191 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2175,Z6727,Z2175,Z2175⟩,⟨(R Z2891 u128 128),(R (R Z7626 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4508 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1327 26),Z5376,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2310 45),Z6959,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3104 u128 128),(R (R Z7758 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4917 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1614,Z5719,Z1614,Z1614⟩,⟨(R u113 Z2519 113),(R Z7229 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3386⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R Z5071 u78 78),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1877,Z6186,Z1877,Z1877⟩,⟨(R u113 Z2708 113),Z7440,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4152 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1179 87),(R (R Z5257 u27 27) u91 91),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2218 43),(R Z6797 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u26 Z2959 26),Z7648,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z4584,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1459,(R (R Z5658 u27 27) u91 91),Z1459,Z1459⟩,⟨(R u109 Z2327 109),Z6982,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3150 109),(R Z7783 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z588 u16 16),Z4946,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1662,Z5769,Z1662,Z1662⟩,⟨(R u113 Z2556 113),Z7253,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3463⟩,⟨⟨(R u87 Z968 87),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1959,(R Z6416 u30 30),Z1959,Z1959⟩,⟨Z2762,Z7464,Z2762,Z2762⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4188 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1198 87),Z5276,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2237 107),(R Z6850 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2996 u90 90),Z7673,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4648 u102 102),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1497,(R (R Z5675 u27 27) u91 91),Z1497,Z1497⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7015 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3207 u128 128),(R (R Z7831 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z5006,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1756,Z5807,Z1756,Z1756⟩,⟨Z2628,Z7288,Z2628,Z2628⟩,Z3570⟩,⟨⟨Z1002,(R Z5153 u78 78),Z1002,Z1002⟩,⟨Z2046,(R (R Z6530 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u87 Z2820 87),(R (R Z7511 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3828⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4472 u27 27) u91 91),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1254,Z5308,Z1254,Z1254⟩,⟨(R u107 Z2270 107),Z6915,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,Z7721,Z3067,Z3067⟩⟩,⟨⟨(R u65 Z449 65),Z4708,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1569 u78 78) u86 86),(R (R Z5693 u27 27) u91 91),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R Z2482 u128 128),Z7190,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3263⟩,⟨⟨(R Z746 u16 16),Z5036,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1833,Z5988,Z1833,Z1833⟩,⟨Z2668,Z7418,Z2668,Z2668⟩,Z3639⟩,⟨⟨Z1026,(R (R Z5170 u78 78) u102 102),Z1026,Z1026⟩,⟨Z2081,(R (R Z6628 u64 64) u128 128),Z2081,Z2081⟩,⟨Z2852,Z7576,Z2852,Z2852⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1102 22),Z5203,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2195,Z6760,Z2195,Z2195⟩,⟨(R u113 Z2928 113),Z7633,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z256,(R (R Z4512 u27 27) u91 91),Z256,Z256⟩,⟨(R u26 Z1424 26),Z5385,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2314 109),Z6963,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3113 45),Z7763,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4925 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1630,Z5738,Z1630,Z1630⟩,⟨(R u49 Z2525 49),Z7235,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5079 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1884,Z6214,Z1884,Z1884⟩,⟨(R u113 Z2718 113),Z7448,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4166 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1184 87),Z5264,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2224 43),(R (R Z6817 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u26 Z2964 26),(R Z7652 u30 30),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4600,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R (R Z1463 u90 90) u91 91),(R (R Z5662 u27 27) u91 91),(R (R Z1463 u90 90) u91 91),(R (R Z1463 u90 90) u91 91)⟩,⟨(R u45 Z2331 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4992 u27 27) u91 91),Z593,Z593⟩,⟨(R Z1673 u128 128),Z5777,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2579 49),(R Z7263 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3498⟩,⟨⟨Z990,(R Z5139 u78 78),Z990,Z990⟩,⟨Z1967,Z6452,Z1967,Z1967⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R Z7478 u64 64) u128 128),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1214 22),Z5284,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2241 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3005 43),Z7683,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4676,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1503,(R (R Z5679 u27 27) u91 91),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3222,(R (R Z7841 u64 64) u128 128),Z3222,Z3222⟩⟩,⟨⟨(R u45 Z634 45),Z5010,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1779 u102 102),(R Z5828 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2650,Z7399,Z2650,Z2650⟩,Z3595⟩,⟨⟨Z1006,(R (R Z5157 u78 78) u102 102),Z1006,Z1006⟩,⟨Z2050,Z6550,Z2050,Z2050⟩,⟨(R u87 Z2828 87),(R Z7531 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3854⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (R Z4484 u27 27) u91 91) u102 102),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5353 u27 27) u91 91),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2274 107),Z6934,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3078 u64 64),Z7728,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z470,Z4720,Z470,Z470⟩,⟨Z1575,(R (R Z5697 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u113 Z2506 113),Z7194,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩,⟨⟨(R u80 Z756 80),Z5050,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1849,Z6044,Z1849,Z1849⟩,⟨Z2673,Z7423,Z2673,Z2673⟩,Z3671⟩,⟨⟨Z1030,(R Z5174 u78 78),Z1030,Z1030⟩,⟨(R u72 Z2085 72),(R (R Z6669 u64 64) u128 128),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R Z2861 u64 64),(R (R Z7587 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,(R Z5182 u78 78),Z1038,Z1038⟩,⟨(R Z2096 u102 102),(R (R Z6710 u64 64) u128 128),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2870,(R Z7599 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4494 u27 27) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1311 26),(R (R Z5360 u27 27) u91 91),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2294,Z6939,Z2294,Z2294⟩,⟨Z3094,(R Z7737 u30 30),Z3094,Z3094⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u87 Z1600 87),(R (R Z5702 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2511 113),Z7215,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3357⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5064 u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1859,(R Z6068 u30 30),Z1859,Z1859⟩,⟨Z2678,Z7429,Z2678,Z2678⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4120,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1114 22),(R (R (R Z5250 u27 27) u91 91) u102 102),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2205,(R Z6784 u30 30),Z2205,Z2205⟩,⟨Z2946,Z7640,Z2946,Z2946⟩⟩,⟨⟨Z300,Z4546,Z300,Z300⟩,⟨Z1430,Z5408,Z1430,Z1430⟩,⟨(R u109 Z2320 109),Z6971,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3134 109),(R Z7769 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z547 107),Z4932,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5756,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z7240,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3452⟩,⟨⟨(R u26 (R u22 Z894 22) 26),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨Z1889,Z6300,Z1889,Z1889⟩,⟨Z2731,(R Z7454 u30 30),Z2731,Z2731⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4173 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1190 87),(R Z5269 u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2229 107),(R (R Z6828 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2983,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4620,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1480,(R (R Z5667 u27 27) u91 91),Z1480,Z1480⟩,⟨(R u45 Z2336 45),(R Z7002 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3193,Z7813,Z3193,Z3193⟩⟩,⟨⟨Z605,(R (R Z4997 u27 27) u91 91),Z605,Z605⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5789 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3519⟩,⟨⟨Z995,(R Z5145 u78 78),Z995,Z995⟩,⟨Z2015,Z6462,Z2015,Z2015⟩,⟨Z2795,(R (R Z7487 u64 64) u128 128),Z2795,Z2795⟩,Z3799⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4248,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 (R u72 Z1233 72) 87),Z5296,(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u43 Z2247 43),Z6902,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3028 107),Z7695,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z4691,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1515,(R (R (R Z5685 u27 27) u91 91) u102 102),Z1515,Z1515⟩,⟨Z2435,(R Z7073 u30 30),Z2435,Z2435⟩,⟨(R Z3236 u64 64),(R (R Z7850 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z5018,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u43 Z1789 43),Z5865,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2660,Z7407,Z2660,Z2660⟩,Z3616⟩,⟨⟨Z1017,(R Z5162 u78 78),Z1017,Z1017⟩,⟨Z2057,(R Z6572 u30 30),Z2057,Z2057⟩,⟨Z2840,(R (R Z7556 u64 64) u128 128),Z2840,Z2840⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4074 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1082 87),(R Z5188 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6718,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2885,Z7608,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4502 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1321 26),Z5373,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 Z2307 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3101 u128 128),(R (R Z7747 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4914 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1608,(R (R Z5706 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u113 Z2516 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3382⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z5068 u78 78),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1873,(R (R Z6098 u64 64) u128 128),Z1873,Z1873⟩,⟨(R u49 Z2682 49),Z7434,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1176 87),(R (R Z5254 u27 27) u91 91),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2214 43),(R (R Z6792 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2953 26),Z7644,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4568,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1456,(R (R (R Z5655 u27 27) u91 91) u102 102),Z1456,Z1456⟩,⟨(R u109 Z2324 109),Z6978,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),(R Z7777 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z579,Z4943,Z579,Z579⟩,⟨(R u80 Z1654 80),(R Z5764 u102 102),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2553 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3458⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R (R Z5131 u27 27) u78 78) u91 91),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R Z1939 u102 102),Z6336,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u22 Z2749 22),(R Z7458 u30 30),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4179 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1195 87),Z5273,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2234 107),(R (R Z6847 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2993,Z7665,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4636 u102 102),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1493,(R (R Z5671 u27 27) u91 91),Z1493,Z1493⟩,⟨(R u109 Z2356 109),(R Z7006 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3204,(R (R Z7822 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z618,(R (R Z5001 u27 27) u91 91),Z618,Z618⟩,⟨Z1753,Z5797,Z1753,Z1753⟩,⟨(R u113 Z2616 113),Z7284,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3547⟩,⟨⟨Z999,(R Z5150 u78 78),Z999,Z999⟩,⟨Z2038,Z6506,Z2038,Z2038⟩,⟨(R Z2810 u23 23),Z7502,(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3825⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4276,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 (R u72 Z1237 72) 87),Z5304,(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u43 Z2251 43),Z6907,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3042 107),Z7708,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4701,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1549,(R (R Z5689 u27 27) u91 91),Z1549,Z1549⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7141 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5024,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),(R (R Z5950 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2665,Z7413,Z2665,Z2665⟩,Z3620⟩,⟨⟨Z1022,(R (R Z5167 u78 78) u102 102),Z1022,Z1022⟩,⟨Z2066,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2066,Z2066⟩,⟨Z2846,(R Z7569 u30 30),Z2846,Z2846⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4088,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1098 22),(R Z5192 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2176,(R (R Z6730 u64 64) u128 128),Z2176,Z2176⟩,⟨(R Z2892 u128 128),Z7628,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4509 u27 27) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5377,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u45 Z2311 45),Z6960,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3105,Z7759,Z3105,Z3105⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4918 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u87 Z1618 87),Z5720,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2521 113),Z7230,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3388⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z6194,Z1879,Z1879⟩,⟨(R u113 Z2712 113),Z7442,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4156 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1181 87),Z5261,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2221 43),Z6801,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u26 Z2961 26),Z7649,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u72 Z330 72),Z4588,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R Z1460 u90 90) u91 91),(R (R Z5659 u27 27) u91 91),(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u109 Z2328 109),(R Z6983 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3151 109),(R Z7784 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z590 u16 16),Z4947,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u80 Z1663 80),Z5770,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2557 113),Z7255,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3464⟩,⟨⟨(R u87 Z969 87),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1962,Z6436,Z1962,Z1962⟩,⟨Z2771,(R (R Z7467 u64 64) u128 128),Z2771,Z2771⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4206 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1199 87),(R Z5277 u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2238 107),(R Z6851 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2997 u90 90),Z7676,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u72 Z391 72),Z4656,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1498,(R (R Z5676 u27 27) u91 91),Z1498,Z1498⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7016,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3208 u128 128),(R (R Z7832 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 Z628 45),Z5007,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1771,Z5812,Z1771,Z1771⟩,⟨Z2633,(R (R Z7289 u64 64) u128 128),Z2633,Z2633⟩,Z3589⟩,⟨⟨Z1003,(R Z5154 u78 78),Z1003,Z1003⟩,⟨Z2047,(R (R Z6532 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2821,(R Z7522 u30 30),Z2821,Z2821⟩,Z3829⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4474 u27 27) u91 91),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u26 Z1260 26),Z5310,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R u107 Z2271 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3074 u64 64),Z7723,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z455,Z4712,Z455,Z455⟩,⟨(R (R (R Z1570 u78 78) u86 86) u90 90),(R (R Z5694 u27 27) u91 91),(R (R (R Z1570 u78 78) u86 86) u90 90),(R (R (R Z1570 u78 78) u86 86) u90 90)⟩,⟨(R u49 Z2490 49),Z7191,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3319⟩,⟨⟨(R Z747 u16 16),Z5037,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,Z5990,Z1837,Z1837⟩,⟨Z2669,Z7419,Z2669,Z2669⟩,Z3641⟩,⟨⟨Z1027,(R (R Z5171 u78 78) u102 102),Z1027,Z1027⟩,⟨(R u72 Z2082 72),Z6646,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2853,(R (R Z7577 u64 64) u128 128),Z2853,Z2853⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1105 22),Z5204,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2201,(R (R Z6763 u64 64) u128 128),Z2201,Z2201⟩,⟨(R u113 Z2930 113),Z7635,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u22 Z257 22),Z4520,(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u26 Z1425 26),(R Z5391 u102 102),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2315 109),Z6966,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3115 45),Z7764,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u43 Z525 43),Z4926,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5740,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2526 49),Z7236,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5080 u78 78) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1885,Z6218,Z1885,Z1885⟩,⟨(R u113 Z2719 113),Z7449,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4167 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1185 87),Z5265,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2225 43),Z6818,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2965 26),(R Z7653 u30 30),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u72 Z335 72),Z4604,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1464 u91 91),(R (R Z5663 u27 27) u91 91),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u45 Z2332 45),(R Z6992 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7793 u30 30) u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z594,(R (R Z4993 u27 27) u91 91),Z594,Z594⟩,⟨Z1678,Z5779,Z1678,Z1678⟩,⟨(R u49 Z2586 49),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3500⟩,⟨⟨Z991,(R (R Z5140 u78 78) u102 102),Z991,Z991⟩,⟨Z1968,Z6454,Z1968,Z1968⟩,⟨(R (R Z2784 u86 86) u102 102),Z7479,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,Z3771⟩⟩,⟨⟨⟨Z141,Z4220,Z141,Z141⟩,⟨(R u22 Z1216 22),(R Z5287 u102 102),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2243 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3007 43),(R (R Z7684 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u72 Z395 72),Z4680,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1506,(R (R (R Z5681 u27 27) u91 91) u102 102),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7033 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3229,(R (R Z7842 u64 64) u128 128),Z3229,Z3229⟩⟩,⟨⟨(R u109 Z657 109),(R Z5013 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1780 u102 102),(R Z5830 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2651,Z7401,Z2651,Z2651⟩,Z3610⟩,⟨⟨Z1007,(R Z5158 u78 78),Z1007,Z1007⟩,⟨Z2051,Z6554,Z2051,Z2051⟩,⟨(R u87 Z2829 87),(R Z7533 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩,Z3855⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4488 u27 27) u91 91),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1305 u90 90),(R (R (R Z5355 u27 27) u91 91) u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2275 107),Z6935,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3080,(R (R Z7729 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u26 Z471 26),Z4724,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1576,(R (R Z5698 u27 27) u91 91),Z1576,Z1576⟩,⟨(R u113 Z2507 113),Z7198,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3339⟩,⟨⟨Z776,Z5052,Z776,Z776⟩,⟨Z1850,Z6052,Z1850,Z1850⟩,⟨Z2674,Z7424,Z2674,Z2674⟩,Z3672⟩,⟨⟨Z1031,(R Z5175 u78 78),Z1031,Z1031⟩,⟨Z2092,(R (R Z6685 u64 64) u128 128),Z2092,Z2092⟩,⟨(R Z2864 u64 64),(R Z7588 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27485 ok27485)
