import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s42443 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3178761) (lf 1126008769299300422) (lf 286731)) (node (lf 1319057) (lf 878304192522305566) (lf 91266713419814) (lf 1319057)) (node (lf 516157) (lf 6862972507520915324956) (lf 516157) (lf 516157)) (node (lf 778329) (lf 9298140910026889052236) (lf 778329) (lf 778329))) (node (node (lf 24740957921293) (lf 3391789) (lf 111059801817096) (lf 24740957921293)) (node (lf 101716168319113) (lf 1116991671687872547) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035271) (lf 9371783745845017919518) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 747686057956655112) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 97316511015049) (lf 3162467) (lf 7453376396575170412558) (lf 97316511015049)) (node (lf 16174686353) (lf 1135024762163740707) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 8043618180232095678508) (lf 5436465169) (lf 5436465169)) (node (lf 134705544077493) (lf 1157552657113350158) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 32437673615371) (lf 711647908310794256) (lf 137449020801046) (lf 32437673615371)) (node (lf 16711622839) (lf 7600959357463881646096) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 8855364996966898057270) (lf 16711885013) (lf 16711885013)) (node (lf 139105067032763) (lf 1157560354500165658) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 1056876) (lf 11208302727)) (node (lf 125906229502117) (lf 1116979577059827742) (lf 1098987168514752580) (lf 125906229502117)) (node (lf 1515681) (lf 9371783744745506291740) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 9371927887421373104206) (lf 1810593) (lf 1810593))) (node (node (lf 112711552835717) (lf 3391803) (lf 6051225687487578062860) (lf 112711552835717)) (node (lf 1417261) (lf 954865381221548067) (lf 1417261) (lf 1417261)) (node (lf 58829040082955) (lf 9298239963929923944478) (lf 58829040082955) (lf 58829040082955)) (node (lf 62129722466349) (lf 1125988426656464904) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243039680132481045) (lf 3244399) (lf 738675003700232212) (lf 1243039680132481045)) (node (lf 1482805) (lf 1135039055815114819) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 7600959373956556062766) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538391) (lf 108862456250388) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 981886983952629915) (lf 1134986279256350736) (lf 10335322138) (lf 981886983952629915)) (node (lf 16845889723) (lf 8043483061248158040088) (lf 16845889723) (lf 16845889723)) (node (lf 138003407790235) (lf 9150485882748046737466) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792886373586534460) (lf 1157559255659610148) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1188989886728896521) (lf 3244315) (lf 137449758998636) (lf 1188989886728896521)) (node (lf 100617059360903) (lf 1144006672784883747) (lf 127556637229126) (lf 100617059360903)) (node (lf 1459212463857246274) (lf 9372026939125384740892) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 133056343867586) (lf 9372026971011221946454) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 9961448981879765196810) (lf 3211591) (lf 111060070252556) (lf 9961448981879765196810)) (node (lf 3288719399) (lf 1135017065582231619) (lf 3288719399) (lf 3288719399)) (node (lf 59928820162629) (lf 9150404808059149271080) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974385) (lf 909815644810723340) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879239) (lf 3277175) (lf 15570108436) (lf 118207768879239)) (node (lf 65424633159703) (lf 8043465042451602014224) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 9371873826633658515502) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372058511608756486326) (lf 88520752922646) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8117414157133615939724) (lf 1080947480969371672) (lf 137449289236506) (lf 8117414157133615939724)) (node (lf 8389107757) (lf 9371765728147973521432) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 9371927876426256826426) (lf 6241755165) (lf 6241755165)) (node (lf 140204578889919) (lf 1157559255793827878) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 6198790635083801870468) (lf 3260709) (lf 7305604282303086018568) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 927837185984806947) (lf 135255500439656) (lf 57727112224777)) (node (lf 7896134315035445444742) (lf 8043591150937750011934) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 88520753422358) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927837190414786694) (lf 3539277) (lf 7305604285601620901902) (lf 927837190414786694)) (node (lf 7583703087) (lf 1135020364117164067) (lf 7583703087) (lf 7583703087)) (node (lf 6375989323) (lf 7896134297435675148328) (lf 6375989323) (lf 6375989323)) (node (lf 68727597867093) (lf 1157507577135939598) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107210772) (lf 3391869) (lf 9076536757075279380502) (lf 84628054252200188107210772)) (node (lf 135801968320663) (lf 6862945479326081286160) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 8855355988668131672116) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 738675009941438490) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86441664369572614550765582) (lf 981891931620196380) (lf 9076689887159191650340) (lf 86441664369572614550765582)) (node (lf 4228309039) (lf 6715326497336932417564) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 8855419050058031251528) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 141303619682372) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1157552661139882058) (lf 1204357)) (node (lf 29140078370853) (lf 927828389891694622) (lf 9224263840848648126502) (lf 29140078370853)) (node (lf 499761) (lf 6863008536317934354460) (lf 499761) (lf 499761)) (node (lf 729169) (lf 9298276018015710412876) (lf 729169) (lf 729169))) (node (node (lf 9887652997286160605194) (lf 3359023) (lf 135249057988616) (lf 9887652997286160605194)) (node (lf 6789194545579406164104) (lf 963870381587218467) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147913) (lf 9150485867354883948574) (lf 128106595147913) (lf 128106595147913)) (node (lf 893035) (lf 1157533965012746248) (lf 893035) (lf 893035))) (node (node (lf 7674638256168252850316) (lf 3309923) (lf 8560199055398266290190) (lf 7674638256168252850316)) (node (lf 12550840467) (lf 1080983764853276707) (lf 12550840467) (lf 12550840467)) (node (lf 7583965257) (lf 9298077842039919706156) (lf 7583965257) (lf 7583965257)) (node (lf 9150688575524852891828) (lf 1157559254183215118) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10404368998033204142090) (lf 783705504496336912) (lf 90170288537626) (lf 10404368998033204142090)) (node (lf 12416524441) (lf 9150485859658302554128) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 8855401025763917086774) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663513274) (lf 1157516374705487908) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 16510099574) (lf 13355835527)) (node (lf 1026919682362613892) (lf 1144001175226703902) (lf 1126010965704917060) (lf 1026919682362613892)) (node (lf 2105505) (lf 8043699236229295472668) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 9372062995410194464846) (lf 2105553) (lf 2105553))) (node (node (lf 918828891648401540) (lf 3440961) (lf 84671790792716) (lf 918828891648401540)) (node (lf 11068532865974057410572) (lf 981891933633462330) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 99740291233316286277107722) (lf 7600842277067709333544) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429734148749316948012) (lf 725162012774154252) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 47830836387863) (lf 3342703) (lf 11006148628) (lf 47830836387863)) (node (lf 11363464596172608667668) (lf 1144046259834699888) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12544308438262711230532) (lf 7600977388355065577518) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775308983) (lf 127554154201108) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15944730714125) (lf 702645107102547992) (lf 1125984577425801242) (lf 15944730714125)) (node (lf 2056379) (lf 8043492068447412797464) (lf 2056379) (lf 2056379)) (node (lf 9224371956933029609626) (lf 7896134307331279798330) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975676) (lf 91270270189606) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 92919001325703) (lf 3391773) (lf 1157562559563251828) (lf 92919001325703)) (node (lf 1035927981531660455) (lf 927836086473351212) (lf 137452242026566) (lf 1035927981531660455)) (node (lf 1468216364308684866) (lf 7379454321087469649950) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 134155989721252) (lf 9150666044325327929434) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 87420906365063) (lf 3342663) (lf 135249326424076) (lf 87420906365063)) (node (lf 4228243471) (lf 1080976068271767587) (lf 4228243471) (lf 4228243471)) (node (lf 114912724082829) (lf 8855274917277769089064) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279994892218925104) (lf 9396297740) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118209782210711) (lf 3424633) (lf 16778215444) (lf 118209782210711)) (node (lf 11437512784544503480342) (lf 6862891436130552741904) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856315822102) (lf 8855401021365870575662) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 113643749955258445145505848) (lf 10805755926) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 34636696870935) (lf 711654507528044572) (lf 1125984577426128922) (lf 34636696870935)) (node (lf 12685107357) (lf 7822320290746845429784) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 9372080998813587701818) (lf 16980353243) (lf 16980353243)) (node (lf 1153061709118423230) (lf 1157562554328760358) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 7379454317793767399558) (lf 3211559) (lf 6125057697579801018376) (lf 7379454317793767399558)) (node (lf 89464347826477860678582280) (lf 981880382318559267) (lf 16778215532) (lf 89464347826477860678582280)) (node (lf 1646665) (lf 8043600158137004769310) (lf 1646665) (lf 1646665)) (node (lf 1621361843598065704) (lf 17247862817) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 9346855575561) (lf 3424599) (lf 6125057700878335901710) (lf 9346855575561)) (node (lf 3288670225) (lf 981901273039798307) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 8855401018067335692328) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407239156768820) (lf 747686058359308302) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 119307280507017) (lf 3539325) (lf 909809593067536406) (lf 119307280507017)) (node (lf 3825655849) (lf 8043537100045640073232) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 9371927873127721943092) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 891801247240732698) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8191075032088930599054) (lf 1134992876326117404) (lf 127554355527716) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 7895918118056491204636) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 9372026963314640552008) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 141304022384708) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1157560357721391178) (lf 1597587)) (node (lf 1315079681447600162) (lf 954849988058832926) (lf 11140956198) (lf 1315079681447600162)) (node (lf 1564849) (lf 7379535384781250838556) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 8043744299713359953998) (lf 1827037) (lf 1827037))) (node (node (lf 86321394720901) (lf 3506479) (lf 7453124193896525578252) (lf 86321394720901)) (node (lf 8560118009301034123400) (lf 1116992771199623222) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1044949476249747592) (lf 7896134291938117009438) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 876619) (lf 1044923633363648520) (lf 876619) (lf 876619))) (node (node (lf 1237139) (lf 3309929) (lf 9530343438) (lf 1237139)) (node (lf 16308986039) (lf 1117012562409111619) (lf 16308986039) (lf 16308986039)) (node (lf 14027448521) (lf 9372080991117006307372) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 1157562552718147598) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008792731) (lf 900799095143686160) (lf 9224110711864247484442) (lf 102815008792731)) (node (lf 1414164371881811994) (lf 9371864802941729341456) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 67626341195803) (lf 9371927874227233570870) (lf 67626341195803) (lf 67626341195803)) (node (lf 2072701) (lf 1157536165915082788) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7305658333200028598407) (lf 3277079) (lf 141302814310504) (lf 7305658333200028598407)) (node (lf 10846928735012546469922) (lf 900812289283219496) (lf 16509747268) (lf 10846928735012546469922)) (node (lf 581699) (lf 8043735265026314502172) (lf 581699) (lf 581699)) (node (lf 876579) (lf 9372026969911710318676) (lf 876579) (lf 876579))) (node (node (lf 1171471) (lf 3547567) (lf 91268860657676) (lf 1171471)) (node (lf 11879686285) (lf 1135009369000722467) (lf 11879686285) (lf 11879686285)) (node (lf 113263389532354) (lf 9150368779262130241576) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523751471) (lf 738678858970333196) (lf 8523751471) (lf 8523751471))) (node (node (lf 1252047977422454807) (lf 3482023) (lf 909818389160312852) (lf 1252047977422454807)) (node (lf 16443187381) (lf 1144052852273938467) (lf 16443187381) (lf 16443187381)) (node (lf 134155184308437) (lf 9298077843139431333934) (lf 134155184308437) (lf 134155184308437)) (node (lf 140204310323383) (lf 141303619682324) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 51129237069837) (lf 810731500307120152) (lf 9076689881661633511450) (lf 51129237069837)) (node (lf 4094124085) (lf 7527028270378879615000) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 8043735281518988918842) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 1157536166049300518) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110510650499205) (lf 3359007) (lf 76974940848136) (lf 110510650499205)) (node (lf 1384489) (lf 1080958476085461027) (lf 127556905664586) (lf 1384489)) (node (lf 127007486189767) (lf 6862963501421172195358) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 9372081016405773746266) (lf 16577781959) (lf 16577781959))) (node (node (lf 113810124972175) (lf 3490121) (lf 747675606019375118) (lf 113810124972175)) (node (lf 12819226791) (lf 1144026463994478659) (lf 12819226791) (lf 12819226791)) (node (lf 114362968260748) (lf 7896107275837910876200) (lf 114362968260748) (lf 114362968260748)) (node (lf 1153054011328954544) (lf 1098966829160628236) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7896026202252887867526) (lf 3539321) (lf 84672461881366) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 9371648630159615164432) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 9298239972726016966702) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456473) (lf 88520753250326) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52231030431771) (lf 878304192388087836) (lf 9002758795676143108132) (lf 52231030431771)) (node (lf 16980091061) (lf 8855401009271242670104) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 8855365006862502707272) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 141300800766020) (lf 1056893) (lf 1056893)))) (node (node (node (lf 5033271307) (lf 3326247) (lf 91268592222216) (lf 5033271307)) (node (lf 92919941079177) (lf 1116988373153112110) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 7527109338470707314718) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 725157614459142152) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44531361882121) (lf 3318163) (lf 9002749776382260445198) (lf 44531361882121)) (node (lf 11879702697) (lf 1144030862041055267) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378728646) (lf 9150566937645734903848) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104664576213) (lf 141296774184974) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7969822190145161576584) (lf 3539327) (lf 1107967979624628246) (lf 7969822190145161576584)) (node (lf 3825639449) (lf 7379508356586416799760) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 8043618185729653817398) (lf 8120901705) (lf 8120901705)) (node (lf 69827243630683) (lf 17248239642) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1318945) (lf 774706000279396382) (lf 137449960325156) (lf 1318945)) (node (lf 12819325087) (lf 9297870667660967264284) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 8855365009061525962828) (lf 14967070879) (lf 14967070879)) (node (lf 3326211) (lf 1044943976006484038) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 11074117765) (lf 3326223) (lf 15570313320) (lf 11074117765)) (node (lf 99517145063557) (lf 981871586225709086) (lf 1098969576329019430) (lf 99517145063557)) (node (lf 1548465) (lf 8043618171436002656284) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 9371909873022863589454) (lf 1826977) (lf 1826977))) (node (node (lf 112710479126669) (lf 3408183) (lf 747674506507747340) (lf 112710479126669)) (node (lf 12483674284) (lf 1144021519950659638) (lf 12483674284) (lf 12483674284)) (node (lf 1663051) (lf 8855419026968287068190) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 1098966828892192776) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46732801155093) (lf 3244397) (lf 1125977980356362254) (lf 46732801155093)) (node (lf 133053390700724) (lf 1144034160575987779) (lf 133053390700724) (lf 133053390700724)) (node (lf 16174948557) (lf 9150404811357684154414) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537923154006) (lf 141298250317844) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 102815008776339) (lf 981863889644052496) (lf 9002758790178584969242) (lf 102815008776339)) (node (lf 12685107355) (lf 5829873772398985314328) (lf 12685107355) (lf 12685107355)) (node (lf 138003542139083) (lf 9372062982216054931510) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 17248321572) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 40134926016521) (lf 3473689) (lf 1157562558757945448) (lf 40134926016521)) (node (lf 100617059377319) (lf 1080956277062393896) (lf 135247849947204) (lf 100617059377319)) (node (lf 46734412161093) (lf 9150566931048665137180) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 9298140915524447191126) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3260741) (lf 891789696731480076) (lf 43432789811215)) (node (lf 97318390243469) (lf 981894675969933347) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 7379517376979811090472) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648386740367212590) (lf 747674512614801420) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 100615582834835) (lf 3277173) (lf 1125991174495322132) (lf 100615582834835)) (node (lf 134702591025317) (lf 5829855753602429288464) (lf 134702591025317) (lf 134702591025317)) (node (lf 16376365269) (lf 8043708253324154880046) (lf 16376365269) (lf 16376365269)) (node (lf 9372063017957968363702) (lf 738672810918182934) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 85837127663781805736230924) (lf 918817891967852568) (lf 127553684439066) (lf 85837127663781805736230924)) (node (lf 4094074925) (lf 7379472332187444281368) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 9371909862027747311674) (lf 6241820749) (lf 6241820749)) (node (lf 8523833407) (lf 1157552658723962918) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 92919001391241) (lf 3522847) (lf 9126969352) (lf 92919001391241)) (node (lf 57727649128487) (lf 1144008871808360492) (lf 137452510462026) (lf 57727649128487)) (node (lf 127008023109831) (lf 8043564129339985739806) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 9372081032898448162936) (lf 1908841) (lf 1908841))) (node (node (lf 113811198697607) (lf 3244363) (lf 82472901722126) (lf 113811198697607)) (node (lf 1450033) (lf 981897974504865827) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 9371846801737359360040) (lf 1695823) (lf 1695823)) (node (lf 16846348531) (lf 1157562552583929868) (lf 16846348531) (lf 16846348531))) (node (node (lf 13745439023113) (lf 3244411) (lf 738672806824542230) (lf 13745439023113)) (node (lf 12282290327) (lf 7379409277394614468624) (lf 12282290327) (lf 12282290327)) (node (lf 1108007568621101206) (lf 9371765743541136310324) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445854497302812360920) (lf 1157560354231730198) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86440483642843358226989070) (lf 954848888546943004) (lf 11006410788) (lf 86440483642843358226989070)) (node (lf 4228341815) (lf 9372062965723380514840) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 8855401035659521736776) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 2105412) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1155085) (lf 3457321) (lf 9127362568) (lf 1155085)) (node (lf 128105521160359) (lf 1144009971319988270) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877828) (lf 8043618172535514284062) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 725162012505718792) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907429036952849072136) (lf 3473761) (lf 9224119712466432475150) (lf 82209907429036952849072136)) (node (lf 11879686289) (lf 981902379597906006) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378695822) (lf 9372026945722454507560) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905641205941) (lf 1157536164438687758) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 32437673631771) (lf 684626310546522128) (lf 127553416003606) (lf 32437673631771)) (node (lf 8120639513) (lf 9371765723749927010320) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 9371846809433940754486) (lf 14564384969) (lf 14564384969)) (node (lf 13946306041455445884986) (lf 141297579819034) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 270353) (lf 810734798842003486) (lf 9076897052742051069988) (lf 270353)) (node (lf 17114325175) (lf 8043537106642709839900) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 9371900864724097204300) (lf 17114587343) (lf 17114587343)) (node (lf 3482023) (lf 1098987171535028294) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548875) (lf 3211529) (lf 1157562556476244038) (lf 548875)) (node (lf 303139) (lf 900806791724818462) (lf 1098969576328691750) (lf 303139)) (node (lf 516153) (lf 7379481341585722294300) (lf 516153) (lf 516153)) (node (lf 778321) (lf 9150666036628746534988) (lf 778321) (lf 778321))) (node (node (lf 42333143965709) (lf 3457325) (lf 127552476479496) (lf 42333143965709)) (node (lf 128105521160357) (lf 1135006070465789987) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 7600959365160463040542) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 88519813398536) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 97316510998665) (lf 3195235) (lf 108861181181966) (lf 97316510998665)) (node (lf 12550856885) (lf 1135024762163740739) (lf 12550856885) (lf 12550856885)) (node (lf 5436448841) (lf 7527172396562072010796) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618513108) (lf 88520216379406) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50029859659787) (lf 711647910458277904) (lf 6125057707475405668378) (lf 50029859659787)) (node (lf 12416622761) (lf 7822320286348798918672) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 9150512902146787754038) (lf 14564368537) (lf 14564368537)) (node (lf 140204578857147) (lf 1125988427864424474) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 13355786375) (lf 3490065) (lf 2105452) (lf 13355786375)) (node (lf 810742502202318980) (lf 1116979577060089886) (lf 1126008766681628740) (lf 810742502202318980)) (node (lf 2105529) (lf 7527172387765978988572) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 9150666037728258162766) (lf 1777873) (lf 1777873))) (node (node (lf 112711552966797) (lf 3350935) (lf 6125012663782550487052) (lf 112711552966797)) (node (lf 59927477723173) (lf 963872580610506787) (lf 59927477723173) (lf 59927477723173)) (node (lf 58829979639883) (lf 9372026940224896368670) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792233005) (lf 725157614727577612) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1243039680132513813) (lf 3260783) (lf 10334978068) (lf 1243039680132513813)) (node (lf 31339638464533) (lf 1135039060579942512) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 8855337970971087274030) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 141300800765972) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981886983818403986) (lf 1134986279256612880) (lf 1044919782925172762) (lf 981886983818403986)) (node (lf 12819325083) (lf 6198817661073102192664) (lf 12819325083) (lf 12819325083)) (node (lf 1126021967399051466) (lf 8043699252721969889338) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 139105067245789) (lf 1107975679092113444) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1188989886728962057) (lf 3277083) (lf 141304022384748) (lf 1188989886728962057)) (node (lf 127005875364007) (lf 1144006672785104936) (lf 13288439878) (lf 127005875364007)) (node (lf 1630279) (lf 9372080982320913285148) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 9298276023513268551766) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593097067841052682) (lf 3227975) (lf 127552744914956) (lf 9961593097067841052682)) (node (lf 3288719375) (lf 1144024264971190339) (lf 3288719375) (lf 3288719375)) (node (lf 59929625468997) (lf 9371765736944066543656) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194665) (lf 1157536164304470028) (lf 7584194665) (lf 7584194665))) (node (node (lf 118209782161559) (lf 3309943) (lf 884756) (lf 118209782161559)) (node (lf 11437260579666835849238) (lf 5829873768000938803216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65427317907479) (lf 8855392014166615818286) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 891801246972297238) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224588) (lf 1134990677302861848) (lf 9003056027753991962650) (lf 990895282853224588)) (node (lf 8389107741) (lf 7379535382582227583000) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 9150666026733141884986) (lf 8389369885) (lf 8389369885)) (node (lf 1153061709118619870) (lf 1107976778603741222) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 7379382255801213173892) (lf 3309861) (lf 84671522357256) (lf 7379382255801213173892)) (node (lf 89462576903014139050622984) (lf 927837185984978990) (lf 137454523727976) (lf 89462576903014139050622984)) (node (lf 8486430125394151096454) (lf 6863008537417445982238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361844068098120) (lf 17247535137) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 927837191354318991) (lf 3391829) (lf 7453178238191565750286) (lf 927837191354318991)) (node (lf 3288703017) (lf 1135020364117164099) (lf 3288703017) (lf 3288703017)) (node (lf 5302214671) (lf 8855364989270316662824) (lf 5302214671) (lf 5302214671)) (node (lf 68727597867061) (lf 725164211931660302) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 9224110709665224228886) (lf 84628054252200188107210760)) (node (lf 9076653869361651826838) (lf 7379454313390888255504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 9371864822732938641460) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 747686059164614682) (lf 2056315) (lf 2056315))) (node (node (lf 87421577519247) (lf 1080949679992365084) (lf 9224263839749136498724) (lf 87421577519247)) (node (lf 4228309023) (lf 6862900449926877265948) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 9150566955237920948296) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 135250735710276) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 111061479817290) (lf 1597573)) (node (lf 10773132750418941878306) (lf 927828389891956766) (lf 111061815083046) (lf 10773132750418941878306)) (node (lf 96718788214909369626001440) (lf 7379517370382741323804) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 9372062994310682837068) (lf 1056857) (lf 1056857))) (node (node (lf 9887797112474236461066) (lf 3408175) (lf 137448081276936) (lf 9887797112474236461066)) (node (lf 8560118009301034123428) (lf 981884780365135907) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 8043699237328807100446) (lf 128107668906121) (lf 128107668906121)) (node (lf 8255283307) (lf 1157536164036034568) (lf 8255283307) (lf 8255283307))) (node (node (lf 7674638256168252850312) (lf 3342691) (lf 909805197302775822) (lf 7674638256168252850312)) (node (lf 16308986037) (lf 1080983764853276739) (lf 16308986037) (lf 16308986037)) (node (lf 5436416017) (lf 9371864818334892130348) (lf 5436416017) (lf 5436416017)) (node (lf 9298262528114529304756) (lf 1107974028549603342) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10404369013426366930954) (lf 819734301515366416) (lf 738675008532152346) (lf 10404369013426366930954)) (node (lf 16711622825) (lf 9298059812248247402512) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 9150548930943806783542) (lf 1794139) (lf 1794139)) (node (lf 1144052860663316666) (lf 90170758561828) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 11208417415) (lf 3293461) (lf 17248993398) (lf 11208417415)) (node (lf 1026919682631049348) (lf 1144001175226966046) (lf 15570108484) (lf 1026919682631049348)) (node (lf 9445588753034933305504) (lf 8855355975473992138780) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 9372081009808703979598) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453732493) (lf 3473729) (lf 8559982881516640485388) (lf 918828892453732493)) (node (lf 11068532865973856010252) (lf 1080966172666970147) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 99740291233317385788735498) (lf 7895990182247599030312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845393964) (lf 1157507577001721868) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 47832447000599) (lf 3408241) (lf 1107975676205760532) (lf 47832447000599)) (node (lf 11363716799950966136868) (lf 1135043453861691427) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12544200349672429617172) (lf 8043699246124900122670) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140204310421719) (lf 141302814277652) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 33537051025429) (lf 711652306357305368) (lf 108861986488346) (lf 33537051025429)) (node (lf 16845856923) (lf 6715371531134182948888) (lf 16845856923) (lf 16845856923)) (node (lf 1126020867820175514) (lf 8043708259921224646714) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513900345000124) (lf 141298384797734) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 110512261111943) (lf 3440925) (lf 1126035157578367094) (lf 110512261111943)) (node (lf 1035923583082487942) (lf 954857684640038947) (lf 1044943972449714246) (lf 1035923583082487942)) (node (lf 1468220762355195970) (lf 7822176178857304195102) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16577798375) (lf 9298239996915272777818) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387271) (lf 3375433) (lf 137448349712396) (lf 96216999387271)) (node (lf 11142112670088899641358) (lf 1135019264605519907) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793849485) (lf 9150422822457658785832) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663492304) (lf 17248124940) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 127550597431316) (lf 6715326495144419672198)) (node (lf 12416639143) (lf 7379400270195359711248) (lf 12416639143) (lf 12416639143)) (node (lf 135804250415303) (lf 9150548926545760272430) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955257345633878072) (lf 17248206870) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882915351) (lf 878288799225069596) (lf 9076897047244492931098) (lf 52228882915351)) (node (lf 16980091067) (lf 7896107267041817853976) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 8855355999663247949896) (lf 14832853149) (lf 14832853149)) (node (lf 1153061708849987774) (lf 108862456250436) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 7379454317793767399556) (lf 3227943) (lf 90169080578056) (lf 7379454317793767399556)) (node (lf 89464347826477860678565896) (lf 981880382318731310) (lf 135256305746036) (lf 89464347826477860678565896)) (node (lf 44535120453701) (lf 9150404802561591132190) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915945) (lf 141303619682337) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 26939175854093) (lf 3359067) (lf 7305649321597894688782) (lf 26939175854093)) (node (lf 7583703081) (lf 1080980466318344227) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 9150548923247225389096) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675405039931916340) (lf 747675612126429198) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 828750302635278472) (lf 3359103) (lf 10066886678) (lf 828750302635278472)) (node (lf 3825655833) (lf 7379472327789397770256) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 9298239976024551850036) (lf 5973385289) (lf 5973385289)) (node (lf 68727732002907) (lf 909815645750247450) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 8191210140627843104918) (lf 1144000075715076124) (lf 11006738468) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 8043492070646436053020) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 9372062992111659581512) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 1157536168196784198) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 106662426886276) (lf 3244303) (lf 1157562556744679498) (lf 106662426886276)) (node (lf 99517413531813) (lf 963857187447529502) (lf 134151559610406) (lf 99517413531813)) (node (lf 1564833) (lf 7527109337371195686940) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 8855401038958056620110) (lf 1827033) (lf 1827033))) (node (node (lf 95117487743109) (lf 3391797) (lf 78074720927756) (lf 95117487743109)) (node (lf 8560118009301034107016) (lf 1135007169977434147) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044953874296258696) (lf 8043735266125826129950) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8255266891) (lf 1157552656710696968) (lf 8255266891) (lf 8255266891))) (node (node (lf 1269907) (lf 3342697) (lf 134149948997646) (lf 1269907)) (node (lf 16308953235) (lf 1135026961187029027) (lf 16308953235) (lf 16308953235)) (node (lf 16174948559) (lf 7379508373079091216430) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 88520752545812) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407194837147) (lf 927820693310300176) (lf 747682205102555162) (lf 120407194837147)) (node (lf 1414197357364871227) (lf 8043708236831480463376) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 67626072629275) (lf 9150666024534118629430) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084845) (lf 11006148641) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1122313) (lf 3293463) (lf 1157559260223012968) (lf 1122313)) (node (lf 1324083581899038754) (lf 927833887449874467) (lf 16778215492) (lf 1324083581899038754)) (node (lf 614467) (lf 8855392004271011168284) (lf 614467) (lf 614467)) (node (lf 194620672196642) (lf 9372081013107238862932) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 17043571204107) (lf 3178821) (lf 747674511205515276) (lf 17043571204107)) (node (lf 12684992677) (lf 1135009369000796218) (lf 12684992677) (lf 12684992677)) (node (lf 119860459299010) (lf 9297942731852075089960) (lf 119860459299010) (lf 119860459299010)) (node (lf 7583948847) (lf 1157515273583230988) (lf 7583948847) (lf 7583948847))) (node (node (lf 1252047979033067543) (lf 3539313) (lf 11140382740) (lf 1252047979033067543)) (node (lf 12685058213) (lf 1144052852273938499) (lf 12685058213) (lf 12685058213)) (node (lf 14765719765) (lf 9371864819434403758126) (lf 14765719765) (lf 14765719765)) (node (lf 140204310192311) (lf 141303753916436) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127537679366701088780) (lf 837753097467224088) (lf 9224263834251578359834) (lf 85837127537679366701088780)) (node (lf 4094124077) (lf 7895963151853741735960) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 8043744288718243676218) (lf 6241869901) (lf 6241869901)) (node (lf 8523833463) (lf 11141390374) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 92919001325701) (lf 3408159) (lf 6051171642093026263048) (lf 92919001325701)) (node (lf 31338833174565) (lf 1080958476085649452) (lf 13556875338) (lf 31338833174565)) (node (lf 113812943986823) (lf 8043555122140730982430) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781927) (lf 9298276037806919712880) (lf 16577781927) (lf 16577781927))) (node (node (lf 113811198713999) (lf 3539273) (lf 9529622542) (lf 113811198713999)) (node (lf 11745419407) (lf 1144026468625399884) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989769868) (lf 8043681228427855724584) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577896691) (lf 1157559254048997388) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900678) (lf 3162491) (lf 8559982887014198624278) (lf 7896026205551489900678)) (node (lf 12819292327) (lf 6198817656675055681552) (lf 12819292327) (lf 12819292327)) (node (lf 135804116066455) (lf 9372026949020989390894) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238745) (lf 141297311383574) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696838159) (lf 900805692213190684) (lf 9076545771971115532324) (lf 34636696838159)) (node (lf 12684992669) (lf 9371909843336049639448) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 9150512912042392404040) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 557089) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1812062219) (lf 3375401) (lf 9002758780282980319240) (lf 1812062219)) (node (lf 128104447402149) (lf 1135002771930857507) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 7600896314765679738910) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 1157503178686709768) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82208726765350394861289480) (lf 3375457) (lf 9076536752677232869390) (lf 82208726765350394861289480)) (node (lf 11879702673) (lf 1144030862041055299) (lf 11879702673) (lf 11879702673)) (node (lf 8191291231262545068174) (lf 9371927866530652176424) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028069) (lf 891801246435426318) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 972878685320454280) (lf 107212852977692) (lf 1125982378402545686) (lf 972878685320454280)) (node (lf 8120639541) (lf 7379517363785671557136) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 7896107283534492270646) (lf 5973286937) (lf 5973286937)) (node (lf 69827243630651) (lf 1044923634571608090) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 270367) (lf 774706001822973982) (lf 1044925280752042020) (lf 270367)) (node (lf 17114325179) (lf 9371657643955939688476) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 9150512914241415659596) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 1157552660871446598) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90169349832837) (lf 3375377) (lf 17248878696) (lf 90169349832837)) (node (lf 125906229469349) (lf 981891931754414110) (lf 9224471006431507546150) (lf 125906229469349)) (node (lf 1548449) (lf 8855274910680699322396) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 8855419053356566134862) (lf 1810649) (lf 1810649))) (node (node (lf 112711552868493) (lf 3424567) (lf 9395404812) (lf 112711552868493)) (node (lf 1425580) (lf 900822184887795747) (lf 1425580) (lf 1425580)) (node (lf 50033081294923) (lf 9150566932148176764958) (lf 50033081294923) (lf 50033081294923)) (node (lf 59930564993069) (lf 1157559253780561928) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 46732801187861) (lf 3309933) (lf 738672804676943892) (lf 46732801187861)) (node (lf 133053122248850) (lf 1144034165206794330) (lf 133053122248850) (lf 133053122248850)) (node (lf 14027432081) (lf 8043618181331607306286) (lf 14027432081) (lf 14027432081)) (node (lf 1684412239320891446) (lf 91270269943828) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 120409073901723) (lf 981863889644314640) (lf 9076545766473557393434) (lf 120409073901723)) (node (lf 16845873339) (lf 6198808653873847435288) (lf 16845873339) (lf 16845873339)) (node (lf 121510733373595) (lf 9372080996614564446262) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 1044925284308811812) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 40134926082057) (lf 3490073) (lf 141303619682412) (lf 40134926082057)) (node (lf 96218610196615) (lf 1116985074618007587) (lf 137447141638212) (lf 96218610196615)) (node (lf 11953868503918762827842) (lf 9298140883638609985564) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1990887) (lf 9371927891819419615318) (lf 1990887) (lf 1990887))) (node (node (lf 43433863553039) (lf 3293509) (lf 909804095509397516) (lf 43433863553039)) (node (lf 103915460010125) (lf 981894683016511560) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 7600878305864728363048) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648379043382935598) (lf 88520081833996) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 118207768879251) (lf 3309941) (lf 557076) (lf 118207768879251)) (node (lf 1098981675520925860) (lf 6862873421732043227152) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134155184308437) (lf 8855364992568851546158) (lf 134155184308437) (lf 134155184308437)) (node (lf 9372063017957968232630) (lf 1157515274254319638) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 121506572230797) (lf 927825091356811288) (lf 10335649818) (lf 121506572230797)) (node (lf 4094074909) (lf 7379481339386699038744) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 8855419042361449857082) (lf 8389369941) (lf 8389369941)) (node (lf 8523800671) (lf 91270270517286) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 110511187435657) (lf 3178789) (lf 1044909887320129544) (lf 110511187435657)) (node (lf 57727112241161) (lf 819750794189783086) (lf 1126010965705195594) (lf 57727112241161)) (node (lf 118211393151111) (lf 6862999530218191224862) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 141296371245064) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198828687) (lf 3293515) (lf 6051225688587089690638) (lf 113811198828687)) (node (lf 3288719405) (lf 981897981551394894) (lf 3288719405) (lf 3288719405)) (node (lf 5436465227) (lf 8855355982071061905448) (lf 5436465227) (lf 5436465227)) (node (lf 2023667) (lf 88520215658510) (lf 2023667) (lf 2023667))) (node (node (lf 31337759301641) (lf 3277179) (lf 90170020102166) (lf 31337759301641)) (node (lf 16577388711) (lf 7600770206279531741200) (lf 16577388711) (lf 16577388711)) (node (lf 1108004270018969750) (lf 8043618184630142189620) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445854497302812360888) (lf 1125988427595989014) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664234464075638292494) (lf 963856087935901724) (lf 1044925280483311652) (lf 86441664234464075638292494)) (node (lf 4228341807) (lf 9372080980121890029592) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 9150548940839411433544) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 127554154201156) (lf 2105593) (lf 2105593)))) (node (node (node (lf 15944059559947) (lf 3506473) (lf 1107960283043233800) (lf 15944059559947)) (node (lf 128104447402121) (lf 837768490630152227) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754491495030974873608) (lf 8855274911780210950174) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136904835670185) (lf 1157507576733286408) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849055752) (lf 3490145) (lf 891790796243107854) (lf 82209907429036952849055752)) (node (lf 16174686381) (lf 1080981565829988387) (lf 16174686381) (lf 16174686381)) (node (lf 999912930287337614) (lf 9372062974519473537064) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641074869) (lf 10805690382) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50029859676187) (lf 684626312694005776) (lf 10067214358) (lf 50029859676187)) (node (lf 12416639157) (lf 7379535378184181071888) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 7896125297933001785398) (lf 16711885015) (lf 16711885015)) (node (lf 13946297033705294348346) (lf 1098966830100152346) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1319071) (lf 819741997224189982) (lf 9224480012531250675748) (lf 1319071)) (node (lf 12819226783) (lf 6862963500321660567580) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 8855401037858544992332) (lf 14966972575) (lf 14966972575)) (node (lf 3514795) (lf 1157559257941311558) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 141841429446666) (lf 3293449) (lf 13557309514) (lf 141841429446666)) (node (lf 319523) (lf 918821190502735902) (lf 1125991174495567910) (lf 319523)) (node (lf 516145) (lf 7379508363183486566428) (lf 516145) (lf 516145)) (node (lf 761945) (lf 9298239989218691383372) (lf 761945) (lf 761945))) (node (node (lf 42334217707533) (lf 3506477) (lf 9127690248) (lf 42334217707533)) (node (lf 128104447385737) (lf 1144013269854748707) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 7896107270340352737310) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579047833768) (lf 141296371531784) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6493974569610265067656) (lf 3228003) (lf 9224263827654508593166) (lf 6493974569610265067656)) (node (lf 12282405011) (lf 1144031961552699427) (lf 12282405011) (lf 12282405011)) (node (lf 7583965261) (lf 8043699245025388494892) (lf 7583965261) (lf 7583965261)) (node (lf 9298276040563618513076) (lf 141296774512654) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50031738740763) (lf 756683906732064784) (lf 738675005847797786) (lf 50031738740763)) (node (lf 12416622745) (lf 7896107262643771342864) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 9371873831031705026614) (lf 16711885001) (lf 16711885001)) (node (lf 140204578660539) (lf 1157562553523453978) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 10134610055) (lf 3522833) (lf 16375881844) (lf 10134610055)) (node (lf 1026919682631073957) (lf 1134993975837745182) (lf 13556596804) (lf 1026919682631073957)) (node (lf 1450145) (lf 7822320292945868685340) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 9298239990318203011150) (lf 2105561) (lf 2105561))) (node (node (lf 774704907479523460) (lf 3375425) (lf 693631312992616460) (lf 774704907479523460)) (node (lf 59926403915789) (lf 981886979388424227) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291233317385855918146) (lf 9372080983420424912926) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193594314408012) (lf 88520081440780) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1237015) (lf 3285391) (lf 1044919782924828692) (lf 1237015)) (node (lf 33538661720085) (lf 1144046255204073507) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 9150485876150976970798) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204444672183) (lf 1318932) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 981886983952621714) (lf 1143993478645309456) (lf 84669643653146) (lf 981886983952621714)) (node (lf 16845889723) (lf 6862900447727854010392) (lf 16845889723) (lf 16845889723)) (node (lf 999920078253801626) (lf 9298077849736501100602) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 139105067245757) (lf 1157560355171254308) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 92918464454791) (lf 3293467) (lf 1108019659557224564) (lf 92918464454791)) (node (lf 127005875298439) (lf 783720897659125804) (lf 134153707094086) (lf 127005875298439)) (node (lf 47834058006599) (lf 6715371534432717832222) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241445) (lf 9372062999808240975958) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593105863934074890) (lf 3260743) (lf 9396125708) (lf 9961593105863934074890)) (node (lf 4228243495) (lf 954875276826345507) (lf 4228243495) (lf 4228243495)) (node (lf 59928551661581) (lf 7379535391378320605224) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194641) (lf 9395511308) (lf 7584194641) (lf 7584194641))) (node (node (lf 118208171532435) (lf 3375481) (lf 16375513108) (lf 118208171532435)) (node (lf 11437512784544570728486) (lf 6198808649475800924176) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65426780905495) (lf 9298113871936450363438) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 1157533965952270358) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 1143997876691820568) (lf 9224416956638909235226) (lf 1302559)) (node (lf 12685107381) (lf 8043618169236979400728) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 9298239979323086733370) (lf 14832853205) (lf 14832853205)) (node (lf 1153061709118619838) (lf 1157560355305472038) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 7379454313395251101828) (lf 3326245) (lf 693629116653715464) (lf 7379454313395251101828)) (node (lf 89464347826477860678582308) (lf 963865983540641827) (lf 16375513196) (lf 89464347826477860678582308)) (node (lf 8486466154191170060422) (lf 7379517371482252951582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361844068098088) (lf 141300800765985) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 927837191354310790) (lf 3424597) (lf 84671925010446) (lf 927837191354310790)) (node (lf 3288702993) (lf 1144027563506122787) (lf 3288702993) (lf 3288702993)) (node (lf 5302181903) (lf 9150512894450206359592) (lf 5302181903) (lf 5302181903)) (node (lf 66528305913909) (lf 1157509776159227918) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252200188107194376) (lf 3473789) (lf 91269531746326) (lf 84628054252200188107194376)) (node (lf 1515577) (lf 7527028265980833103888) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 9371909858729212428340) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979499) (lf 88521021358106) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 122606218043535) (lf 1080949679992627228) (lf 111061680865316) (lf 122606218043535)) (node (lf 8523341879) (lf 7379409283991684235292) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 9150666034429723279432) (lf 8523604047) (lf 8523604047)) (node (lf 3219847) (lf 141303753916484) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 141300801044554) (lf 1204359)) (node (lf 1315075283132653602) (lf 927848736225869854) (lf 9224281855247157641254) (lf 1315075283132653602)) (node (lf 1564861) (lf 8043600157037493141532) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 9372081008709192351820) (lf 729121) (lf 729121))) (node (node (lf 9887797121270329483274) (lf 3440943) (lf 5682236762817187397644) (lf 9887797121270329483274)) (node (lf 8560081976655523119240) (lf 1080963973643788342) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044953874766045382) (lf 9298077834343338311710) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315742795) (lf 10805641224) (lf 7315742795) (lf 7315742795))) (node (node (lf 7674638256168252833928) (lf 3178857) (lf 9224281842053018107918) (lf 7674638256168252833928)) (node (lf 16308936851) (lf 1080983770423492698) (lf 16308936851) (lf 16308936851)) (node (lf 7583965201) (lf 9371873825534146887724) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040562678857908) (lf 1157560353694859278) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404369013426501148682) (lf 837748699420712976) (lf 9002749782979330211866) (lf 10404369013426501148682)) (node (lf 16711622809) (lf 9371846788543219826704) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978123) (lf 9371909859828724056118) (lf 67626206978123) (lf 67626206978123)) (node (lf 1135045111048782010) (lf 141298250580004) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 13355901063) (lf 3326229) (lf 16778535034) (lf 13355901063)) (node (lf 1368103) (lf 783718698635870248) (lf 884804) (lf 1368103)) (node (lf 1597507) (lf 9371864809538799108124) (lf 1597507) (lf 1597507)) (node (lf 9445732885817342951584) (lf 9371909876321398472788) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918828892453707908) (lf 3506497) (lf 6125057699778824273932) (lf 918828892453707908)) (node (lf 90673421238059478307602444) (lf 1080966172667043898) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410416455883) (lf 8043564134837543878696) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523751531) (lf 725164211797442572) (lf 8523751531) (lf 8523751531))) (node (node (lf 47832447049751) (lf 3441009) (lf 1125990074983677972) (lf 47832447049751)) (node (lf 93091568025198314593222676) (lf 1144050653250650147) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262711230484) (lf 8855355985369596788782) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 135805995245751) (lf 10805411860) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 51129237069845) (lf 711652308504789016) (lf 891797395863027738) (lf 51129237069845)) (node (lf 16845856923) (lf 6862945483724127797272) (lf 16845856923) (lf 16845856923)) (node (lf 1126021967331803290) (lf 9298086856935755857978) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606779068) (lf 891803996489564198) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 84122371432581) (lf 3473693) (lf 1157562559697469558) (lf 84122371432581)) (node (lf 1035927981128999046) (lf 981879282806915107) (lf 1126008766681940038) (lf 1035927981128999046)) (node (lf 1468220762757849154) (lf 7895963155152276619294) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15638257863) (lf 9372026973210245202010) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431687) (lf 3408201) (lf 1125976880844734476) (lf 113809185431687)) (node (lf 11879702695) (lf 1135019264605519939) (lf 11879702695) (lf 11879702695)) (node (lf 120960239378634) (lf 7600959370658021179432) (lf 120960239378634) (lf 120960239378634)) (node (lf 140753663492272) (lf 1157552656979132428) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 6125012669280108625942) (lf 7895918115861830975622)) (node (lf 12416639127) (lf 7600761199080276983824) (lf 12416639127) (lf 12416639127)) (node (lf 119311441649815) (lf 9371909855430677545006) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554793) (lf 1044923634303172630) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 34636696870927) (lf 783712101566103580) (lf 91270471270436) (lf 34636696870927)) (node (lf 12685058221) (lf 9371846792941266337816) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 9298077857433082495048) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 141300532297796) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006739467) (lf 3260711) (lf 9076536749378697986056) (lf 1006739467)) (node (lf 97318121824421) (lf 1080959575597105187) (lf 137455329034356) (lf 97318121824421)) (node (lf 48933166964805) (lf 9371765731446508404766) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608430249) (lf 725156514947497992) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898509) (lf 3440987) (lf 90169483231246) (lf 44531361898509)) (node (lf 7583703057) (lf 1117009263874179107) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 9371909852132142661672) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407238955171892) (lf 1157516373229092878) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 972865490711134344) (lf 3383707) (lf 1044917583901917206) (lf 972865490711134344)) (node (lf 8120639543) (lf 8043555114444149587984) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 9372026952319524274228) (lf 8120901717) (lf 8120901717)) (node (lf 68727732002875) (lf 1157536165243994138) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 8191210140627843104910) (lf 1144000075715338268) (lf 134151425392676) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 8855148809891132719132) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 9372081006510169096264) (lf 14967070927) (lf 14967070927)) (node (lf 3293443) (lf 13288874054) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 9463472261) (lf 3260687) (lf 15570108449) (lf 9463472261)) (node (lf 95119098552453) (lf 963857187447791646) (lf 135251071254566) (lf 95119098552453)) (node (lf 2105535) (lf 7822257242551085383708) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 9150548944137946316878) (lf 1827025) (lf 1827025))) (node (node (lf 112709673787525) (lf 3424565) (lf 8559928838321111941132) (lf 112709673787525)) (node (lf 12550791341) (lf 1144014369366392867) (lf 12550791341) (lf 12550791341)) (node (lf 8560262142083443769480) (lf 8043744273325080887326) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930667) (lf 88519813726216) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 29139004497941) (lf 3178861) (lf 135249460641806) (lf 29139004497941)) (node (lf 16308986003) (lf 1135026961187029059) (lf 16308986003) (lf 16308986003)) (node (lf 14027448465) (lf 7600869301964008489006) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 88521021014036) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102814874558611) (lf 927820693310562320) (lf 91269800181786) (lf 102814874558611)) (node (lf 1548475) (lf 9372026932528314974224) (lf 1548475) (lf 1548475)) (node (lf 12765696389844770185290) (lf 9298239977124063477814) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 68727732019293) (lf 11007172644) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 22541666230281) (lf 3408153) (lf 1157560359734657128) (lf 22541666230281)) (node (lf 1324087979945549858) (lf 954855485616750627) (lf 1108013059601662020) (lf 1324087979945549858)) (node (lf 1630403) (lf 9371909845535072895004) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 8855419057754612645974) (lf 1892581) (lf 1892581))) (node (node (lf 25839664226315) (lf 3195205) (lf 9002758782482003574796) (lf 25839664226315)) (node (lf 11611185293) (lf 1144016568389681187) (lf 11611185293) (lf 11611185293)) (node (lf 119860593516738) (lf 9371729708147047514152) (lf 119860593516738) (lf 119860593516738)) (node (lf 8523472943) (lf 747674506507853836) (lf 8523472943) (lf 8523472943))) (node (node (lf 1252047979033116695) (lf 3178869) (lf 91266713174036) (lf 1252047979033116695)) (node (lf 16443220149) (lf 1144052856904466556) (lf 16443220149) (lf 16443220149)) (node (lf 134155184308437) (lf 7822347324439237607470) (lf 134155184308437) (lf 134155184308437)) (node (lf 135805189939383) (lf 725164212468531222) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736280084) (lf 900803493189935128) (lf 111061009776666) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 8043537104443686584344) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 9150548933142830039098) (lf 8389369947) (lf 8389369947)) (node (lf 69827243728959) (lf 17248337958) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 110511187370117) (lf 3440927) (lf 78074452492296) (lf 110511187370117)) (node (lf 22542605918217) (lf 1135001672419213347) (lf 134153975529546) (lf 22542605918217)) (node (lf 127008023060679) (lf 6862972508620426952734) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 9372063014101892137072) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911367) (lf 3162443) (lf 5682272792713718054926) (lf 96217938911367)) (node (lf 12819226767) (lf 954876376337989667) (lf 12819226767) (lf 12819226767)) (node (lf 120960038027404) (lf 8855337967672552390696) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846332147) (lf 1107974028415385612) (lf 16846332147) (lf 16846332147))) (node (node (lf 7896026205551422750854) (lf 3187075) (lf 9002704744784033169430) (lf 7896026205551422750854)) (node (lf 12819292311) (lf 6641539514444890226704) (lf 12819292311) (lf 12819292311)) (node (lf 1108007568621101254) (lf 9372062977818008420398) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905641238713) (lf 1098966829831716886) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52228882882575) (lf 918820090991108124) (lf 9224119724561060380708) (lf 52228882882575)) (node (lf 16980091053) (lf 9298239960631389061144) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 9371873840927309676616) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 1318980) (lf 1056881) (lf 1056881)))) (node (node (node (lf 5033287691) (lf 3408169) (lf 891787497708224520) (lf 5033287691)) (node (lf 97318121824393) (lf 1135002771931029550) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 7822257243650597011486) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 88519813005320) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907356971112272592904) (lf 3408225) (lf 9224110705267177717774) (lf 82209907356971112272592904)) (node (lf 16174686383) (lf 981902372551442467) (lf 16174686383) (lf 16174686383)) (node (lf 936862535504150670) (lf 9150666016837537234984) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104933028053) (lf 1157533965415399438) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269787) (lf 107212987195422) (lf 108861718052886) (lf 1269787)) (node (lf 3825541145) (lf 7896026197850478526480) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 8855337975369133785142) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 1157552657918656538) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270365) (lf 783713199668355102) (lf 1107975676206350372) (lf 270365)) (node (lf 12819292335) (lf 6862945485923151052828) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 9298086866831360507980) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 108862456561734) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 9597689991) (lf 3408145) (lf 884769) (lf 9597689991)) (node (lf 125905424130181) (lf 1080950779503992862) (lf 909835981346619460) (lf 125905424130181)) (node (lf 2105533) (lf 9150422815860589019164) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 9150566958536455831630) (lf 1810641) (lf 1810641))) (node (node (lf 95118293049477) (lf 3473719) (lf 1044912086343385100) (lf 95118293049477)) (node (lf 1523884) (lf 927843783054671907) (lf 1523884) (lf 1523884)) (node (lf 58829174317131) (lf 9298140884738121613342) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930637) (lf 1107974028146950152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1243022086335823893) (lf 3162479) (lf 747680004065902612) (lf 1243022086335823893)) (node (lf 133053390684306) (lf 1117024657037197379) (lf 133053390684306) (lf 133053390684306)) (node (lf 16174948553) (lf 9297996778346138517550) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537855774774) (lf 141298384551956) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 837756402579759250) (lf 1080943082922860560) (lf 9224119719063502241818) (lf 837756402579759250)) (node (lf 1564859) (lf 6862891440528599253016) (lf 1564859) (lf 1564859)) (node (lf 138003676356811) (lf 8043681238323460374586) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658288700) (lf 1157552658589745188) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1188972293469110281) (lf 3522841) (lf 135250735710316) (lf 1188972293469110281)) (node (lf 127005338443943) (lf 1116985074618228776) (lf 111063962566726) (lf 127005338443943)) (node (lf 1459208065542299714) (lf 9371927859933582409756) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1892547) (lf 9150666042126304673878) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 3342661) (lf 9395798028) (lf 25840603750411)) (node (lf 846773498580074636) (lf 1080973869248479299) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59929625469003) (lf 7896026211044618059816) (lf 59929625469003) (lf 59929625469003)) (node (lf 1648386740366983214) (lf 141296639967244) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 100615985504407) (lf 3211639) (lf 13288128532) (lf 100615985504407)) (node (lf 1499191) (lf 7379382255796850196496) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9150512897748741242926) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 747686058896179222) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 846764701413228684) (lf 954846689523687448) (lf 134150754304026) (lf 846764701413228684)) (node (lf 8389107765) (lf 7379508360984463310872) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 9150566947541339553850) (lf 6241820701) (lf 6241820701)) (node (lf 8523800639) (lf 141298385125414) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 110512261177481) (lf 3195173) (lf 82472499068936) (lf 110512261177481)) (node (lf 26940786647049) (lf 900815587818102830) (lf 15570141288) (lf 26940786647049)) (node (lf 127007486173319) (lf 7379508364282998194206) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642281) (lf 88519813898248) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 783713206245908614) (lf 3342667) (lf 6125012664882062114830) (lf 783713206245908614)) (node (lf 3288719401) (lf 1080977167783411747) (lf 3288719401) (lf 3288719401)) (node (lf 5302214727) (lf 9298077839840896450600) (lf 5302214727) (lf 5302214727)) (node (lf 2056435) (lf 141296773791758) (lf 2056435) (lf 2056435))) (node (node (lf 31337759285257) (lf 3309947) (lf 738672809508896790) (lf 31337759285257)) (node (lf 16577388695) (lf 7895918111459421437968) (lf 16577388695) (lf 16577388695)) (node (lf 9076798002144061472918) (lf 7822320306140008218676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 1157562553255018518) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550798358) (lf 963856087936163868) (lf 90167201792036) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 6346391615862070296604) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 9298122893429356281928) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 141302814277700) (lf 2105585) (lf 2105585)))) (node (node (node (lf 42333143932939) (lf 3522857) (lf 1125974681821151240) (lf 42333143932939)) (node (lf 97318121808009) (lf 954862082686615587) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877768) (lf 9150422816960100646942) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063176) (lf 725164211529007112) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 79724190736521) (lf 3514795) (lf 909805195021025294) (lf 79724190736521)) (node (lf 11879653521) (lf 1117010363385823267) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 9372080988917983051816) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461525) (lf 17248141326) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 50029725442059) (lf 702640709056036880) (lf 134150485868566) (lf 50029725442059)) (node (lf 12416639145) (lf 8043618164838932889616) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 9371864823832450269238) (lf 14564384921) (lf 14564384921)) (node (lf 13946306040904549089338) (lf 1157559254988521498) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1319069) (lf 837756396002107422) (lf 891803990382641190) (lf 1319069)) (node (lf 17114325167) (lf 7379472334386467536924) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 9298122895628379537484) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 1107994370789785670) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1106053) (lf 3326217) (lf 17248632906) (lf 1106053)) (node (lf 1351717) (lf 918821190502998046) (lf 108862791794726) (lf 1351717)) (node (lf 499769) (lf 8043591149838238384156) (lf 499769) (lf 499769)) (node (lf 761937) (lf 9372026965513663807564) (lf 761937) (lf 761937))) (node (node (lf 42334217805837) (lf 3522861) (lf 134149546344456) (lf 42334217805837)) (node (lf 128105521160329) (lf 954863182198259747) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 8043681222930297585694) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052578913616040) (lf 891801246032773128) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7674566190327676371080) (lf 3260771) (lf 111060204470286) (lf 7674566190327676371080)) (node (lf 16308953269) (lf 1144031961552699459) (lf 16308953269) (lf 16308953269)) (node (lf 5436448785) (lf 9150503889449974857772) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040563618382004) (lf 1098966829294845966) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10404224882845128286218) (lf 783705503086960656) (lf 7305649328194964455450) (lf 10404224882845128286218)) (node (lf 16711622837) (lf 8043681215233716191248) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 9371900852629469298742) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663513306) (lf 747687708901818404) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 17248977012) (lf 11208351879)) (node (lf 1026915284316102788) (lf 1134993975838007326) (lf 111057922768964) (lf 1026915284316102788)) (node (lf 2105521) (lf 8043681221830785957916) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 9372026966613175435342) (lf 1777825) (lf 1777825))) (node (node (lf 918820095555379332) (lf 3408193) (lf 7305604284502109274124) (lf 918820095555379332)) (node (lf 11068316686594672459788) (lf 981886979388497978) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 99740291179273090748661770) (lf 7379481348182792060968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314407980) (lf 141296639574028) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 30238650343447) (lf 3309935) (lf 747687700647411732) (lf 30238650343447)) (node (lf 64324987297813) (lf 1144046255204073539) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 9371846805035894243374) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775440055) (lf 2105364) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1286173) (lf 1143993478645571600) (lf 1107970178647883802) (lf 1286173)) (node (lf 1532059) (lf 7379409281792660979736) (lf 1532059) (lf 1532059)) (node (lf 1126021967399051418) (lf 9371864826031473524794) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1153060609606975708) (lf 1157562554194542628) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 110510650499207) (lf 3375389) (lf 1157560360539963508) (lf 110510650499207)) (node (lf 819750800968704134) (lf 918828887084204067) (lf 135253218738246) (lf 819750800968704134)) (node (lf 12027664488512367419458) (lf 6862945487022662680606) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16443547813) (lf 9372081014206750490710) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105864873598986) (lf 3293511) (lf 134149814779916) (lf 9961593105864873598986)) (node (lf 3154436111) (lf 981896874993221667) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939109294114947084) (lf 8043618178033072422952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194609) (lf 10805673996) (lf 7584194609) (lf 7584194609))) (node (node (lf 100615985488007) (lf 3408249) (lf 16509747220) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 6641530507245635469328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856315822150) (lf 9371900848231422787630) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955258445950812216) (lf 1157536164975558678) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 17044242358287) (lf 711654505380560924) (lf 1107970178648211482) (lf 17044242358287)) (node (lf 12685107373) (lf 7527172385566955733016) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 9372026955618059157562) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099733975230) (lf 1125991177113255974) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7379454317793297612932) (lf 3162407) (lf 9002704737087451774984) (lf 7379454317793297612932)) (node (lf 89464347790445215167578120) (lf 963865983540813870) (lf 16509747308) (lf 89464347790445215167578120)) (node (lf 8486466157489704943750) (lf 7896026205547059920926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621357445551554600) (lf 141302814277665) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1187857) (lf 3359063) (lf 8559982882616152113166) (lf 1187857)) (node (lf 7583703085) (lf 1144027563506122819) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300615) (lf 8855392010868080934952) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 738678859104550926) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094462601) (lf 3506557) (lf 9224119716864478986262) (lf 101715094462601)) (node (lf 3825655861) (lf 7895963147455695224848) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 8855419039062914973748) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 141297579491354) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7010483411371519295630) (lf 1116978477548462108) (lf 909817291930681380) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 7822131141761518780444) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 9298239987019668127816) (lf 6375989279) (lf 6375989279)) (node (lf 3227907) (lf 137449758998596) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1157559258209747018) (lf 1597575)) (node (lf 1315079681179164706) (lf 954849988058570782) (lf 127554489745446) (lf 1315079681179164706)) (node (lf 1564857) (lf 9371765730346996776988) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 8855392031758801862734) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9887797121271134789642) (lf 3457327) (lf 639588117464072204) (lf 9887797121271134789642)) (node (lf 8560118005452542083208) (lf 1116992771199516707) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 972891882211819656) (lf 9371864810638310735902) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1007723) (lf 17248092168) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 3211625) (lf 127552879132686) (lf 10403111059)) (node (lf 12550856851) (lf 1117012562409111587) (lf 12550856851) (lf 12550856851)) (node (lf 14027448525) (lf 9372026947921477763116) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 1125988427059118094) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769747) (lf 837748700024881168) (lf 9076536759274302636058) (lf 87421711769747)) (node (lf 1531963) (lf 9298077826646756917264) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 8855419040162426601526) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144052310303523002) (lf 891802896977936420) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 13356032135) (lf 3211543) (lf 17249026170) (lf 13356032135)) (node (lf 30239724216359) (lf 837761893560287267) (lf 16375513156) (lf 30239724216359)) (node (lf 565315) (lf 9371873816738053865500) (lf 565315) (lf 565315)) (node (lf 876611) (lf 9298239993616737894484) (lf 876611) (lf 876611))) (node (node (lf 7527046286980976582788) (lf 3522881) (lf 90169349013516) (lf 7527046286980976582788)) (node (lf 11879686309) (lf 1116994970222805027) (lf 11879686309) (lf 11879686309)) (node (lf 981897982156300482) (lf 8855220874082240544808) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8523751503) (lf 1157509776025010188) (lf 8523751503) (lf 8523751503))) (node (node (lf 1252030385236410391) (lf 3457393) (lf 891803990382395412) (lf 1252030385236410391)) (node (lf 12416622757) (lf 1144050653250650179) (lf 12416622757) (lf 12416622757)) (node (lf 102762974726248130400518164) (lf 9150503890549486485550) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310323415) (lf 17247862804) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 33537051025421) (lf 756688304778575896) (lf 9002902905366661087258) (lf 33537051025421)) (node (lf 1548349) (lf 7379454317788934766616) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 9371873833230728282170) (lf 1810525) (lf 1810525)) (node (lf 1153060609204125884) (lf 1157533967026012198) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 92918464454789) (lf 3490077) (lf 5682227753418909384712) (lf 92918464454789)) (node (lf 1035927981531652230) (lf 981879282807103532) (lf 9224471024023693590598) (lf 1035927981531652230)) (node (lf 118211393167559) (lf 8043537107742221467678) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 9372063002007264231514) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 3457353) (lf 738668406630416398) (lf 96217938927759)) (node (lf 11879702671) (lf 1144026463994478627) (lf 11879702671) (lf 11879702671)) (node (lf 990906280989769868) (lf 7822320299542938452008) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140753663295664) (lf 141296640294924) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7896026205551489900690) (lf 3506553) (lf 693636810550755350) (lf 7896026205551489900690)) (node (lf 16577405111) (lf 8043483056850111528976) (lf 16577405111) (lf 16577405111)) (node (lf 135804653068487) (lf 9150666020136072118318) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554777) (lf 1157552657650221078) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 52228882915343) (lf 837755296490479644) (lf 747687705345048612) (lf 52228882915343)) (node (lf 12685058205) (lf 9371864807339775852568) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 9371864833728054919240) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 111061479538756) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1812045835) (lf 3309863) (lf 9224110701968642834440) (lf 1812045835)) (node (lf 101716168335525) (lf 1080959575597277230) (lf 137455463252086) (lf 101716168335525)) (node (lf 57729259987013) (lf 7379535385880762466334) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 1157502079175065608) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 26939175854089) (lf 3539291) (lf 738668411462385678) (lf 26939175854089)) (node (lf 11879702701) (lf 1135023662652096547) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 8855419032465845207080) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905641320629) (lf 88520216051726) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 972878685320454294) (lf 3506559) (lf 82470620397590) (lf 972878685320454294)) (node (lf 3825639465) (lf 7379481334988652527632) (lf 3825639465) (lf 3825639465)) (node (lf 5973385241) (lf 9372080995515052818484) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 10805788698) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8191210140627843072142) (lf 756691601501478942) (lf 135250937036836) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 9150296715071022415900) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 7822347340931912024140) (lf 17114587355) (lf 17114587355)) (node (lf 3318163) (lf 17248600134) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 11074084997) (lf 3293455) (lf 15570575464) (lf 11074084997)) (node (lf 125905692598437) (lf 981871586225446942) (lf 137450094542886) (lf 125905692598437)) (node (lf 1548473) (lf 7896044218846057807900) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 9298122896727891165262) (lf 2105567) (lf 2105567))) (node (node (lf 95118293082253) (lf 3359031) (lf 639588120148426764) (lf 95118293082253)) (node (lf 12483674284) (lf 1144014369366499382) (lf 12483674284) (lf 12483674284)) (node (lf 1044953874766045320) (lf 8855401012569777553438) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 68726792478797) (lf 141296371859464) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46731190542357) (lf 3195245) (lf 137448483930126) (lf 46731190542357)) (node (lf 102266796671122) (lf 1144034160575987747) (lf 102266796671122) (lf 102266796671122)) (node (lf 14027432137) (lf 7896026214343152943150) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 90170758299668) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407060603027) (lf 954842291477176336) (lf 747682207786909722) (lf 120407060603027)) (node (lf 16845873339) (lf 9372080975723843518480) (lf 16845873339) (lf 16845873339)) (node (lf 12765696389844770185242) (lf 9372026953419035902006) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 68727732019261) (lf 11006910500) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 40133852274697) (lf 3424537) (lf 1126027460996972648) (lf 40133852274697)) (node (lf 1324087980348203042) (lf 981877083783626787) (lf 1126027458379579460) (lf 1324087980348203042)) (node (lf 1663171) (lf 8855419025868775440412) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9150566962934502342742) (lf 1990885) (lf 1990885))) (node (node (lf 25840603766799) (lf 3227973) (lf 9224119711366920847372) (lf 25840603766799)) (node (lf 12684992653) (lf 954873077803057187) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 7379508369780556333096) (lf 1679437) (lf 1679437)) (node (lf 1648386740367212622) (lf 747686058225090572) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 87421443301523) (lf 3228021) (lf 1107976775717404692) (lf 87421443301523)) (node (lf 16443154597) (lf 5756068777307456864272) (lf 16443154597) (lf 16443154597)) (node (lf 16376332501) (lf 7896134300734210031662) (lf 16376332501) (lf 16376332501)) (node (lf 9372063017957968363734) (lf 738678859641421846) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 85837127663781805736280076) (lf 900803493190197272) (lf 9224281848650087874586) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 8855193843688383250456) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 9298122885732774887482) (lf 6241869853) (lf 6241869853)) (node (lf 8523833439) (lf 1044926383820439590) (lf 8523833439) (lf 8523833439)))) (node (node (node (lf 110512261111941) (lf 3490079) (lf 8559928836122088685576) (lf 110512261111941)) (node (lf 57727112241189) (lf 1135001672419401772) (lf 135253487173706) (lf 57727112241189)) (node (lf 118210990497927) (lf 7379481342685233922078) (lf 118210990497927) (lf 118210990497927)) (node (lf 1108013067185733798) (lf 9372081028500401651824) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 113810124955783) (lf 3195211) (lf 6051207674188580175886) (lf 113810124955783)) (node (lf 855780697969049742) (lf 963883575726948387) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120960239378572) (lf 9298059825442386935848) (lf 120960239378572) (lf 120960239378572)) (node (lf 2007283) (lf 1125988426924900364) (lf 2007283) (lf 2007283))) (node (node (lf 1253401) (lf 3219847) (lf 6125057705276382412822) (lf 1253401)) (node (lf 16577454263) (lf 6862900443329807499280) (lf 16577454263) (lf 16577454263)) (node (lf 999917878962077846) (lf 9372080992216517935150) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 136905641107641) (lf 1157559254720086038) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 52231030431767) (lf 927827290380066844) (lf 891802890871013412) (lf 52231030431767)) (node (lf 16980091037) (lf 9372026936926361485336) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 8043744296414825070664) (lf 16980353181) (lf 16980353181)) (node (lf 2105599) (lf 1056836) (lf 2105599) (lf 2105599)))) (node (node (node (lf 5033385995) (lf 3424553) (lf 909801896486141960) (lf 5033385995)) (node (lf 101716168335497) (lf 1144009971319816227) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 7896044219945569435678) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 141296371138568) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849072140) (lf 3440993) (lf 91268994875406) (lf 82209907429036952849072140)) (node (lf 11879686313) (lf 981902372551442499) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728590) (lf 9298239969427482083368) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104933028021) (lf 909815644944941070) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 17044376608779) (lf 119859854393379) (lf 111060741341206) (lf 17044376608779)) (node (lf 8120639529) (lf 9150404794865009737744) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 9150485880549023481910) (lf 14564384981) (lf 14564384981)) (node (lf 67627146502203) (lf 88521021685786) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 270361) (lf 783713201077731358) (lf 1125990074984267812) (lf 270361)) (node (lf 12819292319) (lf 7379454319987958022172) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 8855392030659290234956) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 141300532609094) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 10134560903) (lf 3440913) (lf 1319020) (lf 10134560903)) (node (lf 99517413499013) (lf 1080950779504255006) (lf 13288128580) (lf 99517413499013)) (node (lf 1515697) (lf 9297996768450533867548) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 9298140911126400680014) (lf 2105565) (lf 2105565))) (node (node (lf 112710479093893) (lf 3359035) (lf 82472767504396) (lf 112710479093893)) (node (lf 1523886) (lf 927843783054745658) (lf 1523886) (lf 1523886)) (node (lf 43435877294091) (lf 9371927861033094037534) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727060930605) (lf 1157560353292206088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1243039678521868309) (lf 3211631) (lf 10066509844) (lf 1243039678521868309)) (node (lf 133053390700690) (lf 1135039055815114787) (lf 133053390700690) (lf 133053390700690)) (node (lf 14027399313) (lf 9371783754641110941742) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672243) (lf 10805084180) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 981871590655615122) (lf 1116971880478695440) (lf 891797393312874522) (lf 981871590655615122)) (node (lf 12819325083) (lf 7379400274593406222360) (lf 12819325083) (lf 12819325083)) (node (lf 122610245001371) (lf 8855337977568157040698) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792889672121417788) (lf 141298250907684) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1188989885655154697) (lf 3195163) (lf 141303753916524) (lf 1188989885655154697)) (node (lf 127005875314855) (lf 1134999473395925027) (lf 909835983628353606) (lf 127005875314855)) (node (lf 1459212463588810818) (lf 9298239962830412316700) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1990851) (lf 9298239994716249522262) (lf 1990851) (lf 1990851))) (node (node (lf 43433863667727) (lf 3162439) (lf 108861046964236) (lf 43433863667727)) (node (lf 1433647) (lf 1117002666804314179) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 8855256902879259574312) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648386739964330030) (lf 891801246301208588) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 118208171548823) (lf 3252619) (lf 13556596756) (lf 118208171548823)) (node (lf 34638307581975) (lf 7895891089861657165840) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 9298086850338686091310) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372063017957162926262) (lf 1157516373765963798) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 990895282853224602) (lf 981868287690563608) (lf 135250265948186) (lf 990895282853224602)) (node (lf 4094009373) (lf 7379517368183718068248) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 9298140900131284402234) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634616894) (lf 1098969579348983846) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110512261243017) (lf 3227941) (lf 8559964864919107715080) (lf 110512261243017)) (node (lf 57727649128485) (lf 918829986595848227) (lf 134155988795496) (lf 57727649128485)) (node (lf 8486466157489772093634) (lf 7822230222052832739358) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129453998121) (lf 10805583892) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927828394321764486) (lf 3391821) (lf 693632412504244238) (lf 927828394321764486)) (node (lf 3288719377) (lf 1080977167783411779) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 9371864816135868874792) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 725162012908371982) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 3375485) (lf 9002749780780306956310) (lf 48929945329673)) (node (lf 105015642742935) (lf 8043492064049366286352) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 8855337974269622157364) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445854497302006923448) (lf 738678859909857306) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86441664369572614550798350) (lf 981870486713819164) (lf 108862657576996) (lf 86441664369572614550798350)) (node (lf 8523341883) (lf 6641539521041959993372) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 9371909869724328706120) (lf 6376087583) (lf 6376087583)) (node (lf 3162371) (lf 17247862852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 42334217674763) (lf 3375405) (lf 108860778528776) (lf 42334217674763)) (node (lf 128104984289445) (lf 981883680853491747) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485861384) (lf 9297996769550045495326) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052579048063144) (lf 738678858701897736) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 97316511015053) (lf 3539297) (lf 9530015758) (lf 97316511015053)) (node (lf 16174686377) (lf 1117010363385823299) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 9371765739143089799212) (lf 7583965263) (lf 7583965263)) (node (lf 139104664461493) (lf 1044923633766301710) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 50031738724379) (lf 702640711203520528) (lf 135249997512726) (lf 50031738724379)) (node (lf 12416639129) (lf 7527172381168909221904) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 7896134305132256542774) (lf 14564368585) (lf 14564368585)) (node (lf 139105067229371) (lf 1107974029354909722) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1319065) (lf 837756396606275614) (lf 11140628518) (lf 1319065)) (node (lf 17114325151) (lf 8043555121041219354652) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 8855419052257054507084) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 1157560357452955718) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p42443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ede3eb87db1b321894214842306f24ef49d253b18fae1f6c6cc8d870ada1f646cd86e10fba365c9db869d1afa1a7c67f87cd084e10743a589490fee207c9dd8e9327463a6c5bc864305da1c3438193b10c760af4109867ea7771f5c3ed8d991b0e15b43ec8d9b0dc21f343a589490fee207c3ee8d97276e1a746be869f19fe18a430f93b509ae4ec603c809b16f207e49d853b78fae1f6c6cc87dd1b2e1f646cd87cd1d2e40c424493b5276e24b43fb8949277a4eec6c386e10ada1d2a9ddc7d70fb6366474b93bd206212247ef8ff708d22a5c29193bb0ace112c21f93bfa55e22fa9dec37706f2330c02f8bc0a7773a5c81884890fae1f746cb93b5276e24b43fb89490fb636643e686250c3e1d2c9dcc6df0a754ede3eb87dd1b2e1f34314861f0c2e1b2428284ff0a1a35f46c28b7909ae03f427c53b585d60bb4661805d16f14ece3128429084605ca9d8c50d01f54ebe2c99006a75b0f0c2e1874b0f424eae4a393a992c625829d3d3a316f200d49d2c17317814e8e3148429084e026c086452d8a5a4d244a353a190c64e7e47888baa73b35649cdc213067520f63fe883ca733015c0094f339e661d147955397887a22ce31988b3272b255448053938c4a10a4211816f003e05ca9c8c61f085210740e1538f874e0c5a9c6c6dd0756044c18f538b886601d4253538984ae33e29c3c647257f1b5c95f53858c52189400a8496a707219c400c95510014e0696c8236a6ff02440e152f590e24bd4225537d805a119a9bdc32704214de63eb85f90c594dde17b82130511119e21a8466a6eb185c27c5373882a185c0f64195832a004a9b8c1fd037d4dbe30787bf12d623ca9b6c3cf03fa065c0df536b83fa0f241f6842aa6bb0fd411c935ca6d31b5432046d18fba14743684ebd9d763af421553678c2e186421553658fba1b4278ccf191e2e10aa9b1c8a70815320e36186ba98af320c05d80b918ad320e64180b71a414d861098292a64b1cec99287390c7e004c22b8556a6bf1b4c39c473f886a114c009473b8e7618ec39f535d86c64d6e36d831ca6b318fc00953578db21cda9aac7fd11fd4d4e3fb8948a6a3183c424896311e94d3e20582a7114e4d364b18880a6830f649a0534b83fa175405181c0a693258c47148fb8ff623ec307496b92da25aa9a3c4ad0b4920be4ab882ea6830ec41b3840b26820ca29a2c96311254d0e148802f09294d064498963114d4cfe2c2875e908324fc420533d9f1a3e2c215533b8c36125a99cc3a106a61b7418f4eb38cf61d82758ceb31d6210aa99bc1ff26521894215484b83720cb442588959296225299ac6d90c814cce3278640a6630f3417b842a82d707fc0b541e783f6079a78ecf1b1e3a10aa997c5d30f5d4cb60fd81ff17454cae0ff858702e14ca60ff8170a64f07ec1f881e6a64b18f432986510062004a991c3c326254c86063931f90d64c7649f8812a6370afc98a5319886e12d298bc96d113d4c561d4829e88bf10d422f53138fa2170c20581b9114e4c464b18848a61f258c495530d927e2562985c2b501494c263238640a60f1b6c32048e792da239a48ac95512294c1696c8232a607240c3194d3390da20c6492883099971f743ec87d71c561ac47124cc98fba1f643eb8d571aa61a7469947778c3e185c08985a68ee718a430f801f00261db600a84d68ed71f643eb876b0eda1dcc3bb8e508ee31f743ed8ccb198a196c664476b8fb21f5c3b88dc10ed637223b8c7710eca36fa980d2f308914bfe47888c6a5fb007406f52fba58e219a97cc7e710814bc63ee87db25e11fce3f98870a5ef21c422692f58fe6232241fc1c7031a031c41f881192ae2042979c8c711e221ba3f5c7eb0009364e3ee87db0cbe19846c952f18cbe198471e48d9927e2362970c7d90fae4b84977c6dd0f0d4bb603792eb88821f8645987e10fbf1f7c00252e98d1218ca970c7d90fae4b8497448658fe62192974d2dd0c3e185c2d292e7886e4b9636e8640a5c71f643eb92e18c6e4b5296fc7d90fae1b7496a52dd8fb21f5c31d92d4a53b01bc94e52a1800a4a84108482792aa209a96bc20525ad4b6e16b829ea5b318cc434895712054b5e1638236a5ab0ea43c452d18d224b42969c25704694b46344900ca59f046479852cd8c6a1f743ed86290c4a19342478686a597189430f853aa59306a40914907920e18ca963c95510b520264aa8808a58b10cc34692b6a5874a0c46c47e7927e1f9a960c0fd003a03826aac7171aa938a638a8e28a57f1f6c3ec83370e094af695984aaa57723c446d52b99f42095c8194cf58fba1f6c3eb8cfb19ea1ac465852b7895223643f492b58fce0012959d28d11b14ac694788d691ab2354957c95511654ab62198632a5571f743ec86a10d46354294ad29510d14aa631989090fdb1fbc3f68004a54f0444952c02500254a8e00292a190b625543ef529f80ee0a9425f929d8352023a94dc01d00254a661028632a52f113446092958fca1f8e3f18004a52718cc226929192064a3e4ab88c0a51b1fa4945c9050c6534563ed87d91a2a34f43718d3ea51338843588e1aa50f1cdc942c35d0aad4a0e49f8904a503255c434527f886210cc7f5527d80ee1374255527b840a08da93cc7db0fb21f5c39d8737060618d438252778ca61ce293ac427084649ce11c828aa4e318a4312844f0919) (q (ReplayFast.packedGroup 6 0x107443a865b0cba373c66f93a717224ed40fc8cc90426358c1de81c3185a4ef40b98bcf022a1b0c79753bd86e600cc02f8bcf0aea04540b2832d268a20d29a1c6290c4a109c211804b26854eee017829099931f5c3ed8e0b0fba381c43a865b1b9e197466f93a717221f64706861f08521074685869f1d9e020466453b58fae1f6c70587dd1c0e21d432d8dcf0cba337c9d38b910fb2383430f8429083a1b8c6b182130432342c0578cc8a74f18a4214842700ba043243ac7d70c3e10a420e8875276a33260e18c2c90eb33243eb87db1c161f6470686250c3e21d4970c6e10a6a37e26cbc3ad25c121d69d387dd0fb61f5c7058cdf06ee1a1c9db820710e933269d393b70fae081c3ed8e0b0fba187c214841d0dbe070c61693b519be1a1c1bb88758fae1f64706841d0c3e10a40e18c2d0786170c0fa862508464eec5c888750066365a43ac7dd0fae381c28682eb0fb238343e68427082a09ac43a88770fea1fdc4b0881f11521e8407c840b01620b2416b8cc8a7771f743eb8e0705d61f6c70587cd0c5210a4213810d0066016c1358bcf10f215d43fc894d0e954ed63eb93b51ac64e9c3ec8e0d0fba381c3148429084e084c10c82851a1604340578b90a76f19143ee87db0c9e09cc33f53b5a70e1f5c3ec8e0d0fb6382c1b983bd0dc6081c3e6832b11261fd44a3874b0ada4b2c6fc53a78fae1f647069031270e40cc3c992df20714e964598440a73b240431952c38c664b0c2534d999722365e01a8d789b231f6c3eb8e0b0fb23834211841d0dbe1b8c6c3c33b1ac535f64248963106935e60b98bce99ff108c20e833a981f005415e40af834e0a8434f8081015e3b3a5e0c7dd0fb640cc7d082850d0f1a1c31a868496f3044c1d3831e919f3a24742846f1d251c3649888ce8e0f1c3431b87069533109c211828b052224ae00b929a91bf081c19d41d78fba1f6c11082130d0d01260eb92cb0091150e142822683af1f5c3ee8d970fb636640eb8d790cb615c428487d91b362a643e686250c3e10a421186df11be190c33e863b0e0a150c67f82e70d3e0f04364892b125a1fd43fb896112921e843a585c30b6a16fc1bc8c0f1b2235f45e0936d2775150e46f86430fb61f643ee81d70cfa18ec382864f0d0e1b7c3eb8a99084e108c20e9377042600cc15e80150a8635645e0454380f21f5c3ee8d970fb636640eb8d790cb615c428487cd06f21d2c4a487f70a8607dc40f8c0f012e2de417680fa8a8701e43eb87dd1b2e1f6c6cc81d71af2196c2b887d91b361f349d685430d3a2de404d8d7c9ab31894214842302de4e4c661c1110025237e3eb87dd1b2e1f646cd87db1b32075c6bc865b20621a746be869f19fe1b7c2b88a990c4a10a421188df00f2026c0518b79181e150c1bc8bc102e605bc088877291bf1f5c3ee8d970fb636640eb8d790cb63cac3ec8d9b20621a746be869f19fe2a64312861f0852109c211841d057a3b340e18c0f03523dd446f8bc102e605bc087877291bf081c3eb87dd1b2e1f6c6cc81d71af2196c2b887cd06f204543a58d59129a084c3fc8cc310f20bac01d826a80931f643eb8d9b0fb636646c386e10fba365c0eb8d790cb618a430f8423083a4e946be84d700f201249d3903b0d3e33fc04d80a316f2303c46f837706e64e7466140498c3e18a43eb87d91b361f746cb81d71af24e946be84d700f21f6c6cc865b153218942148427084640c434f8cff013602840518b79181e237c1bb837906e6330c5e08d5904260a4c0248013022205ba9d3c7dd0fb61f6432187030c7619f29d2c69d08723f7a0ebc7d70fba365c3ec8d9b03ae35f434e902298db0ad405441d783ae00cc3ee87db0c52189430f8c6d274a125c966867f0c8614ea9d2c7d70fba365c6368cc303ae00cc3ec8d9b0c4a10a421193a50d3e4e9c67f53a58fb21f5c6cd87db1b32361c37087dd1b2e31b4661865d206240ec32193a498db075c01986290c4a31b432c84969b0b043c0094c6d98da361481d90310ce64ec69d193a58fb61f6436b8702a747189430f85329b0b1f5c3ed8d990fb2366c312861f0dbe1b8429d8d8698db075c01987d70fba365c3ec8d9b0c52189430f869f276e33fc9d18b7909ae125c03c80a30cb2303c46f8d8718da4ee42a14c6d83ae00cc3eb87db1b32189421484230aea4e922a1c7d90fae366c1e185c30fba365c28682ed03f21f6c6cc87cd0852150a46fc7d90fae366c1e185c30fba365c28682ed03f21f6c6cc87cd08521b842b685438e96251c4a487f50fee212440f88f7036e03dc3078175039e02c49b98c6c83af18a431293b10cb2125c3eb87dd1b2e1f6c6cc93b10cba330c32c87d91b361f349da93bd00be01745e08b7903ee15d428681d71afa16fc34e93c100f203ec40e881f10421fd43fb87f911be20dc47c84c702c6183c2708d8524e2363439d8543207d4f063eb87dd1b2e1f646cd869d1d9e020c9e041d78fae1f746cb87db1b324ec432e8cc300ba2de402f8bc1277a4ed4314861f03ae135a9e0d391181d075e3eb87dd1b2e14343ed8d990aea07dc3ec8d9b00f203ec40e881f10421fd43fb87f91092220441b88ab11f2058c0eb8c0f014633fc34f83c10551075e09287d90fae366c3e68617085210542e183c30c1e06dc20581d702ea07ac63653b18c4a187c9db853327614eee9d9877302dd) (ReplayFast.packedGroup 6 0x189421384230522125456953c18fba1f5c3128617084610542ae83631c8204ac02453bd8fba1f5c3148429084e116c01184571c4e042c6f48b95006e02e473953b58fae1f7431484270852042c5ca86250a16123c6f453a7a7264b3c08892e126a31f743eb8b2900254c3e4b68896a5c318942148423002a05ca967c429084618940b75291a6a206da7bcc8fd10753c162378fd89d2f3a6c2388fe09d273fcc26e90089a4f349c6a084451a9939a601380129cb70f0c0dc4b9186e61d2a467cb91119e3f3423a8fdc9b0f3f047ab8423082a0d8c823834100912f663ee87d717b2196c6c34bd98fba1f5c5ec8de89c17109c21193609c0f20dc4a588f68ff31fe441048ef8ffa23ba6fcc96d10a1373e3f288c10891369e0b28d7d037124f64ab893c9b33191c3824c6d884e107405382bc9723233c23b8b9090eb1f743ec87d710ea31b472b4d91821a2e526c3c66119f135e6323822899b33f9425c901097b3197466c4bd397b21c545e94d638fb21f5c3ed8e590fba395c3148625092e37b432d80371d25342e38a8e4099bf1f6c3ec87d71cb21c547234c8f8c1e1d2c9a988f698db1a8468848758fba1f5c43a4c2d884e108c20e8415004200ac99b4b9188e23fca569c7dd0fb61a1c3eb8e5517ae33e46f4866100763a4a43ac69d0d46343a048c7d910ea024432187db0c4a187c36b85ff8a661c0a048c5ff0fae1f64706809115a61f6c70586250c3e108c20e833b1ab214d46b18bcf1bf22b3e37192ce925b11049d0820e815f02442ff87dd0fae381c3ec8e0d083a109c15e8d0b125a2e440579391185924b63eb842701222b4c3148429021a042400e80130fae4e4461687dd1c0e1f64706841d084e17fc15e8d0b0d3e3b3c79781a902263de2048c8750bfe1f5c3ec8e0d0fba381c3ed861f0852109c20e8091125a0af4685869f1d9e3a5c0e18c2d01022e4402780510d0d24b604888750cb217fc3ed87d71c161f6470687dd1c0e1f343128429084601e400a8d911d2e396c0b9869f179e342c2ba837901261d2c5c8895105da143407d82ad8ffa2092048c8750cb217fc3ed87d71c161f6470687dd1c0e1f343128429084610740198c8f02e62f3c2ba8379055a2e4404980911a1630b434f8f2f275a045436f8d86855b1f6c3eb8e0b0852108c0198625191e05cc5e783790aea01e443a84270bfe31b466f82890c9e19645678ad10fb238343ee8e0705da143401b8dcf0ce60ab4685809d185a24b46b1884b0dc60454798492d883a17fc3eb8ad308460cec45dc6d70c810ab63e6869f055a1b247ef892d087a1fdc45d89490fde1d2c43186e3041d323e0198423084e17fc3eb8c6d19be0a2400387d91c1a1f7470386290c3e10a420e82bd021a342c5c8869f1d9e02040748c2d1e0a0704169829703220372636c0330fae18a43128429084e108c636810d1b3131b63ed87d71c160ddc128803310ea19642ff87d91c1a1f7470387cd0c4a10a4211841d02e64b345e7867f0aea00d43218b910676024c0488d631a1630b4371869f275921d62ff87db0fae382c3ee8e07084e107443a82bd18da337c32e8c8f270a00540498dcf1d2600e45c84c8f8fb61f5c70587dd1c0e31b466f865d1e5635e42ff8f9d15a6004c6ac8bcf1b4e3d3c6478159003a3a4a6d3c01f00563a4c12a8fb8991f1f5c3ec8e0d0bfe1f6c70587dd1c0e31b466f865d1af22b4c0098e691eea0e9c6d383b71ab22f3c2ba83770f9a185c214841503de323c6c883dd0e960e4498b89449cd317fc3ed87d71c161f747038c6d19be19747ce8617085210540ba92911f720954749801f003a39a2948c7db0fae382c3ee8e0718da337c32e8f750c2e10a420a802b004e39a67a781eb1e02071c6474d7980121f6c3eb8e0b0fba381c6368cdf0cba17fc43a841d084e0af4569861f0c2e10a420a81130222356479581bf1eea3d3c0f58bcf014e05646478e691d2531b62ff8875083a109c15e87d715a61f6c70587dd1c0e185c2148423082a0a4c1458021002a004c6368dcf0cb635e47ba81111ab23d3c0f58063191e39a607e81c71e0135e62ff87d710ea109c21182930516008420e82bd002a2b4c664c113002531b620e84270bfe0af400a87d715a6004c30f842900ba029c08981be90eb17fc3eb87db1c161f6470687dd1c0e109c2118d0b0d3e40c432d865d1b9e337c149805d00ae2e440578c2d01524e422ffc7d70fb6382c3ec8e0d0fba381c43a80190bfe337c32e8c6d1a16089c34f8645206131b615a887492cb4a4431945ff90ea01e410387d70fb6382c3ec8e0d0fba381c3e685ff1b9e15c4284865b055a342c1098d630dc60ef41b9874b128e224e3fa88930655212e3ed87d90c4a187c2998706855b0b9c34f83c1055a1b2498788808bff1f5c2ff805d18da2e422ffc7d70fb6382c3ec8e0d0c4a187c2ff86df25c117fe43a801900f2081c3ed87d71c161f6470686250852108c6368b910bfe30b405685c30786084c6b18373109604546bc484b83ea212a2ffc629084e10a408580b110ea01e410387d70fb238343ee8e070f9a189430f8423083a025c68582e70d3e0f047348e97055a21fc44187ff0ff221444b281731e5e06fc3d08bcf02b205d42ff8f5303b6078c6474c6d81ce21d400c8c6c90eb081c3ed87d71c161f6470687dd1c0e189430f84290846))) (q (ReplayFast.packedGroup 6 0xf743ff8e4d10a2177c0ee48798fb21f5c3ee8e570fb639541558d6d0dc60ef407a80c916521f340ca80131b8e065c72685b50ede1e7235cc1f70b86045472d40cd8fba1f5c9d38bd70bfe328c0948e41024a03343128617103a1562155c7d70fba03d40648b29274e2f5c066881d0026044418282ab0d720122425cf331e6120763ed87d70ca60d6c36d87388ff724c443c47f783ee369a3f7c7db0fae4d7a35cc7d70fb61f7472a86250c2e3d642ac8d0a8bcf252c41b40f58fae1f6c3ee8e55274e2f5c00c80f50dbe0de42ba87cd084e005421185e7052619643a589490fee22a44a287ff112e212c2ff8ca3019a08b435c8049024e0f8c1a140f58fb21f5c3ee8e570fb63954312861f0846107407a45ff81921f5c3ee8b290fd2004c00c93a717ae1f6472b87db1caa189430f8423083a17fc07a47e98c2e10a420a8111022607aa2ffc6d7270e1f6c3ec86250c3e109c21180150bce0a4c32185fe8d7303343eb87db0fba39549d38bd706f207dc3ec8e570f9a0c0c11c8dc71aa60edc1ed840b05be0b6c5ca80931a1d179e00a93a70fba1f6c314862515a64e14247864d0c8619fa280cc410b86045472d8d7d02c10b16454840a84b3187c214841d031e06fa066c0c90fba1f5c594825919861f5c3ee93a717ae03340648b2904b2004c3ec8e570fb6395430f8429083a0aac6b686e3058a3cc408a8113037e3102162d3a7019a1f5c3ee8bd701922ca412c801310960aae3ee87d70c2e10a420a8305022601240f58127194509663eb87dd274e2f5c3ec8e570fb6395431486250c3e109c211841d003200541448ad3270a123c326867f0c8603d629d833b1c622b3c6b640cd884e105415582d7019203d43eb87db0fba39549d38bd706f215d40fb8079084e108c05880cd0066005407e8163172a0184031883709121fdc145881f056a03cc1728d0e819b032407a87dd0fae2ca40668019056a004c12c864d0c8a1904160c30d0455096673d8f3f0fba1f5c21384231e9e0a4412c42ab9e7e1f5c3ed87dd1caa4e9c5eb837903ee01e43ec8e570f9a354c16382c505823b8440e80cd040e0ad468783c1269d096612d8cf881eb1f5c3ed87dd1caa4e9c5eb83790aea07dc3ec8e570f9a189430f85010066058c41d87fb129e03d432c93c90e9503d63eb87db0fba39549d38bd706f215d40fb85010066058c41b87f711ee20d43fa88811092185c20a842901ea07bc6518ee11e8a3cfc21384231e9e096414593891e7509663eb87db0fba39549d38bd70aea07dc03c87d91cae1f3410382b51a1e0f0415382ab05ca096443a8b9519f2024402e80991bd2310423985c3036e073c3074501882a03d421382d70bcd03d679f8f45274e1f743eb8b25113e0afc07a93c3019a006432282b5044e0944119886b0fd2248435c86891ea503d605880c90fae1f6c3ee8e55274e2f5c1bc857503ee01e45938b250066005407e8163172a0184031883704a211a43fb8233103e21bc07a87ef0a02231c224489f8fae1f746a985e7103b02c43eb87db0fba39549d38bd706f215d40fb8079006603f40b18b95106e0b7c3fb881f01e5179e06682b50535033673d8f3f0fba1f5c213842305123cec12a8cf881931f5c3ee93a717ae2ca440e889f0052009406580cd1c4e03247a284dd1e8e0a6c04d84b081931f5c3ee881d274e2f5c44f80c91946033471385e70196354c1f38029003a009c9e18659004a02c43ed8e5506f215d40fb80790fb2395c3e6861f085210749e081270e1e01243a48945128e1ffc3fa88511092077c0ba81bf1882170c0bc8e5b1b8e0454744c3031ad9227e3eb87db0fba39541bc85750f9a18a430b8429084e1054085801f00460084023804503de2f643438ca31e9e3c049e081d3038e1c3c7ba8749128a1ffc44f87d90fae1f7472b83a71b8e0edc1c8481d8fae1f742138415172a4ed47448033003a007c0118021009637a4285881d0cb24ef416b8d52a77b1f5c3ee8617082a10a40f78ca30fb639549d38bd706f215d40fb80790f9a0b7c05b80fb1dc2207c9e087f70e1e25243a4481d8fae1f745ca93b51d12012c6f4850b004200cc21384230516081c3eb87dd274e2f5c0fb80790fb2395c15a8d0f07820b9415380fb1102258c40e4e89a76a1f5c3ee8b95274e2f5c9de93d11bd200dc9e98e731d121f743eb86290c2e13e42728e26a7a700343ee87d716521f6c2138423004a009c54c8e7b05124f04322864b0cf94f463eb87dd274e2f5c5ca93b5277a4f3e3128629091d4f362138415279708ec16b53bd801a001c3ee87d70fb6185c2148427084610540168029005e07bc14882891946193432293bd0cfa390439f81291c4e02e477053b58fae1f745ca800d000e4e9c5eb81f700f233e401a82e927962b4c9e687f7103e03ec07985010162389c39f93b4a79b0ba401a87d70fb61f7472a83790aea07dc3e686290c4a20dc43b894902c604949e684950cb209a43a4822d0e1e4f029e6c00d000e1f743eb86170852105439f80291c4e39cc0f780b919454f2e3eb87dd172a33e417493a717ae00d43ed8e5506f215d40fb80790c4a185c2148415003a007c01181ef19464f2c07d881f0fee20dc0b181290aae39029e5c7d70fba18a430b850109f2389a9e4c6df0dc214ec71853c783ee059407d93c5906e252c40f53c38c52) (q (ReplayFast.packedGroup 6 0x45c2998e3291c7131426b8e0c914f0054009489f86ee0de467e805f17b5225e2ab8e4681930a84056404b8c861f643eb87db1cb2011c31486250c3e14cc719901b0cb619746f68cfd092e017c02e803317b62e5c025805705da011c28687d90fae1f6c72c83790ada2cd4214861f083a032403c93c7022e310c440ccc9037d21e6369864310eb192c320466d8cda1902066c6290c2e13da057c0af0121032606480cd012221d481147f58fb21f5c66f87f51c8d213e47e884e909310bc9cb48358c9a125a3ffc7db0fae2f4a3fec6d30c811fd60958f588fcb0d8c396c1e305ad17fe3618fbc81df03bc61e8c21030a2fca077c0ef190205ec6e040c9a70e0322280cecd1eea06a479542ab8caa0b5a0edc43509da12d20ecc1851f0903d63fe885881df05fc0bc8c9e8193109c20e82bc808f1f743eb861f08521074064804703863102057c8751d9d011e02381250fb21f5c3ee8e570786170c3ed8e550c4a10a421180ef02ea02bc01993a31c6203d40dac56d03ea0de408b81651afa06d2057c7dd0fae02bc9d18e30815f1f5c3ed87dd1caa109c20a841d0846011c092933717ae0de42ba8629085203240868b950fb2395c0fa87cd0c4a1b8408b80af0fea20d44a381650e9600dc32c84971bd1050601b8e8e826f189430b85590aae194423140f18226068a077c047024a03243ee87d90fae185c214841503d6328c0778e4d02f6177c757813717ae049c02480f1022a35b40a08f8506061e2a0a0c7d90fae1f7472b876f0606371a078c7d70fb61f7472a83790aea1f6472b83c30b8607d406487cd0c5210a421381b510921fd441a88f502ca183c01980f11b2103be02381250fae1f743128429084603d43eb87dd082a185c0238125085207ac65187d90c4a187c09481271c82012407785a70ab21cb43c44137808e049496740f582de2f5a077c7d70fba105430b8047024a10a40f58ca30fb2395c3ed8e550f9a189430f857506f204a40938e41009215642d3870f0ec603bc3718e8881df0f0c2e1879d27561d1a076c3a90b4d011e02380c9019b18a430f84d6808f011c06487dd0fae109c20e8091057a343c43a80871d9d011e06486290c3e135c06687f501de03d4312861f277203343fa809112c221243ec87d70fba395c1e185c303ea2ca43e6861f0c2e1e743d0876301da12fc02381b502ea3c8c2d384b281db03249c38ed2808f1f643eb87dd1cae02441e180cd0fea25842e187cd0f421e7434580ed01de005c5938b25165206a404184bf172a011c009863312061f9448f81370962136435b41379eda043c7a340f58122005c4b087d90fae1f7472b83c30b861f6c72a87cd1c621b842b687a101ea238c42485c303ea396c262852e81eb1f743eb8b29022e04da076c0cd0fea258447187d90fae1f7472b83c30b8603243ed8e550f9a18a430f8de90ae203b471886e10f42135c048843910ea3f842978707042603d209cc875012104de6ac8bd681eb03bc00b80c90fba1f5c59487db1caa2f643438f4f1d9a007c0d48d851ee903be3ee87d7019a1fd405780ed1c6102be3eb87dd0c52109c21480c9021a2e5442487d91cae170c0fa861f01de396c04180ae81df1f743eb86250852108c08b817317ad02be26b80ae81db189430f93870a7503363eb87dd03ea03243ed8e550f9a18a4312861f0852109c41a8947019a2f5c2ba837902c605840198117021a38c45ca80371bd2125c29d86df0cb21d2a066c6250852108c0b7894701921f5c3ed87dd1caa1f343148429084e03bc7208567019a2e54086813900b2016c67c868706ee3b347958749035203b2066c7d70fb61f7472a80ef1c8203341bb80f519f103363eb87dd019a35b40778e410fae1f743e689470fb639542b386250852108c20e8173026e005c155833b0dbe1d2a09bc7d70fba2ca46ac40f58852108c312817327261f5c3ed87dd1caa159c47a87d91cae170c0fa8b290f9a017c0298de90a16183c2f18ca3026e004a077c7d70fba229c3ec8e57078607d43ed8e550f9a04fc09d81430282328c024836d07c6102c3eb87dd10a607d406487db1caa18a43128429084e108c0b980ef01ea2e5402c810902721a1c0588f2b1d9a06a40ec40f58fba1f5c59482e919f2014c00940ef8fba1f5c02d805f172a0ba467c40cd914e214c41a87d90fae1f7472b83c303ea03243ed8e550f9a18a4214842706e603345eb80f50c02159c2b88e411bd24b3c09f8143194601241f1840b03c202c40848b9501de1f743eb86250846101417480eb19f2078402f8ca3027e4ca2077c7d70fba1f6c72a80f50ae237a42b38e410c0220d40668bd706e6229c42987d91cae0f0c0fa80c90f9a3aac09f8143194601241f1840b03c20ba40778cf900be39ba09cc05900b62f62076c8f510a61f643eb87dd1cae170c0fa80c90fb639543e686290852109c38a8049027a328c2f1860f03b602c40768109172903d63eb87db0fba39541b987d91cae1b8c3e689470e8e1d2c41a80cd17ae1894214842302e605bc15580f5027604e4720871500910aae02a805317b103d69c99350819b0dcc0fa8575022a0582064c7d90fae1f7472b87db1caa01e49d38bd703ee15d41bc82ab1ada033428080cd01ea1f5c3ee85ff194603249d38bd703ee2ca430f8429083a06fc0ba819510f2004c6e3895f032e) (ReplayFast.packedGroup 6 0x396410c92cb1841075e3eb87d90c52109c2148195021a2e5c02381f900b602c440f852516510656425805b01621f643eb8b35008e10a430f841d03ae00cc00e80fd00262e5c41181f905da143407c8c43103606fc0ca8259032e25b40ba8dc9194a394442883dd0bbe077a0ebc7d90fae212c412804b084610743eb87d90c4a187c29d8e330fb6396443d86e51ade10a40b98bdb0fee212c02d8079166a18a40df8113002600a44af848f1bda075c23f8d11172e026467c487b8fae1f6421484230c4a05cc5ed804b0c3e14ec719884b00b62cd420e8e9b1e62045c0ac8c431eae06fc0128d849097005400c87f690774e44412cc431047012c3ec87d7166a189430f853b1c663c9c08b8ace904316f41dd81b48feb4bd411a460985a60a7a0eace33022e310a02dc04b00b63c240ea8c2c80b7075402d87f50c1212243fbc04b0fb21f5c21486250c3e108c20e833b02e630b429d8d6f17b61fdc79846098fea075402587d90fae1f6c72c80470c4a187c2138423083a0cec4108d6f0cba33f4149828b00be182429d8bdb0fef046471947f58fea1fda410c04b20663e743ec87d70846107465147f7808e1f643eb8ded0a121f6c72c857100b6110c32d847d11a223f44a781d500961f34211841d067630b45c88d6e8feb1f643eb8ded085218a4213803302162e5c074847e8d933c2478087451e19149603c87d90fae18a430f939109ae310c0418e0c8a030ddc13541d5840e016c02587d90fae1f6c72c8047085218a421381d5172e042c2808ded0cb61fdc5e0450180961f643eb87db1cb2011c244805d0fee33f432e903283ab016c02587d90fae1f6c72c80470852189430f841d0d92005c0ea81c318861404244853b0fee38cc8198f311da6046c32e80811ade33f41098d108a031f643eb841d0c3e10a4364801703aa070c621804701ce1fd43ed8e59166a18942118ded00c6019432d816f050a361428041d58066011c28682ed03f2016c22187d90fae1f6c72c807901f6209441088b1126223fc469883903aa37b432d857108f90756019805b0fea012c3ec87d70fb6396402387cd0852189430f8617082a122429d8e330ada3c9c3fb8f0920663f8432e852519fa183c02f8bdb128e0de40ea81628fef3c9c6208fd88d931fdc00c8f270fb21f5c21484230c4a05cc5ed87f50096187c364882288ff1f5c3ec8429084618940b98bdb00961f6c72c8047006e11fc74d8c411ced1fde3eb87d90852108c312817317b6012c30f841d03861fda411ccdf18851fde6218cdf1d4e39dc0748edc88ff15d428682ed03f2196c01b80fb08fe050641288b111a5016e3ec87d70fee37b431484270852016c0858b970fb21f5c2148625084605cc0a08bda8fef016c9e746c98fb21f5c59a84290c3e1074440405b8fb21f5c3ed8e59008e10a43128617082a00cc02d865b0cba37b467e8c9f00be01745ed8b9703ee0de42ba850d0d9203ec41089311072058c09281ef194a04a444b46c98fae1f6402387db1cb2016c32e8cfd0d9209c456946c980f2011c3eb87d90fb6396402d865b1bda197467e805f17b6196421384230516181c304c04b0fb21f5c3ed8e59103a212a303c04b0fb21f5c214861f084610740e1833b188604546b7405b8fb21f5c3ed8e59187a227c61e8c9f1902181c3eb87d900b62e5c0fc80330c1223f441180f901f61b2449988b110fa24bc498894d0fb639643e687f719fa017c1428bdb0aea30b43a546c980f2011c3ec87d70f9a18a430f86c917ae238c7e647f784d208b456946098fae1f6461e8c81193e00cc3ed8e5910f62b4c116827b19fa0ddc134405b987a327c019804b0fb21f5c3ed8e59085218a4213810900ba016c03c8cfd17b60ddc0fb85750fee2e547198cf91a22025c62181170c1205941dd883b1ade23f467f887b040e09aa67cc7d70fb2383402580470d4240ec7ef8c411e5d2e5602592ca8fef1f643eb87db1cb215d403c804b0c4a187c04d80991a22310c1df8b950c13045c2de87f68c0f00cc02587d90fae1f6c72c8047085218a4312861f084e1824303850d0a0a2e5c706810900ba016c04d809900f233f45ed8d1118860ddc1df87f719bf045c5ca4ca39e560cec1938d6e993f011c3ec87d705d60bb467e805d172d30f661e8c819e023fcc5ebc7d90fae18a430b84e517ad310602587d90fae189430f8527172930f63ed87dd0d0e09ec569c6290c2e109c20a8ad2985b012c3ec87d70fb63964312861f0846107419d853b184335bc3728e3297af13e47154b958a7638ca3fac617082a1fd401080230c52109c569c4f905ae2b4a3fac7d90fae1fd46f684290c52189430b8427084610540858b97172a00bc016817103de2f6c65280371ce602dc16b8d56972b2e5431484270fea1f743ed8617082a1a1c27c93cb15a71f643eb8e2b15a6011a5cac7d70fb21fd44678dec8feb2e543eb87d90fea38aa5e9c8fd10451fd600680070fb21f5c02387db0c4a185c21384150d66355c16b8c2d048200ac010802f17b6366c99287f4972b18a430b845309f12ca6176850d01ed2b4e3598d5683ab07bc0ea8ca4959f35645ed404b80964ec24a3c7d70fb22f6c59a84290c4a187c20e8d85037e251c62147f58aba1fd24b0c6290c4a12324afc7d90fae10a43148625084e125c6b18ded172e233c014810a928f)))) (q (q (ReplayFast.packedGroup 6 0xe9c6c840af9fde185c30f85a719da195c31e8629015e4c6425980d91aea135a065c33b063502be676902f0c2e187c32b84290c521074278902b1b220a540578d75000e032c0df80a4815f1f5c21486290c3e10740e084d302721ecc26e8d0d185e02bc04380909b2318f431d8d9299db3fbc32b8617053618942aa863d205e40ac7da87b31b2218ec3eb8423082a009400e83631a220c6c41b804926ee08bc6764d9f92aa216c1064d9b8cbe33c26c9c423082a0a7418f8363004a36460098d751afd362e34e80908273404480687b30271361634792989aff109c20e82bd042a005c9664d77843e0af26bac63d0026109c211801500320a249664d6f92064ba26b1c46904a21a1a6abcf7520121a4c03b85930955353e3148617084e10547888eed1dea355c32582d709f23c0414f83a71dca358c2c58d4f071e1a3c3258f01086208143ee87db0fae1cec19e8633120624144ab893f118221a44ac8237046a1df446886b1089235b63308e229ac718f43ee87d7096a3be426e8593251234e26a7c53d053e0e3c3478431040a1f743ed858b0c66240c4828957127e23044348959089a112c3be88d10d5e353c330823297231f643eb8b911b65355e7888f0d1dea10c477682050c7a1f5c3148617084e105416b84f9053e1a3c3d9838f1aae12d477c84dd1c420e9c2c98ee49aaf162c6aac77d1aa74a344ac4d4ba5c24e42693c20508624a4a692c4d9263133be3ee87db1bc239243308cee995f1f743ed8cae8bff17fc67c4d23886208149c047718c7a1f6c54c89610ee233e432f865d1b41330e0128cc29a43014c0b94d1991861a3c3d9893f12421afa68bcfef1a2333f48154bc18fba1f5c5e08d369a1f0afc9c04d0b9afe1c4c70a4d058fba1f6c71e87131b1133fe32a8cdf06b208fc6528cfd1fdd32965ec8ca50d6233a267ec5451e9533a63ee8ce899bf18f4009863b0c6a1f6c3ec86250c3e108c20e831b048e086466f4cfb86b2055267ccbd90fba1f6c56787690ee2370c3308d9e959f1f743ed87d9159d33d63ee87d9045e1ac467b876719dd33ae30b86250aba1f5c7f990351e9e10c43d98545008e353438e86b312864bfc2264cab8c2e18942ae87dd200640e48268f5d0a8a32ac674cce925e23762660c6170c4a15747888f011e1a3bd477087b30a8a3302610cce317b31f6c3eb804717b2308432f8dea99c71ecc8154cdf8a661c0c19d4cb5994a1f743eb8fb5118e13642228d270d5e348a463c431046e21bc43888f11146231c49484490d76196c32f8cf4994b1f743ed8ca49967197432f8d24995b1f643eb8cb519661d9c6564caf9a9e32bc3308d22999b15149494cc3821e078c0aa4cc18fb61f5c0238e450cba33b265fc10f03c60692655c6c3208532966a58cab0cba3522651c6510c761f6c3eb86250c2e1cec18f81110aad327e218929699031f743ed8c811b2635d432e8d7699031f743ed8cbf1982196c65c4c43a5b208d2620c01700b530f66c48cbd0cba362a616cce319ca196c6664c218fb61f5c5ec8cfa97b71ecc35f48378fb61f5c41b4bd78fba1f6c69e8d3b0cb634825e0ce190d62384a41bc83717821c4c3888d1697831f5c3ed883700921c546a64b97804a078c072491f92ae247a5cac65b19d52e4671c87691c752b4e31e863b0852187c211841d082a0c7c1b1802503c6004c56980de9703242c3194b35802e004a569d37f03392b3e7298cf70cc2379a3b7c7750ede012a4afc9471c4225263b48e1e928f1f643eb8dab1b5e1d9c6d649338fb202446d287671b4524be25c8f6691df1f5c53c863291c73b6425f904291a31ad43598046913f24149564897840a4c12440ce011bfe1a7c68248139a4237543588dd08fcf315c5c0406b838e031c00287e7102501a6035800700d121f60fa811706ea059243dc03705ca02049e346f18de21bf4320485987a61e7a428c2f90211212e34886bb094e4aec493483b8bde1f2a41bcd191aaa352a249c5210602042a248c4910c46124a40dc3d70f5910260ef885112da206c42380f7081206da412c5170b8e18b2411c1ff027e07ba3fbc7d9070e1bdc3ae479f83fa070a303c155029e007c1c281728b2f0f0c3cf45258db221d223fc41f081e0aaa0ebc02501b907560fa85df02f604b40ee859711de21620cac1f9010617040dc4187800a4be40c3417186f215d43078e0702c1016e00f8cc280971074211861f0c4a10a43eb87d9166a012c02d817117b614ec0ca8f271c66070c621811b1ade0cec00b8d5882e33c9c02587d90fae10a4312861f083a14ec0ca817080b7012c3ec87d70fb6396421486290c4a187c213841d032a04345cb81f900b604949d98bdb06f215d40eb894b106e058429d81718386075202dc7d70fb218a42138429032a04345cb81f90fb639643e68625084605c45ed83790aea358c32c81d71296252441b874b00b637b401b8e851882059202dc7d70fb210a4211862502e22f6c0eb894b106e18a42138195021a2e5c6b187db1cb215d41bc81f90fba123c326805b19fa19fc01a86450c0e059202dc7d70fb218a42138429032a04345cb84230c4a05c45ed8d63091e016c3ed8e590f9a15d41bc865903ae252c4a4874b0a4a11fc41d4525805218a42138429021a185c211841d082a0a2416980dd03d60e9c15e829688ff012c3ec87d70fb6) (q (ReplayFast.packedGroup 6 0x2c432a8415084e0b5c328864d0fae114422c8b951f7240d41638d4d0f664b7481c4bd7985a33fc5eb4c919a1638623f4ccb3017602fc5ae41d98c4a185c65786530aaa18a405780b109f218ec96e8cad053e090c18f81130eee1fa408893191aae345c6d48c9119be07647084cada5ba185c6578629015e02c427c864f0fba187c1d385a72632355c80d902f204633946564d0f8c2e187c2d387dd0fae40bc6729288994f1f6c6534cff8d6235b2616c7dd0fb630b261ec7dd0fb630f2674c5a10f0d32ce3ee87d71a6e32c66a486af1a9932be05780b1082a109c67482d70c2e18a427c864b0c4a187c96e829f074e169c98c8d57195e155c6208cff195132be0578ce90c2e18a405884f90c3e4b7420a842705ae0a7c1d385a72632355c31d87db0fae1cec93c830319fe34e468a8ce5209132a630b861f0b4e1f743ed8d3b1a7a34e46548ce50cba40e2653ccaf196632c432d8ca699d333a48154cf199e2196c6694cdf8fb21f5c30f86171c32385c68887690b4e0e9c6d44c418c7a109c211828b18820a425cac7db172a337a674c6250c2e155405780b10c7a18d4314861f084e105468792bf25ba195c27c82d705360a7c15a83a71afe169c98c8d051a9e016c19e830319d2355c8118d5f1f5e3fec1638d149abf40bc74b87b30f26012a6abc4e309ca3faa682c0b1082a109c16b842306c634126a7c111015e02c431d84290c4a0c6c18f83a726e6181a693c3411e95343e05780b1084e105416b8d0e9a333f241a08f5c9a1f189430b8555015e02c431e87dd0fb610a42138423082a0a7c98a83a726e6343c19e8363061e0c0c32b8ce908d21a1c144801f00b6014c0a64ce98c2e187c2d38629015e02c427c93190c761f6431a87db0e0a33a47d78feb1ff60b1c2718d1499d302bc2728fb5058e34325cac7db19d24bc45ca4d0f8c2e18942aa80af1a0b20dc67fc2c71f6902be31d87d90fae4b540574cfd92ae2304675c4310891337e6748ddb0cba3342655c0a109ad24b6108885b8c664e5442d47ff840624b2057cefd015e194c32a864f05a6009c3ff8cdf12c20d6411f8cab19d63086610903499d7337c1ac833d0ca6195431286170aaa193c67f8cea8fff0a7c05786530caa189430b8555045a18f4004830f061204446ac902b106e1ffc35887b31a0a33f480147ff8fae1f34025804700921ffc17083e103ee0dac165888f126222ac44e840b06860ef40958d64815f18ec3ec87d725aa02ba569c6510c3e185c21384150b4e168c1d3829f05ae13b45694cf38f6601245ec8fb906823d3a672d3af1ee1338e3ed87d7008e393c32e8cf29947187c30b85a28e6b1f6c3eb87b30e2a393a057c735015d1dc63ee87d9008e392c3b48dba8e6b193480d8651205e408c3618ce3008d02be31d87d90fae4b5405745ff8d12241a057cd4f015e192c3b883a7022617fc67290028bff40bc6a780af0ee2192c80d83a719461cd408985fe8ee31dc46a74ce592c218f454c8ff3119e33e261ac1391185231e347879325d21dec98689048bff192c4b0863d1532231c2ff863b24f23f047de86c30f262b3a2ffc9610c7a2a642ff48c78c96258431e8a990fae1f6c39d833d0d1e10c41028d0f040a2f643eb87db0e760cf4347863b053e0c0c93c8c35195e1abc4634c3597b21a3c46886b1159e08142188c350f2618cc7f0890308de373a61ac7dd0fb640ec7ef846f1abe1b8c6f24c2f986a05e46dc4949840a4a4a3b8c7711fdd233e3618ff68ee3185c30f85a7015e2524817864b12c218f454c863b0c4a185c3b8853d0e6a155c18d80250026233c68c8c2f19c9346631e80250852189421193190966036c3b98173029533963478d271f6932b63618e1a919f18f414d821f119e4c6425980a109b21f6c6728cf5195a32cc6574ce59f723dd46728ecc99eb2f646408cf51f693396102806f193d233e3148617084e107427880e101260af23b8c64b12c218f454c87db0fae1cec19e835d119e4c6425984d919ca0a7c15f8fb5203634343b88cf90ede196c6cd4ce58fae1f6c39d835d067a10c4325863b060649e47da82050d1e406c687868f040a105430b842903d6107414d88c726961f6c3eb8ce51aae1ac40258bd91c9e34646b44d578fba1f6c3ec8e4b19de359c7248d198dc640ca672cce517b2406a672c7dd0fb21ac43b38acf194230fc0bd8f74996b10c497b927a994b329480d48cf882a185c21481eb0c5213c47da82050d1e233c15f8c2f24f621c4451892910de23c446d868f08621f6c6868d570d76196c32f8ce4919f18a430b84f1119e204c74988d11969204e3ee87d7102534463ec87d71c2e38643b38e10919f039400e88ce99db1f643eb8ddf1bae1d9c6ee49498c2e187c2d380af0c961f6c3eb84290c4a108c004800d022205bc2ab873b067a0c3c14f82bf12924c6426c80d319da3ed4686c431260249ea676c46900c6233a5c8c7d90fae2e443b78db90ece36da4a4c6170c3e169c31484f1205e3ed493d8871114624a44a48c2f89ba401a4a4c76b0fb21afc4a3876f129102be0578fee837f10c468c844c827324fc49040afa05602bc30b81111a2240bc3bb86250aaa1f5c09c8b910ede1ecc6dc4139815e044418486250c3e18ec3ec86350fb61c1429a86170aaa1f5c8178d110f66012c6c38e2d0dce3592057c657015e) (ReplayFast.packedGroup 6 0x85c18782bd0142004a364cb95185a10dc31286170aaa1d8c05786290dae322414f829d05a613e436484b51a2e1ddc015835902a20934009831700a6382a364c76316361b242728cde991302bc314861f0c2e0e9c18885a7263213e4635c2d3004e093a616c6250c2e15543b180af085218a430f84f10b46308468b802b06b20444127815502a20b4c9b983a703460c7c6a593589843187c30b87630b461f5c6888b9109ba0e9c8088ce50f6638ea5cac1c31f692dd621b864096371d8c3ed87d90fae187c30b8e431c8a1da43b38db51c6e2be61d385a695b70b4c01386410622093a4afc3ad053d070e0e18449a5be40ba0e1c7db089218dc05787d70386257a4a3c2d70535070e3ed84490c6e02bc3eb81c30e721cdc29e833d086208143478adb128e113256dc68f086208144b24a998d1e1ecc6aa41c3889218e431b822d0c4a185c2138423082a15540e183a702260a7c18f82d718ce0d8a0e1c6250c2e155421881c30ec6112431c822d0c52187c2d393190966136427c84b712c2406c56d8d1702222a645ec87b31e0a3f9461693bf08792b6e218844d19da23243f9822d040a109c21192f1172a08cc14582bf1577085c14d41c38fb6112431b80af0fae070c4afc95f0e721cdc31286172509257e3b187e48387189422486370fb61f5c05781c30e6e185c9428738928f23449c041c38ec6112431c8637045a187c30b85a3038608b4224863912be044430f87630c2e16a467289471aae3a4c26e90111df21ecc54c8ce2928f185c93f862909e21f643eb8e211c3e406c3b2894692bf185c312855d0c3e1d8c2d4862909e21f743eb8ce51a2e344471d86af1c691cb62138415021e0694396829e928f1f743ed87d71c42387470d865d0d62225a467c9470ede233a224c44912b702bc3ed87d70c4a185c5ba48cf8fb21f5c4af41c38852187c2138423083a10541d38113063e06940d18363028e078c00982d7052e02740e147e59ffe3fcc80188cf0ed71ecc0234449845a18a43128449091a004431f84370c3e185c2138423082a4b7c2d1876b074e069414f87e5063d1dae30f8617086e168c3eb876b1ffe400c3d98ce516351dae30f8617086e168c31484f10c4a15548178ce515762b6c2228af8889311243b58fee88934b7c22486250c2e1554116842708461054089829f05ae2a6463383631a2e30844ad4c6783c600940ce814d1a96004a610c617045a112414f8415084e0b5c0898a990c4a1554661896119e6308259ac427083a036406d8013033a02746bb476ba5be40bc116844925be0a7c20a842705ae185c30f85a7166a12d406d80d909b20afc312855515a61dac5c88d17203604444b0815515320cf444b8cf90cbe343259ac6170c3e169c8178ce50ee2406c460c6c3204511267f786170c3e4b7c1d385a7015e190418883150c4a155411686290892230425a829b09b213e415f80d901b62a640aa89611a2e2e5459a90349183112496f83a7015e19041858311062a1b5c1c78ad3045a08142138415205e319c67282bf05ae2a64112868f0c66240c4828957127e21a44ac82330ef64ae43c990228893185c30f92df074e169c057864106220c54569822d0c520a5463589571182319c25a84d926ea112454c8469203640bc67a8ca698d74b7c481902f15a63612633c6170c4a155431484f1205620dc4688d0e9883007c9cc4c2d88623c142244bd7a64249ea5e0c423083a18dc322864306760c7240cc8a31031205e47888168ee7109c21186850ee60a225c4c20312592dde2a2844c96eb1b6c94387388d0b02bc3ee87db0c5218943428773091d2cd66938cb495a710c47f7495ba09a40e468c8c3c92833484009490b98ce02e45ba48ef80462cd2035c07300d521c63ed87d710e238a402448718e221c5c6c1481398d602e45bb47e9991202e45c444558fba30b422a86610cba374222ac7dd0fb6388c32f8dd2846f0ad426b4211924a25020ecc20304210666492895a815f08dc0ec864d0caa066429e80af0ca23104682902a846f08dc05780b103b2195420a842705ae0a7c328864d0c3e185c96e83a70b4e4c647da82c71952138c804901320221ecc6728ce2846f02bc05881d90caa105421382d70536193421486290846114422e823705160a4415a821502122f5a11bc0af0162076432a8415084e0b5c0cc853d0ca2193422a8205058e329c81a8837067a08dc96e88712072228c34787b3121623ba22acfb91f8a2f643d993151f91066605780b103b2195420a842705ae1944326863d085218a4312861708460a6c14f881308aa0a2c14882b5042a008c0848013033232bc26c87e8833310a430b8415033207b222ac81309b202bc05881d90caa105421382d70ca2193431e86250c2e2f0422a855911a2138c6539009096a076432a92dd02222b4a5e0c813015e02c40ec8655082a109c16b87dd0fae23446584813815e02c40ec8655082a109c16b829b0ca2193431e84290c52189430b842310260a2c1488017056a008c0098109195a2f04657c4550ab204ec0314cad815e02c421384290c52195420a82d705361934211828b056a04241488023002e11445ebc0630c7a3562409c0af0162076432a8415084e0b5c14f86510c9a1f5c6568bc108aa204c7dc9035058e35043d98d972071204e40987dd0fb62f5c5ec4cad815e))) (q (ReplayFast.packedGroup 6 0x1eba6b4c3d10f5d35961c0875c9abf10f49d0820c9ab3094444b4d5788e241aa6aac46f0879353e15f927a9a9b14f42254ca589b24e7c652495788d2255a434c34110d1352e48a939c9a934b1c6874d41a55e10f269ec46908c534de3278d369a771f8421e403f82b200fa69cd2ff089934de13c83510499227e25388d9113d349e28c86ce9a43144c3674d198d86199a68bc19f03fa06ec3164d158daa3446321864091ab119c23284d908d22352687c2550419343626e844c9a1710cc3f64d05868249ea67fc857081533ee26c81c501c925964b2844a99f310cc25c92c299eb095444b4cf382b233b609988310fd5338e3c886aa99bf0ce41378d789997146c0854cc187ee07ba659c4df193d32c6238844a92af255c2314caf84c20832656c251041932a629e84d908cd32962318469087932461ea87ae991309440334c6788d2136423147a38daa1e8c3c64c4181d24ad4405808c985b1b740888359063d235625388d50879308615f824a8e3724f438d496d8f221b043524963897211024abc4d9094d255636e83ab1297044c18e493f8daa4c2249cc4b9087924d636e8111063d24c619081d8924b137c226440983ea102243dc50b10f5212e219884a82e307dc0b841d58b6e075248cc7d12759243e1be935c91fb07d498941b58b7a06d2478c1f5264521f62b7887c8b2f1f442cb48b187064cc2451c7db1d65110621784408e971f4c3a547498fa61d220dbc1f5036d06ce0fa81b2837307d40dc47bf8f9e1efa079c1f901e510ee217843a887f10bc21f443d885e10f23a3c7d30e8d0836101820c888f10c4223444b8862112a107c203041d082e101820a81f707e407d40f783f203da0b2c1f702c905860fb816082c707dc0b1479d8fa21e723d0c7d10f41129e21984a6895310cc25444a588661292255c4330955221e458888690af23f442b400591460012416c8a31059201e4518806908b23c4422483391e220ca415c8f110552036478880c900b23c4402488f9262223a441c931110523a64a588e891cb252c472489b9296226a450c963114123ae4b688ea921b249449c4843924a210a414c9251051242649f8918901724fc40548ff92ae243a401c957100523e64aa893491ef25544864633921218ca307c8ff0c1d23d647c860e91e723dc30748ad91ea183a455c8f30c1d102e456840a8fe322ac20540058fe200120eec1f303b9077e0f981de81f307e407c4235840a08d2118c205046108ce1028232889b10c422641e183e60782411c5f7104520ee3eb883a97b71f6c99f481b8fb2206a428c20110a12ca60fc8b289783080c9bd4b9587064dda5c8c01926152cd63ec932e95a72344665410d84020432083c201020d04161008104821708040854109840204220dec1fd037907060fe81c0896310dc25841ef83f607ba0f5c1fb03d51b3e3ee86ce8d9b1f7436646cb8fba1b2a232c43508c9118621a846088c710d4231417383fe05ca0b6c1ff02d905be0ff816e895f10dc25744b3886e12ca3d7c7d90f5d1d863ed87608f971f5c3e5475f8fb61d7a3aec7db0eb91d6e3ed875a8eb31f6c3ac41e983f607a20f6c1fb03d91f263eb87c88f8f1f5c3e347c58fae1f123e1c7d70f851eb63ec87ac8f571f643d547a98fb21ea23d3c7d90f4d124e10084928fdf02bc3f749598b964db24a4c3d32695248613488a9881622a443bc94b10ed22be205860f26aa22ba480c6331b3e2402452c8a50815241620588b1115d240e0f180de91b700a423348cf81fa02a2444c0fd01bd21a610292d289f718cc941892089eb13ec30a84f4906f0b1c3f2c4e500d51dce25c92c48e6b1a3c5ed472d90e2234441b4429886210a2342c96d1111070e96f81c2896b4a3c42e41c383863fba214c2050fe9070e4ad81c30e5a4edc30b86290d0a13e4214861f084e107420a8735086e12c425a85a70eee0e9c14e82bd014602840ce8013005607ba39acc2d205d1cb63428415084e0b5c30b862909f2187c3968437096a2be414f4685838602bc2148629084e1f9421b868505a6009c63586090536092c187873504f6004c06e809302191a163f284370c4a185c2aa81c3015e1f743ed861f0846107420a8685096a169c3bb83a718ce0a745e083630cfe190418b86d727351a163f286250c2e155426c87730d0a40ba3b9c437084610541d3811318ce0a7c14e8363166a0c5a342c7e5086e070c05787dd0fb6187c30b85a7096621a40888685119e19f43228772919f18a43128c41091d21a63478ad31a2e25247da47e5815e18a430b84f10e5a31ac3048b1b0e6b10a430b841517211cb6817861f0c2e168c31484f10c4a15545698fb518421a3c1028d170c66240c4ab88690fca1cb44678ce511a2137493d873520211f96482893f12b2242447888db0d1e0e3c1d38ce50efa1ecc808927d1f011b261c782a10539070e36481c31f5e4b7c40e87e497230e9c1ac81ea96370b4c01380e492c30e9c14f46c992b61b24224487190e21f6c3eb8c90928300ac67d46c98c4a185c2aa80af0852108c5ca8c2d086e1b2468b802b06b204440a8894104991b260578b95185a10dc36486410c4a185c2aa87630c5225845c8829f0eee0b4c18f84f904720d6466f84e51981258621b8763015e18a430f8617084e10741d385a7263212cc27c896105a6009c652829b049e) (q (ReplayFast.packedGroup 6 0x382c1e082e31bb538ee7f08523116610ea6a9c6250c3e14c46a2c7dd0fb6380c3708df699d31f743ed87d91c0a337432e8e0895f3109c21180231c75256e32f820c922f02bc811868919d2256c15089170f261a8c6b190270c8e3f647cc842f1a89245e67487632046012c7218e49204e245c361901b15f2070a48bcce90ec6012c721891712b60a8481186890fba1f645908b1f0d4a12dc6a98d509c931f6c05787d70c6e33a43b1804b1c861ce439b891712b60a8481186890dbe190c3238d630d861a9425b829b096249d49388ace9aa30a74259838f0b161dea6a2c20325164e740e18139255e10f414d8469057e39bc2318d4389b2320a57cc95b054233a43b1861f0c2e20746a1829d15f24c6269fc04b0fba1f646a88d3e9a87256c1508d8f0c3e190c31285310fb2109c20a84ed05ae350c6a24d8f857e0a6a6b1d01b0c86409a4add02319d2358c48b8689015e256c80d86c30d521a9c25b8793204e191c7ec8f99096210bc10184d925164e7409c92c70d76083465782bf04a2095c7478e291f69256e81186890c8619147ec90271f3210bc101939d258e2f047934917922e4a0441787db015e1f5c31b8739067a1cdc29e8e5b1b1e256c96b8f4b1dfa04d4276802924f6071415f80e49ac733a481187631ac6390c71fc0470d3a012a6b1c6890fba1f6c81587b300961e4c71f86430c8a3f847d0842f04064e7496392af041a358c21e4e3f808e1b0c80d46ab8d124e747058915206a1aac3218793208d33a667487d70fb218dc3c3902e99d338fc674902e9c7f187c30b92df0b4d38d6015824a9bdb09446f64d95840a4b6496b4d8f815e1f6c3eb835d0e7133a631b87d90fae33a26b3c113074e0692685c817018d328e0108012907f01cc41f4ca1857a0a7261fc0610ce6018a46bc4df11ae4e2a591c5231ca12c36017846495a718cc03a8d0a925f0ad400c822686e702bc1b944558cb2052422a413b827605ba09bc1370891230634482c7112d1ed636c85588f2f18a430b82d309ed1e5600b8edc86e710d43204149815e109c21181488323404c25c8fe88293118c01193ba826f11a4460804720461a2c09b876702923bd475587dd161218cc95d80af200e3acc252807509b23bf40e1802908c5052609b88c1008e1d9c3b187dd0fb605246518e48829304dc81188c1008e1d9c3b180af0fba187c30b814902ea16a458686410db61ecc66c41499182011c3db9023026e0dcc3cb85710a061e543e688ad02924c440c847979cc612e47324373925e3db20c8c61f0ec6185c4609023008e04dc3b387950f2e168c3ee8c37036e131425f8fd08293408c09b87950ae21f3428188ab1bf223ec3c988c1008e1d9c3b187dd0c4a187c30b81490b461dc40c88cd919321ed438881dd1c6a04942ac4149929e1d8c30f86170e1e1d1c1b683730b461f743b88d8f0606359a09bd0230d162304023876308d202bc3ee87db0fb21f5c3e6861f0c2e2c847298b1f164615c42d18e4b0ede1774672939d1b8a05d448a86a50d4e140c2d9814915a630fc0c88ca1026e2f5636d873695a707d41df8087252104de3e686290c4a185c0f983eb115637e40ef81dd0162049427b8557026e2b4c73792aa82931f743ec861f0ec6185c2d18e4b0b6633940ba80470bba1f6c72987cd0c4a33643da87130e22365471f8559024a050c0a48bd5194207dc0ee80f581ea183a77ac76319451c663d987189a97352c3554ef1840610cc4804ee584ae08ca76ec271044d3b66193820e9a87350c7ec4ed389b232d2766c257041a4bec1194ecb84661fcc4894eb388664ada757c32106353aae21990069d4f008c4534e9b8c4a185c08885589d2f080c7284e93838e031a744c2511cef0a841064e6f884e1054014802f05ad396e40e8fb49cb31a3c9544e57858e08ca72ac0730fd93946459843e9c9f002410f831c9c9b008c0094e47a75222b2722c7f324f535463578d509a8f08149454d438a4e3c9a69ac7dd0fae351c6a186af1a6931060368c409c8740ac3d9902e9c7b40e43d990348d5b1ab43194e3b805e0a2271cc20d1c6f2174719d281046933f698188ff0cd1235e67e88d69c6333ac40388c89c5709c4714c0210495329e65388d108a9389e2378d409c3f4efc6754d4199d6350445f4e1d88de4e5a12cc42708460a4c1458021002a03f4053801304b203720c7c18f03d538661c0875e9c2f0d2c13c824c9c2b0bd43674e13805e093a708c3fb03d9017e02f838902e538362bf857708bd382e3618d4b0d51381e7778ef10c5937b63a286649bd711a43404de98c2a15626f2c4dd094d377e2fc84f09bbb3d3c7a6842a9bb71e749d493628cc71b0c33187110d6d3766047880b2569375e32282850912364c113846305f634826eac3410469374e2fd81ec9b5b15146d64dd1879a0bbc2154dcfa136149c8634d85886636126e4c78f0f1217246b44dc79d963b1c2154dc39ee23dbc2154dc18866225a6dcd2af12c536de17d86ce9b6b08444364da78c9e369a6d7c79b0b6a22ba6d6c3410e3936a628984629b4f09cc1254da588ee24e26d0c8d90951367e19b831a86730ce46bc4d9b8a3621426cbc52712c5364e322828509121a026c8c64d08c5361e017802921ed361695a8d3b11b2255a6bfc2bf00d535de951820c9aeb1e343c483f9107535b63c787870796) (ReplayFast.packedGroup 6 0x19242618e4889b71f6c3ec8e090d3e341a261d023204e063c324821b0c52245c30f84cd0fba1f6c3ec86250d8613046e58d6b1ca61b9429d8e2e89831f743ed87d91c0a380c3718d60894b1f743ec84270846107420a8fe91d7a1e4c25f8e04827704ec03142a3831e245c0e1814903231e5c14d418f922e1f743ed902309821b0c151818f0d0e402425c8fdc831f408c26082a30d42064402586c3031e070c67484a509723f7425c84891f1a3a1410184b90866245c9688b8109b621947f48d0f0f663eac40e8fe4894b408c26082a30d421b0c674891725a23e4480482030c863f44807842f170221945e08f228547064426090230d8633a448b92d10fba1f6c3ec86290c3e0a8c7c8900904061a1c2668fd108d22b349cb42a38322012c26086b120461b0c363818f038633a448b8637015e1f6c3ec87d70f9a18a430b8433094a097c6fa8d3119ba382456584f7089e036c1bb87371bfa323438885670bc207cc1f58fa50e9225144a8896b120a1efc15186aa894b064448b87db0fb218a430f84a5099a3822252c7dd0fb61a1c0c889170fb218a430f84a5099a3732252d02309821b0c6748f9d0406399c219819100961ac4362818f0386110c48b92d10f9a15c4261870d25164b7c46c9039094a1edc2c688f489871f64314861f0c2e11f42668df51a62337427b80d300722e3a260c191031e070c2219023122e18dc05787dd0fb61f643eb86290c3e394c7128cf706ee13043878737089e1a1c6f38acf0ae240243a4894d0e1a130c2668e048987140c25c8478898318a448b87d90fba064402590230c3e13347028cd90f66354a12fc9170c52187c2664191831e070c8118ce9122e18dc05787dd0fb618a430f84cd0986097c32486870912130402384e10322380c66d8df1089e114c6fd87111f4a3a7c12a8e5b1f89064648b92d1097233647c687b30406136c0c844e1815e1f743ed87d70c4a187c39b844f0a62388c6f88e0f09721b847f044c188d218a448b861f099a18dc05787db0fae189434e84c10e6e113c2988df31bde1b8481344c18d3e1a7431489170c3e133404892d109c24b7c8248fe91cc63e9a12fd02304be1b0c36f8d6284bf13043eb87d90c6e1e1c2c584c30c52245c30f84cd031e408c67492d104be12e47c6820309b712e43eb87d90c6e1e1c2c5878908664a2c46c83ad095601dc7b3425f88661f74564825e8983011c32184c3086618a448b861f099a063c0e1902319d24b443ee87db098238f426d84e18866245c96887b30ece3e9466c820304bd13060238643086618a448b861f099a1f7430b85a309823f7481c84b90ece37fa260c61f122e185c2d18637015e1f5c3ed8737008e18a426692d10fba13043b384db9fd206447018cdb09c2198421e44c18fba130470d44c3922e401a260c44f19dd097e95984a4831f245c3ee87d90c52187c266818f012213043578e04831f130c31489170c3e133412f84e309b2070c8118ce90c7202bc3128617084e108c20e8415097212fc7038fdd1d7a00a4653938508ce125c00980fd0152037c6368145031d13068118629122e187c2668d8b19d2130c12f84e30866234426c81c325a202bc3ee84270846107420a8cdb1a5a2b24737846308d2136c26093972679130631489170c3e13343ee86250c2e095c270843d0982381a270cac91165136e31489170c3e13343ee8ac9272e3f72261c629122e187c266825f0386408c67487dd0fb619643218687091211a42f28d8b0c52245c30f84cd09c6136c27088d109b24b443ee84270846107420a84c3267a12e45648848898718a448b861f099a10cc96887dd2596130c66d8ce709721c02261c7dd0c52189430f86170ada37dc69a84b9098515b621987dd0fb61f342dd87010972380c6a283770ada39ac64747bda6a623ca380c2031fc2351437386a31259179627188d109b21f743ec86290c4a187c30b804b1a7e1abc67b8e0509723e34261ce071d0a0954260c2d31f55097e46884d90386408c6748917015e1f743ec8e651f2234f40258d3f0d5e17947378b2119ee118c2348fd104be4024321900f098238bc2938f228983245c6748f911fa2080c9688b2284bf1f743ec8629122e187c2668e050982130c3ed8e5306ee4b4432c825f0c921ef42918701087e35ac45b820912121a9a3dec6df0fb21f6c3ee8e531642012c3e68e2f0e0e15b419088fb0c1e253c3a387bd17120a8c4824ca7815e118c7378ca69a7b408c48b86290c3e133469e8d8b8d5e362a69ec91719d23e447e8820320464b443ee87db1a7a403c324868708d221243518e63885e080c5c0939d10ca4abc0ec86e7087d34f648b8ce91f223f4421786290c3e133410184d920464b443ee87db0c86402469e86a319b6380c33093969a7b245c7e88ce91f22070c96889170c8640242178203015e1f6c3ec8b81273a2e2443292af064232bc3838e8b0a46008c69e843e89f713ec39a4e5b8f2e092a67ec02f049928ee51d8cfc9ca34e7c21f4ce9a046245c8038ce91c93191480d4ce999d238ee25c8fd89b9712e43238fe1122e1e4c6a9d2e3032133a63618047086618a448b861f099a191432392d10c6e02bc3ee87db0fae1f346748e0319b62b241bb86611b96354c7358e3b1bee15b42dd8e49208e1d1c39b894f24e237c42f284db11f539261bb87b30f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc2b380130e7e008c33e82912036390c5ec458d8092070c21b861f0c2e13b4014931909621ddc2d38013074e159c14e4571871e0a7a066c2a31939011e811881d008d012e0bd8c1e808f40ac817805d015e1f743ed80cd0f66011c0258e3f0d3e406c33f867d276e09442348f991abe3f622b6c06d0fd9159e314861f1955138668e8d1f0ece346a26dc43f2742083a269c4d919d5130e138824c88fb10bc95444578bd20fac9b744558f6a1902229c5e907d622ba20ec41d0881112698188ff1a310dce6148c8b02f2368a0c8cbdd18a605fc628418f81fa018a0a4c3ad053903d63fc884c809301242244091838601741b94049a046401c0a486290c3e13343b186170092168c0c74049832218a430f81c30092133404887b90f6e01743ee80af0fb619f480387d90f9a109c20a858d0b261d9c7028e090d621b143578d311bea0b5c06d844f016232346fe81f303be159c07a41918c52187c02484cd01221ecc9db8191103a3e92048ce3f0121064622986290c3e133477a818f103a33620c7c7dd0122063c0c88dff052a1ac46954453840618a430f8049099a01743ee80af0fb619f4234900708661f640a48fd9127202443b3939f0d5a381220ec203116504de1028c42819b1b0c3b54049a0361f743ec80490ede339481186c3008e1d9c1d38dc48093017409b841d0c3e1d8c30b85a3038610d402487dd0fb2033481186c30026011c3b88e4b1c861e4c813830f0fdd107630f87630c2e168c803862909a6114c3498433084e108c20e84152046371c03884bf09522b1c95944538c52187c26990070fba1f642138423083a105480d90231b8e12fc04887670d8638120a4ce3b204503363ee87db084e108c9c280150032378c6f082930cba33c2024c1c30092017405787dd0fb600bc066847d08b6115c33e84db1f710336024802f00523bb431484270046042c30b8415005a07bc02e80af0fba1f6c21183631f8a033422d84570cfa05247dc813708aa2f6464087130fd10336024802f1f8a108c20a802d06c600a47769007019a138c4384049a00e017405787dd0fb618a430f80490cfe19f40e1802d0052114c22b93cd099a11f42618f0d207e336416384e31a51130e2118415045a11f41b1872c8093070c11690070c52189430b842708461054016802300524ca40f7810b0522130c234845308ae11f41b1804909c23b847398f0d04b60d046228cbd02522eaa270c423082a08b423e836309c230f42b6825b1d3e0d0473d456d989a338405c8b6689c3108c20a822d06c6189499484330fb613842b68f531cf63d64346825b0e2a28ea2b6c341025a04ac74f825b174513863ee87db09c6360465d865d1b0501262118415045a11f41b1861703de1f6c213841d1e02377481a88710682012448587111025130e80d822d098611f422d84db884e108c0118291194d130e01686250c2e15640148617015e18a427b845e89834a8c68744a58e8a1b0c58e447d815e1f6c3eb8bd4854736fc0bc8c3a84bf01cc749421d822606920c8c7d9012238043b48932831f1f743ec888080bb063c0c8821700ba04ee1d3829c80bb04ec12f818f0322087431286730c52125c02e82170152245c151847d1d850a8e48b92df0276097c0c78191042e087431286730c52125c02e80a925a2187c30b85a904e2086c3238251054612943ec903120663f747ba87930972164c70044a58fba129481d8fe11efa1b0c25c85931bfd129626084c30d8612e425244c39fbe12ec76744c18122130436186b109850a8e82488e320860a8c81c41918276108c0c784270ce60a4c0e1819100ae0a2c9a189170c7202bc40e829b00261e5c74d846684b30d640a54191831e04ec3398423084e0a4c02e80572686097c31c861f083a004c636811326e104ee0c78251122e04ec806868903220a8410b8f9104063f4421789008323245c314861f099a070c48b813b201a1a240c78251015e0964761847d1f220a9410692c709b62be40c8846289b7245c7d882051fa210bc9ce447d922e4034323864504363f448079009098a0a8e36184c084b3070c0c78917015e18a430b842708460a6c737846309ee1e5c0698141015200641444141802a233a09dc4e104b2191448b92d10866063c12880af0c52185c213842303862be423184f7016204ec14d82bf05a6034c14480330282225c7d5414185360afc32181411b823f020a0c629122e187c26684b905360afc0e184430c8a196421987d90b761b1426d81411b823e220a0c2a31a1237345c782a50ae22ca40a0847c827718a448b861704b219140c781c315f202bc23184f708ca13849688639084e108c150813b0ada0a2209dc41d084e0af4312842301fa005409d80128adb191448b864304a21e5c2b68ef11f4115b6322856d0846107421384151de24cf22b6c629122e187c26684b9012216ec358856c8b7718a448b861f099a19143218423083a0cec260456d897210cc3ed87d914be34c4697939d0dc236e2270c2590c8a245c9688433031e09447cf820309c20a8448044e1831e09643228629122e4b4412880af0c2e070c57c846309ee0a6c15f82d3098737047de42a38dc61b843ff4259922e063c314861f084e108c2618647099a0a2c151818f122e18a430b8259038613dc0a44259883a109c15e8423051618e416982588987) (q (ReplayFast.packedGroup 6 0x19142924dcd9b461f223fec6470ff92c9614d829d0c5234fa528c5d314a12c7e17980d302112aae5558b250ed22c7a6e5cb1702f627aa6c5c7690eea2c4a536cd8b1b9629b435a8adc9b971ac43578a609b8b0e2c1114dc18c22135a6dcc5ef0f0a1f1a6d1c3fd07e60a7a6c5cae5164a1acc53b497387ea25ca6c1c3fd15f936063c58d7d8f1e1b543d74a518ee229443d649e38352278a6b5c4b12632118c2338bdd8bd62f726b1c5f71c2127d605d80b913e934fe00c82b5125e34ac69f822a9ac3391c3ce4d45800e0a7414d8227045634c41e28d449a7f0f1469f4d53875a068a6a4c29d053635161f78d3f85e2109a69ec5d50f3d34d645a843e9a6308ac1c182269a5f005c14082289a5b11dc21e4d2b856a00644978383045534a62fb81ec90e300bc4384d17802e09c468b4d1f8f26347a692c745151d347e52a89e90102268268ed3190b8e135a68bc227079a08a2684c55302a1341e139864f044e33de003824c99e300bc2334cef85660a72528c3cb053913561e2829c89a3135430e84d0948f29445648a470d3e2b2a528ca510d421a7452a4a5194a21a8c58f4ce987920292403c043087a201c45e4ce788e210f257ec5f90f952a2654787130e222a22547ca8f15fa1c5c5964ce5816e2692670c389029533760108277048d336e32a8e1299b30564021405f8b0e017a65dc67b052532a611f829b194e25d417c8426994f0a7c1e3829a99230b34647c2fb053532362fc87c899170e64640c19d18db0f4c14e4c538406081401a8375115322a41314c5184f638a2621c52106021b3a61ec73310752ff65fe931898531ecc38e4bfd805e12c44388bdd8af216ea5ecc4e309552f561d6878b0f1e0a7436a8c9087370e6c14e4b8f96122c943ba8aaa96d722dc46c938a96cf28943b48a2895c319540178ae096470a6c1f68af986fa26a2570c24b06fa0a7c1f689b5936a0a7a567c5f703dd2b3630885fb0bfa1eb45728ad90ece2b824edc2d1052d26e6168829e936b0a6c4d4c2f7078e109a4bec527087d25e6139864f0d0525d6123897387da0a7a499c2af053524b601388ce91a3189c30c820103f607f40ff8203040a24b4004800d022604444688f631e363e1c79e8b911d6e06a44d489c702b204a40e38e8113b63ba40318557089e037a468c62703f607f431081ff0406238c499897311a23c5c7af8ee7038e271c4d581170a66283a4b9cf37120239e2499c8e3040207f410189331e6e3cd47898edf172225d4754493391c607ec0ff820311a23c5c7af89331dcd240610081ff00422402496c20103fa081448b892d172225e44dc89b514be25f45668e8113a6005c4b98012959b08040ff8259120239e252fceb704b23aa24bec20103fa0814074897d13a6096478981a91e69274e7b181a91e3526d648b892d03fa08045c889791372189c0fd862b03fe081452f8f631e363adc79e8ee9136a06a40a680df006626a44be803713a6113c2474a5f91c628ee12c8ede937307f41008b9103f607fc10288d11ec63c6c75b81a91352271c0ac81c7136923460fe8201172207fc47188d11203005c48049b583fa08147b18f1b1dd23a040d4801712e64a6a4bcc20103f607f40ff820512f23d8c78d8eb7035226a44be89c7136a3cf40ac81c71d02007477449b5801e001c012805b1dd203a47404979840207f4013802b0042234476f8f131e6a3aa473c8975835203a44be48d1840207fc4688f151cfa3b8c756815901d225e2468c1fd03fe23447518e711db606a40ac89a891a307ec0fe81c7138e234473681a91ce923460fd81ff038e26ac46881591d4924b648b81fb03fe080c1028f871e2e3d7c4968027005600847738f371cfe24ce0e38159135524b64968203122e3d7c1028f8703f6004c471825912ea3b9c0e38f36925b080c48b8f5f1e2e08147c3842103f607f420d8425082607fc00388e31dce096479b81c7138e26ac0d481591d62005473f425983f607fc12c491783f607f4485c3a703392406138806091c708040fd88ce91a308040fd81c701d22602467c2d301b91c063288700916712dc22048b184aa08cc6a488669147144c17a9364910311bc3338ceb25fe2442438c65508c521262fb81e8904b17cc215481d8dba0c720cdc3f10be2066c0f548138d26164c25547ef88664af23f4c33706311f8636e831a8fbb03f400a8141014e1f6e1e993708fb304343ebc2f305351f363948d648f7315ec3af47b78aee1562306c6050c1618343b483df1bb51ed61c588a28f2f0f641b39362827b04f40b74777853e0a6c1e382f905791dc61ea87ac8edf1dbc041808716d51dbe5fe808516951dae180810c8e7f1b5c19a83188ce716240b7466d8ce619b2396c0150f3d1c06016855308cd1aae6be81608c5b16243b041538c8a08920a7c14f001a054a314c29b07de0a72312c9b9136a10e44de461f815a029c17c810a8c2f204441780c7195204d2023c0471ba117960238d168b77011c412458d808e22c22b3c04726d510ae023862c884f011c2154423802a00940b4818e815f1f8421f405d9c164c0c150891f05360afc64140498e2e1afa023c049008e10dc02e80af25c910562c58d24838712dc048c4d90961011e0488049086e017405787dd0fb6187c30b8427084610540e180470db6163416b829b053e258418a85a72632) (ReplayFast.packedGroup 6 0x3d0412c8627084207f43108425051239ac5fb40b5800e002410c8019002a14ec0fd81ff147600d40c08117087e22d4940833f1cf2052c19e8b7b016a2eec93d8e80867f086400380090032005429d8a3b006a0cfc7408b7b177708040fd8bbb03f607f4602433f8302001c00482190032005429d8115022e10fc45e886503b20efc45a928114760ba401a837503f607f45bd80b5067e3016039890b1cf90cfe72e81f101e62f4c205833f24f502d610081fb057e02d4601c0dd1ce12cfe210841b0db6192c18d833b0c861d343414181800e002410c8019002a28ec01a853b167e189c0fe862103020c0c60281190a6630920c0c1fb03fa2f940ce8c111cfa06045bd4bbb919e39c25bdc42f11a208040fe80050fbe34ec45e92c7096e10fc055811916e30a840ec4b3f83fa07ec5f281ff0296302c0938e78947710bc29d88d1084207ec0fe842503fe3a7c69a8be517ee0a24149864f147608e40a58c0b024e1f7c0598c6b1dbd297e36b831a947707f40fd8be50402037460180b71ce2056451d453b884208040fd81fd084a07fc73f8159006a3cdc0a5853b17ca2fdc144823901ba1edc601453b83fe07ec73f81591e6e052c01a84210402109408a853b196e3174144823901ba344c3dbc0b71dcd14ee0ff81fb029610840fe842504b20c0c144819d198a31240bc8f5e8433108410081fb03fa106c21284131d761edc29d8b5917ca2eec6248ea5022a3a7c62e82191d6114ee3db8ebb085e00244688421040207ec0fe841b084a104c752853b071e297c0ce8b4b1ca23ab45dd8e6d0302005c73d87de8a773a943db820103fa14ec5a58b7b167e04545b9830316e114ee75287b71d76108420d8425082635745dd8e731d6e14ec7428e51067a39b4118801710ce39ee69a8eb09ce71edc5dd8ea51d761084100841b084a104c0ff8e731cda24040348eb11d3e39ec11c8e849ce708b47528e730f6d34d695792c7087e04641074bbb840207fc128803500d239b23dbc1ff03fa1edc5cf4a5f801207ec0fe838f02f2067475647b78a762cfc0ff8bbf04022cf40fd8ba71aba2eec121822d0012001c30c825914be0d6c76a8e8f0f6e34d2747c1ff179611942a28ebe9a6b08040ff853b167e2efc59e81fb174e35745dd823900d23aec5e48ea50a4e046c749801a967f14ec00480070c4e186410081fb03fe0cf40a58ea91a6a0944034824d1cda194c32a8ed50aba3afc2a28b3f006a2f2a69ac007001207fc0fd833d02963aa4747853b1d763a6c13882191cda3a940ac8043177a200c08d8d349d3707fc0fd853b1d7610bc46884210402106c21284131d623a9474f8b3d174e333c5e4811b041e218c3f680b31d363a8a74fc117022a136a74dc00711c53a3e0fd81ff1892049c5d7453b8a763a926aec007040207ec747453b8a76357410081ff00d2006c75d8ccf1792149c08d8e939da20cdc5de4ccf8c4e1884299453b9aba08040ff80691cda006c3138621022e045429d8035199d14ee31382010c422e0c5b883370a753a2e10081ff19722efc01a8b729abb3adc0058009000e10840fd841b084a07fc7528d5d067a052c75483411daa1b6c18d8219051621e419d4d5d84a2001c10081fb03fe357459e8ba71d163a3e15f80b701ba3a8a745cebb0842106c21284131d1639b400b8eb1046221bc433939f258e10fc08d820e9d17010c9c182309abb094475d86270842106c31084250826045c08a84db1d6208642998d5c9ca300cc75d8421040207f421281ff16962e7c01a8bf71cf60afc742833d04720a2475b821904623a94602886f02323942742c1ff03fa2e7c0fd8be50012001c0a58c0b024e3aa273dc1fd03f62f941008b4b000e037460180b71d4539ce004800702b2297a737c627084207f420d8621084a104c0ff8ebd1f523a0c00c8f8b05123c7c12a8bf7175e39ae08b8ccf8a66333a733c47708de3a1a732c6dd072e1e22731c37f04992c7e28a8b1e9cb741e4841846f20fd394e1c1837b0499383e29384770e8a10fc70786689c97078c65f810f1c930674723c5cb0f3d390e244802308c51bbe33f86810b0a0e1c37786db0eb92d7686781c722412cfe5ae8127167d3796272846f19d5157e3488de482c70de42ba8163278a03e22adc55f0c26156a71fc0b707ce078271ec37d05e208e41484e3b86f21d1a717c5fd03dd389621784332439388e2bf857708c90b0631b82c09c37184430e84f68577172c2d342b985720aec2134e1387f217d439987ca9c1f4e7c4884da989da12c2368c6d11b524d92451c2f511461b444384e0985de109a702c65326691d662bd875886bf00ac1af824e9c07149c21f81211c0320b445e4dff8a3e042a6fec5ed09f137ee28c8e149beb193c1264df38bae4dc26f7c24d07ea379e1bd80469a17342c4934de3856a0a726f0c7a90f5e18442e487cb0f1d350624b8464971f174c3d64ae587fe17f40f64add95562e3c530c5c90f5928263618adc93eb145c99d84d6932711c46a04987930e28244fa8980930f29844c380bf1325298605b89f514c12a761578de094670a7414f82b3055e275e16884269377264c54e8ae513ae2b7451989bb03f20bb41da87cf18a533de32782730c8a0e1c1c08cf704513786159864f04e6191414a8da70492001c1f6822906f6109a592c2b51649376e28986ca9ba3))) (q (ReplayFast.packedGroup 6 0x172c0e04d5d814634f2689c3870df61d82688c2f90219333e0398004998b08140024c3d8d2201d461e4cb788ca144423346998d321bb264bc4b31047143c98c413f904615f409f840f02dd317623b8261195e199c47f885c987b10cc27192bc981723742554c058bfa1f1a5e8c3370dae1c2a5e6c2d5059e109a5e4c703070e1c2a5e3c113063a0dec18f48358c261854233883508c12be61f6822b15f235e25e1c07709ba34349588812977b0a7c3c782d50f95127621e849d19d52eee344939c977320a44304bb1802a4a6a20ec42f08392e7e3c6878907fa20ea5c6d31507520a7417786dd26322dec3c7842715fa2e2e1a78b8786620c625bdc40d074a368c6c04b73a51604e46414b658012029a59fc2a504192cf60ec92fb24f528ee1ad8d74936f09747b14991932201b40398eac93233a8c0378ee2922f0cdc6bc4571857e15c2485c06900c6005c14548f18c4218ac30c86271c0e01e400a84971ce2233e23b80ae816b08040ff8015016a018a42ac6891c15214e0fd81ff1b12325c0938bd0909f190c45d484d85ae4c52423c53d029920b60a5814f0d5700b42aa4603804a037a2e0c20103f64bf2283cbaf02523122204c627040218ac0ff848d00d106de0db842108361094209833f00de371a203c20103f6100601484ed01bd02d60118627040218ac0ff848d016a01a20dbc1b71df601cc19fcf6f04bb044c48b41d38f26149c19386ec836f074c0db41df9d063e2c4588fa883a708040fe80790c4e18ac7ea81d3014e36a400a848f1fda06cc74641d3840207f47ea8b911f2a02f41698fb303a6077c150843703f612dc25680a101be4a6c0148e8d1fda11c410cc2551abd074e10081fb03fa002400681d3014d08267b484711cf9077e10081fb03fa0294055800703a712b406f41b7a00a06dc03a8efa836f060430c820103f607f431581b709e2037c003800d014e074c760806f122e3daa0e9c07100ee245c75641b78302108410081fb08361094209802901ba238c802807100ee371c210820103f607f421281ff172202ac05382a1052a002400a819d1cfa0a247b28f631ebe3ddc12a84b916ca2ec401b8d5e836711c405741818c56188426640f79cf2095479b40f58f26352a05ec20103f607f406e80e3000e12b405340b5884210941498021051502be10081fd03fe02bc5a58b3d016a045c6678b82816b08040fd80af16b207fc59e81fd1696086400a80190012001c210841b084a104c73a8e5f1e3e3c6407b80f5199e02f45c18f130b7a15bc0a58181036e02d40ee8f150bd206740d98b8c816b08044c881fb16b207fc59e81fd169607c40bb80b517760dd412e83bb02c206e62f382c4836f214c42a93110bce06e4203816083671ccc6dc41818802100c35581b881eb08040fd8b5903fa2d2c0cf8b8702f63c5205ec0070842086420d8413084a006478c80151cea02bc78f80bd04aa3c7412e820103f62d640ff8b3d02b6397c4c881fd169607c46678b830b7a06045dd83bb0372213c20581d301e906060fe8201015e2d2c003800901ee333c5c185bd082607ec5ac81ff167a049c5b981770366211c6fc8181187a2e342f483eb03bd060600481fd03f6086410080af16b22d2c0bb8f15033a005473a841b0842006421284131e32001c78f80bd04ba07fc59e815b0c42074c47883ad0f5a2e2a05ec20103f62d640ff8b3d024e2dcc20d8421084a104c78c8b63016a0a2411c80dd16de02f476d40f7840207ec5ac81ff167a05345c281291e2503d64678eda816b10bc468820103fa1f7c69d92c7096e2dec10640af815e3c92059c3c30f3902be10c8015000e189c30c820103f618ac31081ff016a2e9c05780b301ea39bc4678e0681eb07fc0fd80b5174e07f45cf8219015e05dc00c800901ea242c7af40f583fe07ec05a8ba703fa2e7c10c80af02ee005400480f5122e39f207ac1ff03f602d45d381fd173e08640578177016600240c0819f033a03d42de811b177a0c0c5df83e304120efc17281b7108e21346fc87f903be180c07b420983fe07ec05a8ba7177a086400c8303177e0f8c0038009067e07f45cf80af02ee02cc2098bb903b2028442e8bc71006141c021840904a2098412a85e30bd22f2c5e6853b1b722cfc7db40f5887e22d445e8803105a010c09082e9077608245dc80a1178e170428381b701ea03da0c0c1fb03fe02d45d381fd173e086405781771edd02be0ff81fb174e07f45cf89b7002a00640048007030228ec0ce8bc302f202ba51dc0070012006400a800b147502be7af88d1015e2eea51dc18103fe07f45cf89b711a20cfc51d80af823602ba51dc421083610940ff8bbd06761b5c1818a3b1e6e39e45e482890526193c6884bc98842106c212841303fe2ebc13082551bba37d479e4a3b83fe2efc0fd8ba7136e23440968bcb0fbe20049638a3b04a22eec73f853b1f0e096c1a08f9b167e3e8a29dc53b04992eee46887df258e08040fe8d3b03b212dc5bdc2a1015528ee021820f1cfd14ee31386190ca619542ae418183fe26dc4688e831f16060419f8f410fbe2004021825104aa09847d48fdb0c9e093419e8cf30a7a11947e5854506b63f8a19fc1ff03fa2e7c0fd814b199e2f2408d8303177906060ff81fb174e07f45cf819d178605e47b240b58432005400c8009000e02d47418159006a) (q (ReplayFast.packedGroup 6 0x2f4c2b985e6847b1b7c37a82a30b861e720dcc20116fa0ba41768cc702b636ea0b2c0cd040207ec0f881fd09c208f40bc83b516be0594300860b0c0a15bc2b485730aea324c64a8c87193606e419680ef06e6100c48282e905da313c33c8c988807189c0fd837506e2313c63086fb0f690dce313842103f625c44b487bf0e1e1d7436f86f50f310cb630c84130e461f2a0dcc1fb03fa0f641ef8c690e4a03ba0b2c1fb047a05e41008b5f076a138421081f103fa106c1968c4f006a0ba41ba840301de23cc64c87d50a1a06e41ec8c690e4a326c32e8165278e03ec08a881f18c24d4c43b874b0a021b7c46f416586ea0ba401a81fb03fa106c2128079010206a40c88165057a20e410387fb0a0106e61ba82e9006a102c0dc8bd306e5100e2708375040207ec0bc8b5f05d200d41da81f10c5610943e783df0372102c0d48bd301f614343fc432d83f608f40bc820116be138406681f103fa106c310832d0a5e100c1b5837906e231a464d8c6102b63264286872501de1eec3878729192a17843df896f11f619dc3fbc6f70f5d1eee0fd81fd02f21c94077820116be14341da862703e21fdc6b28677193a1e2c36f904b0f3a259c3dd88fa8e4b186420987250f9514be11e817903f6286c0fe852f07b60f641ef8c5918d203bc474c8e9112b1864209889491d308e430c84210836188421284130f5a1ebc38f828b0f961cc449f48958f9623a43e4452f847a05e410081fb16be18ac212852f05da1fe63678c988f331e7464e452f847a05e40f8832d076a229498b8798832b045c0ca8d3b0a5d1e6611e83b5019a0e4a33cc62b084a19e49b245e7806e142c0b28373835203ea196c1fb0faa1f4c64c815b193508f62708421040207ec0f881fd083618842128beb169e0f741b98c3b0f5e1b7c11e86f70dea301c61883b106e204642b78e5f03722fe40ad8c3705da0b142f3889502ca0cb40198037040e32ec61341b9806a0ba40dc8164847b188420d81fd06e630ec3d687af0daa1b7c0fd8beb07ba08045a789e109c218ac2128c3906f215d45d29365186e0bb42868c1d0f320ecc1d88bff180e1bfc320823d17f200d432e874b129a0cdc3fc82bd00f203ea11ec421084a084c145823d053d1e660fe8201169e0bb42ba83790fa61b7c30c81f1082624144a88798983b07f41b98c3b0c42106c606cd7d0f592ea636a878e974b07f4310841b0f5a1ebc36a89e10f1e1c7e30c841310f21f2a1b9c1fb03fa2fac1ee84e1076e0dcc61c83790aea1c7c3c886dd0f1923a636c878c8f3338ec38787ca8e3f07f40fd80cd0c3218ac212841320821c7c3e380ef0f3219649b288e88f3307ec0fe8beb0bd21f441008b4f03e223cc61b82ed0a1a241445789510f321d2a479c62b084a1b3a38fc7d103fa08045a781f10c561c3c38f86590e92254448282e505da2ffc6db8c368e3f033482081fd0c56109447943738f2207f427080cd0c56109438f878b20820dcc479d365206e23a63618c3686e7033482081fd04022d3c0fd8beb11d230dc34e869f06e62ffc3b68ea1006e00d4613867b17f11db6100862b0c4207fc4798ba10cf61db40304ba18402106c21281ff00d2018c1428c0e91e7007400f8f0f038e3d6a474c1fd04022d3c0ff815b0cea2fe403480351d411c7e3c886270c321084209871f0f8e1d7436a878c8e3f1e440fd81fd17d6138406681ff0e3e1c943918c0d029e049c3c68f5a819b186420987630f9203322a4c8f311d215225cec20103f62d5c1768c7a954f07ec0fe8c7d02f63072025c1fb03fa012a3d0c1fb03fa07fc5ce817b17491d9659481a902c119de0bc85c3193913860fd81fd03fe2ea40bc8ba0868f1f4c1bc85750f7a1d220adc62b084a19dc9b240cd8c42106c3b187ad03f607f407780cd1d3630646df85c3078631e42f483eb03fe2f141008b7d0f9e18640f8862b084a1b3c6dd86b105da143435784e11b560d1c27884f701621d9447a88ab115e1fe46fc80f902b607823b2c5690ae636cc2278d9c868f188420d87630f5a033474d862b084a1b3c6dd86af04022df417686b10f6607ec63c81fd183236fc2e183c30eca17a41f581ff178a1f3c0f884131c8a1b7c55382d7045a1e8466382391ae2049c1b588a5261e0d1a3d0c2ed006a0dd4482892112d21b0c3d04aa784022df431584250d9e36ec17681fd18320f0c55481ff178a07ec63c8aa711a207c4058840705a633fc6b88ea90d862e043f9927b1f6e21e47e14e458c42106c3b187ad019a3a6c6d5820116fa18ac21286cf1b760bb40fd8c7903fa30646df83c30eca17a41f581ff178a2a9c3e788d10c3207c474f84f901620b4c67f8d711d521e4c5c08e451f7d3aa67fa903d1f7632d4094835d1ea133fe093836b19fe078274fc1fb084a104c0ff84ed05ae3aa43c9903d1e06071c74f8f509d5307ec0ff90451e0e071c7aa8e9f8aa60d840a740cd83f607f43ba876901993a6e0fd81fd0ece012e0258c7e9d2733144648cea9d1f0934033868306fe19ca742ce23085539ee08d84409ce70ff416b86530f9539be17782bc9cdb172c9b84b5d96ba446a3edc5cb0fb539ae08881130bf607ac206840f07ee0fc419d83189cbb462c0e390ee9ca310bc83c4e07872a0a726fac42f2455350665b8d4092cb10c423789649b730b4c1254d89851a0a4c1be8c6a9af3) (ReplayFast.packedGroup 6 0x15cc2ba8be917ca2fbc3ae86710e4219020b1c1fb03fe07f45cc862703e222ac457896b06d60de43df8be117de1c3c6b2415b8c42106c3d7889481b302cc0fe81610096061410081fb02fe2d0c4798bed0a1a0bb43ea81ff173203340f886df01b22fc42da83b70f3a259c47d856f0ad215d45f38be917de1bec1968bdf01de0dc430640d983fa0584025818503f605fc4e5841b0c421eb436a80d90dfe190206cc62108361eb405981fd02c2012c0c281fb02fe23cc5f68d8103fa07ec5ef862108361eb436a8201168614344e581ff173218640f884130f961c3c32086f10de62f9c5f785b102323cb4361834681670584025818503fa07ec0bf89cb0c32106c31084130bb617745f480ef0f961f24399872b0e5e19043c687af0dfe0c62025c20103f618ac212816316ae012c28686cf18f5012e31584250d9e05840fd81fd02c62f8c02580ef02fa27fc4688c7b0fda1ab2025c1610f4202cc553857506f2056c0fd81fd02c62f8c0be85b713fe0334468861903e2106c3158621084a104c06c88fb129e259c36787cb18f61c3c3a386df0f5e012c2cb86952551059634692a881b305840598aa703f607f40b18be30b6e1e842ed8c770aea07ec0fe8be31402186420d862108261f2c3e4870f0e5e1cac3c686410f5e1bfc36f86fd18b638ec63a81150a5902ce0ad81fb02c605840fe816501b202cc2ed85dd18ee0cb4077415b83f6058c50081fd083618ac31084250faa1f3c3e88c7b01de31fc9b2871f0f5d03660fd816303fa2f8c0b087a1019a189c210856f0ad215cc63a8c7718de0cb4077815b173a05c406c875f0ec2344c39486f518b6318c02583bd022a0dc41f288fc81b3056c5ce81fb18f60cb40b2820116ae186420d862b0c42109420981ff0cb219ec623803506ea03ec40f887704d209ac11682070d621abc62a8c7305ae113c06c84f1053a360425982bd1d420284030417183f608045ab81fd17c618ac31080790106135c638415b8c5610940ad416583f608045ab862b084a14342858c7b18de056e33a9364816705840fd81fd02c62f8c2db820116ae1e840f8862b084a23ec456860f12ce4c449a482ad107a02cc63d936502b619d46238c6f05d20dd42f340b382c207ec0fe816317c605f42db820116ae1e84066841b0c56188417680b30dbe1ebc02585970d3a1a7c638819102ca316c35c807909ad05960fd820116ae108420d816500f203ec01a833b0426311a0b2c62b0c42135a059c1fb04022d5c0fe8be313fe234420d8621016631fc3d786f50dee31d462d83710776179c0ca416382ca188420d8c0d040207f40b0817b169223cc60d850d05da07ec0b280ef0f9e058c2ef87a1019a07c4025878b0b6a410434f869d0d862fec609903702e22a9c1bc8575115e23ec3cd894f0e9505c610081fd16921db47508037006a304433d8bf482cb07f40b0817b0c5610940b286cf183505960b0817b03fa06bc600816304022d242ef87a10c32106c31084130f961f240b8870f0db22a9c2ba81ad0b6a307c3d786df02ca38ec3978731128a305c6048df9025a38fa0d7c16302c2177c0bd87a10c3207f420d8621084a104c3e587c90e1e1b640b88aa70aea06b42da8c1f0f5e1b7c0b28e3b0e5e39cc3988945182e02c46048df9025a07820d6c1610f4215d41bc820103fa05ec5a4850d0faa177c0f8841b0c4223ec4a787470dbe06ae3d7878c82e3186420987cb040207f40bd8b490a1a0bb43ea85df0f4210840fd81f10836188421281ff0e4a0cb4604814f182e049c1b58f510ad21b0c6ee874d0f5e3d546d7804a82cb07f44e8841b0c4216d42d88c1f182a1bc43d74163840207f40b0817b169227443d081fb080a0fac0e681c907ce0f8c0778c01181223cc3928c1b154e14340b1803511d22fd20b0c1650c56109411e81ff02ca2f140dc8dbd0aea0de41b98aa903fa30641008b7d03f631e421081f10836188421282ed0a1a05c415187ad0f5e1b540d6816107760efc0d581af1ab634049e386ff006600d46638213172a4ccc14941ad955207fc5e2820116fa07ec63c81fd07d607340e483e707c603bc0b18d1b1ae21c7c01980351c7a331a0b0c1cb0a1a0bb4457840b035a06c45e98f791652071c0b041cb85da072a0b8c2ed0aea0de41e18171039707440e781cb08162f4c7bc876482e30f0c2e1850d05da15d41bc88af0c1e07340e482ad165206a40b841b986e605940ff8bc503fa30641008b7d03f631e40668627084207c420d862109c206e41ba836b06e2331c6b88d5b02b61c946dd80ef0a1a17a420187af0eba1ed4151870f1b3a170c2b98456880707fc5e281fd183207ec63c81f10dbe1bec37b8db1054616f42b78d6086e7059431584250faa08f63678dba8373059428084e1037207fc5e281fd183208045be81fb18f20334313842103e2106c310842508164d8c1628bd31ef20dcc9d488771b3a100c663803510fa36c411e87af0ec20a8c32c86750b86165c1358dbb040e143434f80fb1a0201e415e440382ca140427081b904022df4066815b080614346dd450183f631e40fe83eb07c603bc3928d7089c307f40b28c1903f631e420d862107760f0c6ad87f70545100e0ff8bc503fa30641008b7d03f631e431381f108164d8c7bc93a906e636743da823d1b6216f42b78117115e072c0b043739ef2)))) (q (q (ReplayFast.packedGroup 6 0x80c4eb8d55096e12c4606c4d919d64a3c6b749d793ae4442604c4b71aa9301e45c90fe980b10c48814c01a6e2028c6004099a6e20264600c5cb09652ffe0b5816f0b0e01925fec2b71c0d2fee1fa82d697f3184430d855697eb029405485d526e12fc6158829c97df189c2ab4bed8a7a179a4bac02f0bc209ec714824d0ade25d25f5c4d506752fa63488b8097cf1f3421584e709612f9631c8ea697c712e46c24be1a22212e48834bdf8a1e13325e8c637073a0c7c1fa829e978b4c6425885eb0b8e169a5d2c4eb0f992e760528ccb01592e2e00680090912019a5a4c4b90ee1136e23b826109b525c60fe8201014925a61e783cd169210641e783cd0216029247cc4b10bda169a3dec96927391e661ad82488ef7094410747498c6a00341848e53053a0f3419d46ed8c3a13e226ac3cd09a91bae1ce897088a707cc22945bf8f261dea129c203085e10749ce8633258e4abc47c8799041e10fc37586ed0a8a14fc2a0825308d61d242df87bc96fb0fd40234b739192112a5b6c07709722d7e2388770920b1a344824b57853a2d5c57c84cd01592d5e14e8af9169302b428d80a4961b0fb421347cd89921f3257ec3ed07de336a57cc3c926e12b861e58df295bb15148794825a632325c412435180560d44670824c959b00841264aa98be207a2553d0e309ba4382500c46f09ba22524ffc68b0d4527861fd81ee93af4e7c4e5c6890c6525d6227897513952746179810a9397113c690868692f30ff43e4497585ea1a1a4b8c39512e20b342134971872a0a6c158842692df18d414f829b0496093c13c8973135125ae348863292d34b1c95788f9041e10fc33086ea92cf18dc31a873d0e7215f42fa855692a30d6c39e494f86b20cb24a6c6710e7922e63da88b892970bcc16b4945885e080c482c077255123f61a08c2891f7080c5c0886504aa343c430889691e701dc37a48e98b3212ca46fc863041d22e6876911311be22e23f4d2810fd1237e344911091734444351832721a522be2e285cd096522b603b8004912b387c21f487d802a016a43dc2551a1e08cc430c2a11b1d20f626c85e08f334bfc9cf87989073008c2448464903f2374254481b874e252a409c5530a7300b423245378a72186c29b469b80ee1f7a34cc68d0972107234bc6a30d2e110445e88b910ca243434c81d88d2f1a6c34b81d90fee1bb2351c203085e241c5c0841d121a219437686a303b11ffe9cf89628ff31bd45c047f7921a21823fac68d09724e923f4c2bf1dc91f663ec86930d16442a3ecd10d0d1a44621cdc2b707351f36265842a8f7f0a7415b842726ce18843ddc5a700951ed68698527222514c670685308f43184c2d3479d8a4e0c9c2178907170210744148865096e03260918bc1034e03223ccc44103861132229c7cf08a51e5e0fb8cfe8f0b1a245b9477f840232a23b8c42f1a751bbe31d86ee8edb1d8c56e476b80ea32ca3b2c1f918a51d2e3b18acc88931a2422447478c9a375a395c68d19f1100e2e684028e53191c57c472187621e5a38fc3ef1a7d1bf65fe85e68df7080c3f645738ae621ea0eac3e303a91bde21787fe8deb10c466246f385a225d2378cd110fb11ae65708cda8d5b0b34499418f802a063a34ac43116ed03d632580f48cf3009c6dc428f8c8e2f42146c28f083e0a32160c009058119de36b8b8a827b0dfc09e46758c8a341a12cc11104b119ce03b88128c5b19144bc460d8dae1fa2305c3fd0f9518163268d9283e300ac0f841d1822207420dcc3f3037118061e98d5c8bcf195467845e18c9a390a2e1c3ff180916f61ff8e2e8b63195458645ad886238922d5c5850f69165e1c6862c8adf15ec3e645698a421daa297c38d0ce514b62e987708a0300ac69b44e18bae206a136c24d049e09bc13689d688af0e54199831888170e240b744058a2a0422201c5330c46135a1e1c3d506f3173c3d64373886a1954320437189ca0b1c65a4347872a2f32196c11106350a8e2d686110b5509ae2a2844a84d30b1c96b86890d7e08f609c886a83e3194c1b0824e83a31b6c1ae831a839f1b5c38441cd8b921eaa0e5c3cb0efe1eaa0e4c1f706e24d8a0dcc785036b17bc3e441b18d863d420d7d2c9035b209c3ef419591f21bb20c8c78d0f161b6457e417f840207f45b6808317fd05c6209842525b5058e3158621086e13320b0cf650c4e18ac104815b891e02ba07ac6430e9a19f2077c0350369012e0fd81fd0342012c21284210836104c6e140d98d863352066c68b01e902ce7b58f7709723d92025c1fb03fa0584025818502fe23cc5f689cb03fe2e6430c841301b2056c05987cb0e5e21e4398814f17d22f840958f510d863d32059c15b0dbe036405981fd02c2012c0c2820103f605fc5a188f317da143417687d503fe2e644e480cd11a207c420d862101de36041ef87ad20822fc436185b5076e1e7481b896712d2193c32688fb120a3f1c80085690ae60dd41b587f482b7036431d80b303fa05840258185040207ec0bf8b4311e62fb428682ed0faa07fc5cc80cd0c4e108420d86210f5e056c5f8878d01de16d41db904107be1b0c0b190370aea192c3ae8bee81b302cc0fe81610096061410081fb02fe2d0c4798bed0a1a0bb43ea89cb03fe2e6406686270842106c31080d90f5e2fc42da83b702b603bc3c583df20821b0c81b81630ad2) (q (ReplayFast.packedGroup 6 0x98423a8c271006201442e88b5122232bc603843c96ef044c8f29189182e41ac8f491d923d601dc23a8b4892730444218811316ee080c61b893922fa454488f905d00ee1f7c957897d22d524e60888b77186e303426e8938981b044461b843109ba303261bd255227e30dc8404b77a3ca13745bb497d88e225f262ac077169105b62be816c989f4a3c6864c479836184430a8b35899a1f724e5c0fd001a00244e54807807e044c08884d9189e190c4038b7704062cd46238b6d08ea33ac45f8c3b255e44ec6d291429877080c61d915122d645ec03b872a96db46e49158b6d24b9311e89f8c4722ed2cd6840908320f22cd48424c4f89b210c401f811302222edc5bb8203181a313c49c917d22a2447c03b87ed256a218c46c8bc10ce60a845ef91809273080c21881131272448c45688c9227630162388cea927305640898939237646f48d084b912cd24e6101843100ee22b43f688dd117a218c3398939245e48cc6028bc0927311c421f893918a7149c9324c4fa4aa44fc61bd177064e056461b9224988f494461dc4751c62309a61bc4711c053036101811320b2421c840906300ee22b43f688dd10c619cc5e0908b180b0a845efc3a905392dde08991e52312305c5bb906a976f00fc089880696ef10c445688c919d611c48ec4b358972389a4e5c18f0817102c0324807888e2f7c3ee44478c221874278403f822604444e5803f227a45d422393190962487c3a884b720fe05644b392450c86490423b8261100d259e193852702421efe70084408e9f2ffc0304447807e13bc4e582030226002492184470c8630dc920921f0d861d3c25985a70f7e172c07e80ad20fe0a8462e474fa43e10bc321924124861a2426c874e888f00fc89e89cb243e49149218689088d1d460068c3a888f080c004879c81ff11c444a403f9396044c088800d007e03fc98c84b1181a44ec8b584cb0b4e17c458d80e501be47fc15f80e701fa41e412a815904664e0c01e40ff807e10c44e582030c6a136427484470c8630dc365922b245a48cc34586c301fe12cc3a7c4b700b908f635d823d1dc903fe088916b227648ac27781130b4e1efc30d80fd01fe41e40b68d8904c205645db47378cb21922223cb3509b200fc21889cb04060444919868f088e4c0c9478b7722d5111e01f8b35246618dc73589cb0c921a3c59a84ef0862080c6028fd5245a47fc62988fb09661d4483c403f8862272c1018113001a18dc31a803f263212c4606858b096e132c5288bc50b4e184c2f885ef0a662c6c06f80fd01360a741c78309061e1d0422386430e0e1d0c331846f1aaa22d447f866904ae09848384663a4c62a6493044478862080c1298a99040600246234253886249bc93588c724cd00fe21889cb0406044431a84d904a630dc01f846f0e6e1a3c3a79303251e23fc48f8695088e198c8bd474f88de13bc26c81130222002431b863519d622fc96392af1aaa12dc25985a70f7e2fe42e580fd01a602b414f82a1061e06e4657874121111cde93486c31102094412b8679242d00fe3218c3709b210c4101811122f2498c347803f199a498201fc643022245e48a09017186e13bc0068737117e2004957803f0f7e12cc25b8a510f9a1104673843d0e9e148c84184690e0e063c18289668f7f044c00484ad0b4e172c053403f81ce03f48418471007d1cde26c86370c6a1134675853d08d211c472d818f0a5e1cdc4b342538c92196462786371cd6136421889cb0406044432482530d1e4c0c3df928f0d2a447a3dfc4310406044400493030f3a4a3c34a917c84a730143b184ef0862080c129914322663c943458c5311f612cc82c87518f7e1f32129cc0502221d449329021203a45ec9088527064e1a3c12947518ec613bc101868b18a61d4425947bf8226003400480fd0916037403282d5059e0a1c1a387be8ea313642188203001218dc31a93030f3a4a3c812926b089a1f3429e87510e7a1cde39b83571919314e3b184ef0862044c08880090c6e18d42c584ad0b4e2fe42e580a701a60a7c1c7830f03721d04463926a989f272c1018009166a311e936926922921a243ce4b358226002431b839b07524c5414e80d31802029c2568b350f1930ee07e8c1b0be2037a606c4b1181a4c6261cc35b18d530de089800907360ea498a829d01a6300405384cb095a012c5c64c3190c21aa260dc00d1835256e4ad86a8984f11d41308cd88193002419380c8981b16740898111001a3032602c00d11c630124e5c9cb23bd30361d4931505aa0a740f5809b01bd272e60b811122b610c47ca8c2723d2272c8ec91eb08de303425884b7087a22d49cf928f0c6609ac34591ef183e47c2606c4311819309e32189cb9396476260bc635040a305c8e649cb8c9244a48f6852708623e548f58c27096212dc220939f180a473410289ca980b00346024c27a3d644a48f6852708620034004863709b239ac44a846908e21a2483580fd01ba019415f825104f6225c8e64c1f87360ea498a8677179930761ad824e983703f49608c1981be0fec0f54c178c120c3c6354c0585a625ba4ebc113180a275c876820321ca441c03b8165222130566f08d749827368445b4c098d8611bc68c8881122213649cf8c090961304623792c7255e23dc1068d55180f1a8433349d7980e190c87690ff180a440c887846f2222) (ReplayFast.packedGroup 6 0x34004909b0a4e25f41938ed9024210fc8288d1b84a2055c68d4c7fa2aa190c8a9407d9ae201f46c9806f040610c463f87ed10c6044488f8cf922f5364e088811322a131fe03e8c7f0ccd363e8be864322f13626088909e987730ec62c4d7da42231cc888407d80fa35c42188d610cb2080c221800d0012044c89d91a1245a06a403782a50fc64ad43ef880310164b1c613808f0112083483c84b701ce0944258806500c214442c3848c9ac3080c6ad81132276468491683271ac135c603e8253217935be2fd81ea9ac301bc15292a09abb31cc8ff4d5ba45e190c9154d1b88d2019a649c64324c920168dc8643237902368a28643228101f663f8d1b086201f4431808c80fb080c415939f0fda01bc659832700f9023608984311ab601bc0468527035d023610184310fbe4abc95a880b001a00248a184c5054a1dc4402808d041a11a46494d5ba37633e4659407d8a4e048c03e84409a7f434c63991329a37094c63f90c50646426a643c113215131fe101843118fe321c61d8c7b000a01bc036811321ca316468d4d3ba22631cc9094d37a1ca346e6399194990f31fc10184310226321c63e914500de06a495a92651a27202c663c4c5054a023a643c20304a610c43218c872372497403781a9098a0a946ec4c878c86080c218800d001244948a58cc700de13141528863256a1dc4106880b08d211c46434c7f8406094c08990c72152190c8618c3b18fe31648498d0798e642c210bc21717bd3096152895a835f01bc1018327035d2e0e088811321aa31cc8a6407b8806135c28b851b184a01ec5c14d01898a4bb267fc06f000933e61528bc099e306f41e48c6c99c30afc3c24ccd898a01bc3b84ccb898a3552663c431213a32ee03787ec990f094482d8c87011932ce089912298fb044c8de4c798afe160c0c74c7789b2283c55493188ea31d4498c4c3b88de4bfc9cf8c7891ff4c64461c2bf09b201aa41bcc9b00e6071c26c92b525424c6442082a10b160a741c7818c8cd310c441b42c3858e01aa07fc52301fd094e129922d05861a2415a829b057e378c31484310c6a00244a5830918e6088c6ac91fe8587094c161922f22764764101844308620c9c08881130d3645ac8d084e51935199e088916a8cc71b0c12d8ecb0ccd094e46186450586044c15a8c7511fe0a6c15f8de3071e18a40048971086218dc31a8af91722252c5ef830f06120d1c63980fd01a62f14111838b2632094439e858b18760814119866304a6219c237874511ee19a261dd20f226641c4707921491ff4994322925f08de378c15a800915f22e4405684b7087a22d494788ff1bca34648898c7301fa484c12d90869187044c461918923d6230c16191ed088618dc29b91290a4e044434d915b00e613940e38b77141e39ac56a4c0998ea169a461c1130406081c161844308621924088869b118630248dd914322f613941938c9a983b247c42e4c09840624840398b77886227fe34492a892430c8c89148c38862003481291bd22fa139403582bf058e25bc90948058882339c29390588d2f12dc0644325a5d61fac43184b710520322191c527064e1a5a164c527064e27fa161c64708861a6c08981110c8610c431a800d0586476491591a122d6080c61b8c77119247fc272806b0d2a0afc60e92308587191c221869b0226044432182c323d247ac8ad9189038e01cc2728de510c2230c25b931d18762012161c64708861a6c08981110c8618d40068203058611bc63e91bb09ca379460486891186094412b8b768587080c21891b922f2450480c901509ca31c463e8c9b00d6218c2388323064a0afc16382c905862484657ce77053532a62d0931890c31b0c3448de509ca071c03988bf1186245498e86a910c2031a64dc073193530c642e885f250224246188ee496ef465409c8b76993b38dc1074c9ba54221840354c9980e64aa264ac46f0ee1324e1288c8781ce019263fc46f18fb01cc61b87711192024625b809119d531ee23788c9117a31e667581c31aa931de6388c5898eb002426584b30b9602b2639c00d177131c62188e5498df1a2c9544c698fda3162631c257041d318628c86ca9297002415a8971001a044c187839517ea09b44a54c5b8226453a62cc25710c621bc62ac20d188f21847724c3f857e341261dc0e7018530de2188cce89870d6c2614c2181fa0292606c321041d301e45a928f180313946754bb991c62c8e31a82d318d619e45918608976f09440304b779842320a5b6c6890d1e47da5a4c06313af018423482511abd026600484b30962201428a810b0c3e10640cb809892732be414e480580122014488c0a9014e0f4c6004805801212cc0cb80a68b5b00340048c3e807f044c4eb803f0d3620142d6864323be48f48d5907f243e4904921820300ee11dc5a445ad900a00fc08981110b59237e37d88de916704845dc8ed8900f209c96392af116603222d6c5ad23be48f489e9175235641fc922921f0406056403b83270a4e06b60d68120900b00fc0898111176e311a34dc9d7007e044c0888431100e311c49c864316ee080c402891116da098434d91232276450c03b8c110fbd1a6e23a8261040610c461d8c071006309c021915122d634d434d4c07886222d43f18077093e339c8d049118406418c72d907918aa4212402d13f210245dc928922524a6))) (q (ReplayFast.packedGroup 6 0x1e341508ce298b712e43468635001a361260bc84303192cd615f8616956f13640634aa98c6a282600680751b090176262805c94034c645d284b291af13b42038d6a9187230c35c486180e627fa3abd31902ca12c2332c523085e2eec48a88f7258e1b0c2248665041e10e43a183210d4a1e44383455f9ad6133635c84d919c111ce26282a51c1510ee3ab870682cb12b44388bdd0bcd048631a800d115e388c299407b82ca199c0b281210c8a081c03d81111b2636746b88db322f245dc03b84b90a4e11bc2af843a82cb01ec0b292250226468403b922d0d1a10c423990ff255208146ae44738242059408991a11fae1914915922d00f6489422180b109be11cc10291ff0d5a13d43668a088987186c3118b3482cb0484322820700f605948a18dbb1c064974929852700ee11bc44a843f09be22f437a8d7c82cb0484323864500f6110c0b2868d0972130c29b8a0100ee2aa4237886111ae081469d8527156e2b1428b84cd0c361232554c165140201dc26184b90242081c6d785270882157e45b88d90abd280608984c302ca04843238645237a46e42938a008987059425c868d024219140899141224611bc03b88d70ee2081469f41658242191c322807b0c6e18d40048dbf227e401492a92510a6e149c237843f116a22f4947844b04d614f492b816500de01cc8609107056a378c14d830f06120d1c6e2873c82cb110c218800d000a1bd455b920b09861242090c165024247aa0b2c121245a2aa41018121182e316c2378121088610c47018077115a1dc446484bb19d605948624c5b8862324c605c5270406380c03b81af0fd61f7c9758c0b2189305e0909142981720a496386969553048403d92528243048403e812108622aa43468c0b00ee316c8768c172551316e62d865902422aa403d84430162137c63f8205239a324427a8a0898ff04845548c0b1f2e11cc62dc12122522aa460580770d1a10c46d791d90972149c22092eb116a22dc102881111b247346dc8dd89817044c0909188955301ec09091e490c312e464a454180ee137c61b8c0a8a7f03f400692c101ba0a7c2fd83f103d512f617d86cc88e701dc21887e3102222b446e88c90d1a137c0e38d070ed633ac25380c30a8214fc2398475097a12fc0fc82df01f60ab4307412180f604845548b8310c2316a634c2571aed316e0888c5a970704448b44aa9840610c45c18aa90972364c03b8dbd1b392e0e5548b830406044403b84b9192a363a5c1caa90226044425c868d18fe11bc6aa88d7273e31645c14aa980f61a6e088917682cb137c34d41218406110c218812102ca1b7c32486591552044c6b091a1227642f4193869b09be326a554c1650242080c221843109722184659852725d601d4038803f190d21861018cca82cb04843468203086205940898d5b234222b403b88dd0fc631a440891ff18e636e487f482b8d8608f20b2c121040621840b2807702262012090c689040610c43198b8110564e7c4328dd71c022aa49548c7100de110c01f81209c03080c218863300f6110c9548c7100de00fc85d4aa99bae080c03d8aa911fd375e03d8dbf822646d26b6c6371ad936e603b8635001a002426f81c7094e030c06384b701ce0afc14d829f194e093c12582f7057a0df42b380a69a0f10c426f806a992332443664ce999d22fd2634c43118d1324e649925c999701dc0b24c7791ba157a60cc4311c392dde26287bf8f7e4b22554c07b086218cc9ce8c711822441c12b8c732415134e26992c091ff4944321925490c310c434684b91c390596218816484a704448bc407d8222456a03dc25310c201ec85e811300de468203dc86100fa1914665825311fe01bc6598527022646e4678846f112a136498c84b10b8e01ea47fc86100fa19146658253001a36240898c8721860494039909b08de424c293889509b24c6425885c709ae185428d8c1901c12186129843110c242f49168111022644ec678916b234206a447f90ff18e647fc1028b7691ff02c40e38189138e2aa40f485fb263106260e387eb030e210c1c78189053e162c47f486180fa191466582531c02218463b8d071bae36fc262925c9a0f05d436f82051c1e34fa63bc2532186424c6dc8d0690c338040ba807d0c8a332c36f825318ee218492e8dd72286383e29b8cf11c1921867008c7702ea01f43228ccb0dbe094c2628dbf0a6e33c47068d9d10c24502706c1a90a4e27626dfc07d0c8a332c2188dd71b7d31de058817500fa191466586df04a636248618125038e426c2378dd70a6e149c63b88949c0301f466582530862321c65985271c0613149758e01040a34de0898d369c07044c8dd4e018c8a110445a8113251e37948dc407d80fa44a4129811319e2462485781a900de4764129807d215e332c36f84310a4e14dc4ec92eb098a47aa6ecd1cd18e643b26ebc431000a31ea6dfd1411b7b149c9754da180e642a2665c07d04a636846d78db11b5601bc6dc8cca9b57044c6d54ccb80fa094c6d08db11b5e36ec66588b5251e36f43238de51a7536f6129807d1b4236c46d78dbb199622d494791cd18e637948764dbba4ca191c8f54db98dea31ea6d9d15b0c8e45f26d8d22f0c8e47626d7cdaf23da191492f4daf8c8e190c8f44daba312191c8de4da1a18e191c8574d9d8222447a6b8c11122f525f60888d8e8243) (q (ReplayFast.packedGroup 6 0x1a8e8dc90a90d862bac6c740c99966450c8a080c9038e1a5e3618a1c8a7f023401f8635001a44a47ca8dd923ca46242938d551ad5126e046803f0c6a00346dd8daf035e36ac29f8647204a495424d8d3a8a7f00fc6dd8dab035e36bc0468635001a3e546ec91e5093735ac35c81c709b20afc66543259bb2191c69d41afa39a191c90941ad8d12320a046c07b240e01ec01f91df2486023491e84b90c8a49047f68b231922440c27a84e30d8637c44a584d0811b01ec01f91df0c8a49049218fed1646324488186c300f600fc8ef8647248a044c89e85372356149c5758570807f06b4192808d035e00fc0898125093601dc0388cb321ca321c19385270dee22cc831449b840610bc62d8c0b228506b6192808d035e00fc0898203040e10bc0928d3f064e149c24d80770f7e14fc63990b10dee06b4838453f8dbe22e224dcf6f21ca2c8c8ca4325835e0c9403b808d007e080c2178635001a126c3f68c591c76324a24dc03f040610bc31a800d1afa1a345f1896a864b044c40291bb035e1a3425c8659011a044c8728f6f007e12641018635001a2c8c8ca82570d8636146188071041a321c15087bc807f044c103807b007e46ac89e90bf064a0c9c29387be864b12ec71892430d1a4a7c405880d10be22dc48d8c25087908f63f68324835b05640d641af811a126c70e823d0a4e0c9c36f81130132081c21781250a7e06bc34b910721821bdc45990808d2f1b7c6b088b88a7f1a8c70e81130132358487b8e2f1df62ddc324896f212508f624d808d024a1a5c71781130132080c103842f047a441c92a88ff0c86316412b86c30fda01bc86087bd05423174106908110ba1fa429f47bd822618d40068009053a0a6c5ab83950c3618745fa80fd01a6125c231423d9c5e080c2178635001a358477d8e371ad6095c34486c309b208f234bc49b011a38bc34b86a3a20e4014591920a8d2f1a2469d8d61024243dc77d8e370d721d5c36182bf09b21aec48e92c7122a10ec84984c5054a256a21dc75709d61ae416682d10c6e10ec25b84b30d2e0a8415b829503b2109c190834b06311a5e0898bdf1811126e089808d0132081c03d803f227a42fc0378e5f00f60234103803f217e440c101842f1c62490c1528c6918e6481a04cc07b23561ef4872408d840610bc04c80730fda218c4e5808d0d2e389424d82a11782450a34bc08d040610bc04c80730fbe209c3f688630d4620dc29381af25d61a5c86046a3840610bc04c807313fe450a064d133227e3c94461408d840610bc04c80730fda218c3f181c7139618d40468e250936324c1508c59041a094459a9210811b080c217809900e61fb40648c59011a20dc47f40c9840610bc04c80730fc6333c48981c7139618d400680c9106e494c802920b11fe1ae459a82bf04a201ac6338d18819310bc1018099199e24a44e59143011a44cc89f8f250d721d5c34482bf1a8502664e580c9013236fa064c9cb022638948dd409982263dbc6598635001a35ac26c8099232a0b1c70186890192201419385270d450326344882a813304840898f6f1966081c21780990dbe03240368c8712de192204cc1131ede1ae416682d1057e003431a8d6b09b202c41018637100a46f48dd86c30d121aec493891d0fda4b1c48a806d190e10ec25b8099176e09341288277041e1bac1908318976f044c1a58bfd1b8510ee31a800d1ad613ac35486a505421e4414e8c7506121bac21d8be69397044c101842f00f646ac667807311ba272c5db923c9cbf080c21787df104e1fb4431807b0a4e06bc9758697217d2ede03d924309721a3427184a6939701ec08991ab106e44f237bc6df040e03f437b84b70fba186c324848913951efe25d87be8def149c193800d0012259c37b8157176d396e6b584d9058522ce12a815911651ef66b08dbe8247149c1938203085e1ef2064c527064e080c21787ed0fbe4a849758863104e12dc09180c9010e321a72ac4b90d1a255a11ec23d057e0a6c150820d1c8b4b1c5dd4e4388ee336241bc073040610bc41b8571023606225f1c4b912ad2aa607e8bf4908701dc5f144a383f6079c16886b88937080c039842f0fd6210c0e3829d05360e3c15f818d00d6126c2518aa8966b0034126824b067a2cd2666c203098a30946664c2b835230aa29fc00d00120a6c653853f057a107c17b82f90e9d38fe94a8e569c7712e43468d849c6f443c32191129187230c3ab4e31a48a190c9204957a73e4aec4ab843c9c5f494c6b091109c4b080c711c68d09722aa270fd2551ac2444a70ed13f1ac2434a609cc130881385e101847c9c1f138c0354e018b4212ca62ac25718a91af63d886bc9aab35542b844fb8d1e13ea6ebc06f212131fe31b8c7e9b7b2f7c6de93149b8b2f7c98a91091b7b0a8415f8ecc9b7305644b3496f8c6a00344b78bfd05a20b3470b84269b1f10bc262806d25d5355609280b1038e35545074571885e01cc0e387eb25d6210c25b84b30962162c26c818d0ae201aa6bbc06d2551358631a800d11ad35761638cca929718d415a8de3053618a44a54d558bf607a24add2af087a2454963895a9a1711a4261c4c31395332e3448cca99c703f40534ce1940216742cc8be69997342c6414819903224a2657c257112e2e0415f8865195d326e2de81a092eb25d441c4c9580e61dc263fcbdf0752) (ReplayFast.packedGroup 6 0x395c0368251125e321a461c8d721d91bde34481f10dee19544618205035d230e01f8009085e1ee46df92a900e2321c45ccb25056a25c241bd0e5021e436237bc1f1106e00fc00886f7040a23440899195116f1aa432048b3861a08a2451c00d10bf238c16986b88def1bdc2178dbf15a61a8a37bc03f0022190436d842f273a4abc6df84b9255210f403886f7190d20de0f887b9822646220f8c689106e194432a81f10f7205d432c803f0876217c10288d1164a1b0c67889e32161217e01f842f273a4abc0a28c991df62c942b89092828b00fc00684ed080e36a40a29319164a12dc2e3843d09ae11a430a86230ab211820a2c00d09da101c6d49319164a171c26b85170a3611840a284008f7320dc32886550c7607c432c803f001a10bc8e686c3040a351c64c939d121243b495784ed1b5212dc21e84410d4a11a429185270f2211848f6870b0e060e1c3dc48378d1207c401f842f106e1eee0ba800d16ea235c3dd800111a235ac35c81110d52136415f915b21da212e0e38cca8f77003404686a9062a1b7431086190f7520de0f887e982ea00fc006842f16ea235c3f48697040a234459286d719e242c429b8e0d24251fd666790f68d2f00fc2178c991df61b5c59287b50d2e424a3f4d1cd21da1c061028c98899b0944138842f089211a423b84631d1a13320f8c1f10caa1a2432c803f10be12e4380820511a2473459286c308761344564470190be11f603b847c83e300fc00881f10d161a3432086dd24b11aa6006831305820acc13641f18cb21b0c0f88837000212e401f8011001a190418a829d053e0a8415f86a91096329448d41f1807e0034217939d255e23dc3fa91e503e21fa211ec009056a34ac115830906662f3414b41f180120c3436b86db045249546f6925680bf017c0f8823d0e0217ec708485f8d86196441bd1e5200a05d401f843b164a43042688cf1098a30aa415c4b900ee2352413c43d08d211823fac4b900ee10f4633872a8fd300fc00886408f7b12dc6d446f79b260494006846908ee118c23285f30ab215f40c7811320c510ee36682af05ea0a6a02ed175021e46aa01fc07b007e04448ba803f1b3a00fc6c9811100b908f6380805f01b607c202ec05d0ded048610182571c7d017602e803f0f7a358486c8073024225f4293832716ee427c2938203085e08f2090c7bd024210ea3dfc1a9198d10ee02e82070cb2192401f86c30d12358486c8073040610bc3f688631236333484f891b10c63d2462c843b22c91ef602e8203007e1fa48bb405d807e367402e86f7807e35c202ec11100ba00fc6c9405d807e017403e864504a5017601f807d1b66149c01f805d22ee01dc34684b912c6304c45b858b0b26242437b405d8c8e05d401f8635001a10bc6b086891e9214dc4a58d6b1b1233c426c8e0d00b91bde63f91808abf18dc31a85530e7911ce1fe8c8c813310bc239405f86c2154c02f8812811b3e542af405f849a017c0a7403f811a081401f8647013201ec004842f0dee44f492192450a4e1a5c85f82b51bc62f7c14d830924920afc111868f1ab11a5e2178d008ae301bc4ff403f80f6026401f91de845f0b1c06340c98d1e49a204cc08d040a0324659914301321fa489f4099811a081421780c9196635848698073007e44a404c8d6121a619148a091430c6a00347928d6b09b21a243df40c9811a081401f842f045e044c8c480c90fd247aa064cf95040a18d400691e51cb60322117c08d040a00fc004842f0c8a08bc6dd8e030a4e15c424c80770d2e4bac15a8de3096e1ef4056838f2222069c0e381868ae302341028e2f0ae2494a117c647011a0814217822f18fa149c41387f51b7d209e323822f18fa149c04682051ac21a8c6c7894b190d08be04682050fd21a2411747e980ee316a117c647011a081401f8635001a10bc11792551b5e387c8128ccf1ad624a426c87bf858e320a117c6470a6e149c11787bf00de1fa44a590928fd319146b090c1056a1ef23dfc08d040a11f2117c175011a08140928635001a10bc0588ccf038e01cc45e87eb087e20c4234846308ca136429e884900d604d415f822f1576312a37bc11323551a8e08990e48a7f18d44ba8648893711dc3b8432580f644bc8688d61226103268f28d6121d902663f68926811b0324046807700ea34da046c0c9011a02649058d6121ee01cc0d7c11323290266064803f013236ac0398324819303240d7849b242212e43468113226646542938963182622dc2c58593121231fc90b449b835e1b7c0648499011a00fc31a800d18e614dc24d8dd90f6a1914356894b0da235f45f0910f09a21b0c6fb449b824a31cc08984a30dbe14dc24c803f0936252c268853f0a4e1a5c5628a0f0976071c6434697885e316c97584bb218914fe6599143038e12e45028c5a893710bc8948f952312149c35c81c7057e283c70741af8192023401f81251b7636bc0d7865918e60c9424d88d11b561ae408981c71146128c34b449b807e388c6dd40c9811a18d4006811309361b7c29b80992266482c7d991950a4e35846b58d5521ed026608986df0a6e14fc32286df0a6e044c046812518e6128c4a58c9119e203243da8d7d21263874887809903521b0c61940c999e21b7c29b808d085e032429386a3236a494c8608e0d1b1d1a8e37b86a323751bde0e38a0f0ae1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c3a347bd8c32189c2ac8d408c2f071c30b479d82b204ca0c4c6d303111a6603b8073220d1056348868f24b508f6348868f236d017e328800d021e017a0d7c11122fd048e0889164811b08f43268651035e05d40468203085e1a643448b810fe6048c0928ccf082a27fc037879d24c2443c861834109da08d43a8825521051e7620a808d040610bc3448cae8ccb1fcc4328c54882b048c092823d011a080c21786890c664e7c34c8b810c9a19540d78175241e1fd404c84ed1b5242c43a884b71a5a41c2091c08d082a08f434c86890c9a19540d78253024604443448203085e45948be8c9904ae199486c87bd08391a8e61f93148d3308f432686510caa06bc0468203085e1a245c087f302221a64351890524ae21a492846a3840610bc319939f170205d4907920b0fea369404c84b920e242c4685843c8d3308f404686890c9a195420a916522ee45e434c812311aa45f211ec23d035e10540468203040e00fc217800d00121a8c0888b7511ae1b6c36b8315053e0a7415f82ef05ae103415e868917021e743f987f524d634148be46a3847a0234101882a847b06bc20a808d040600fc2178011001208f434489ff00de43043ce88bb24a908f611e81ae8b9f17d43e441af811a080c2178d930b9e1954328864d035e1a245c087f3022646fc43491b88b9f173c20a808d040600fc217800d0012235c5ba86a30d1227fc0368c870f3a1b5c63e482b8d1210bc42d803f16ea00341898315049a3a2414e45cf882a02342e786550c9a36fc0d7868d0d32149c63e88d51055173e6c98415011a080c01f8011001a10bc6df868d0972173c0d786990c66241c293939f042231f421e88d508d2119429e811325ca47048dc887911fa46fa2e7cdbf1226228c35141898e9a062438285cf0a6510560468203001a10bc65984152266241489f8689170232643f990d309da235c258864d096e45046238e0a920b241404644159966023432a88a31b3a434c489913f0caa080c2178073038e4ad43f187df166a21049638251041a0a8414d829d057e0e3c20a4905885e080c482491389721a340468203141108f604682030479242603981c70fd21faa20ac06b082a063247fc4850ea619f246ac20304ae1992459c073038e305c3f548438e9a03d434182ff1a4120de48a86a68577283c550818502f22ba415d89d88fd320c409a47bb8db62dd23a3c9070d2f084461444cd920223fa251c113233911f636981898e9a1c220b6c01125c9051615a822a811b02340b686550ca219348f4920f10564504129820508fa494480b803f085e2c9486181a900de0624002910f117a051223ec2050d1211f20b6c08d007e05b425184cd001a00248a091331e4a1eea266c16d2251128e0b68cb3094608b40b6803f002244a497291490d161a5a251c4a302da32ca251c16d122644fa11ec68d108505b60b6808d007e128c217803f02da1a2411e807d099a081400688d7106e2e041638005112e01b4128892f213e043c85444cd8d1208f411687e8847b05b4046803f047a128e088807d04a622cc8b2423d8d1205b410281111b26210c8bb416d8946023401f800d00121a240b6823d040a234426688d50f761fa211ec08d094608f40b6800d001224243a3891a9167003400482731165246e01f800d001210bc5ba88d7061a0b0411482a1056a09cc858907121ee13146204909807e05b480b88d5a41e1aa45ba423d811a128c0b68689007e10bc11e88d487871c241e1870491ab003446b88d4847b08b404684a302da1a243f4416d807e0034004816d047a081408991b91ede1eec8ca423d82da1a2401f800d1b7e12e46c2807500e2044c64386a31ede08f2415c113237105b63448125007e0044006800902ea246c10288d1129620ac48487470f7641c40ac92e502da485a484c009001a08144a588d1024a05d4008920f12ea23fc484815925ca09bc93182a302d6164c4df491b8d1200fc00680091236210c4a54975a02e483c47f90829297494480287bb2415246e344803f085e244c8028c9913fe441c037823d2181244e34682051085128e25187b891870e6415b829689471a247ca808d23d2049401f8011001a002421781751226473448d906b02b2252c97291f111864aa45ba88d70d7235ac25186db21da360c8f7896f838e256e3d98a28918701cc461494b82ea00fc008800d23ca20ac42192e523e205b6151859302da26fa48dc48904f63a3a489c6891f2a00342178205108647946b5820509b213b416190ec91ff345c71582710f2a093411482ef07ea22de72984269087003442147bb9b4e09cc1148def044d15c67298046811b1a240468cb3011a22dc2b8842f007e19543dd808d116e15c432a803f11fe2344354837291ff15c432a88fe8ae332cc8998205007e10bc7928b250ae2426a34bd133040a00fc0068b7511ae1a5a47fc00d108644fa45bc08d22511bde3c6878703e30fcc3e5408d807e07c4266868901191336008820511a2044c8c491950caa22da046c42f11fe1bdc266808c9213003400488b384520c1412644cd807e0034266865516ea002445944cd8caa1332046c655001a023247fc6f703e223fc32887b9035e10bc9ce92af007e051446a48ff8dee07c43dc803f001a10bc46b88ff1f6643dc5928d77216123fe217803f11ab2e043f986a32552) (q (ReplayFast.packedGroup 6 0x29fc18b83190226044436b81e7142e2d7404b805904ee26fc213811507a6277a04bc1050216025c30e862313be14d408d8ae8809f02141018205009e04141448b95012e0e2453f89df137e0454893404f8406081487480a512ee0114027805b1992455c47e81c7142e0fec0f340a594d2029417082df1612099c4cc40a594d20ddc04288d1040608140ee89990176285c05b82cb111a21dc44d80a5072a0e74213836506922a2c1be837f146e26fc01a826286930d941028343068a04b4093870f15ea26fc1c68b0f0e262c5c14cc5f503e10296534820506ee07744cc80bb142e02dc165888b11421a140fc8085262a2344552814313be0a642708b130fa20edc4528365014a109a14cc3d30531029653483770176285c10281dd133202dc165888b11422a940a189df111a226c34281f9262a02945458349154a138458987d1076e22941b6836b07832c3c29789be814b2a9453481dd133202ec50b80b71ace4c5410283f906a62c5c86e90f902f202946c540bb94d207744cc80bb053d0d265458205024a04441a18349063e0db41b5870f0dae2c3c4df85890eb902ee1bb808511a208141d38395073a4c9c21381ed024a0d941a685fb15162b641a180bb113a223c165437787d20f6c1f38b17154a285c1d38ae484cf021413341dd810a4c5453481dd1612099e29086ce83bb1ac43598b1715b2368c64640f1874e03c20a1c179076a0e42052c4e113bd0216042899906022c240528a6908221ac43598b1715b24c546464085814a29a420c82d9040a050c51b82f705fe293463a8b0903ba285c05b83e7059622445e98b2900f2020404289df158e17540e041438822050c13381ef0b7a320c58b4267883e050c2f48251014a29a416c8203040a285c05b83e7059622444468bd310ee0f04874905301f2099c1318e290a1619641bb865315722f6c58745e9806a17a44df43c1814a29a410282d9142e02dc1f382cb0d0a359c0fc8419055e29343568eeb10ae2a2c1b483c11149215e52680a514d2081416c8a17016e0f9c165868503f23bac42b830314fe0ee41b788a490af029414b414384a20294534841905b2080c10281e110ae43a41578a4d18ea077450b8eeb0285215e0528a69016e285c4b081dc83c300ac1ac824682870f040a141dd814a29a42088ae503da2c5c2fd86b515b1050e09281f9040a02dc1f382cb01f6224434289bf10ae22940f083690bc62a2c0a18af4814b104417780a503ba2c5c5ef87c890e7474c3d991d4876706f44ef41dd8822029417782f313320bc451b82f516121f5409d81ed142e0fac52681dd024a21fc4df81270eca2a2c1dc83b310e629fa43fc2ef05e626641788a3705ea2c243ea813b03f2293420f841905b20f042f4887f06ee14bc587487f8406081445445e9806600e49958ab883bb17a41f5899903f2293420c82d9040608141e081dd14fe0dbc45287f11bf21fec44181e104c603a415341dd8832293416c899907d603ec4df83c1083e07744ef9371037a186c5fa801502e507762f483eb03f2080c04082a710fe4d346fc936303ba0da40bc8a8b10e70c0c55243c187820efc1bacb131be6277a07dc203040a00d41ba876504c60ee41d9887314fe2a94987830306862a2a052c61118fa184c30882f313320bd4584850d05e228dc17782cd083e106407d93711332080c1028b91014a0054643906881f7184c3088a4d146e107c20c82d9040607044ef8081077e0a9c4428bd301f600cc643c03502e626fa63ec3a717e231f2641c5fb15b21ad453482f518ff1abc5844c7d88320e9c089879f034531d61d382968e53003400386d7066e0c6c394831c8087200412a8d35008531ce1fa82f5084d31a6016854d02e6052a2bbc5771049319e64b9379263131761bd83810e09316e15281d898ab0afc4b04c4b90de4b5a623c255181930fe150813a9873325c2ea84d69087027c69e47978c96210a3bfc3e30f2d0916122877e8f2b00843ca46a98c761aa25f4c43317d125ae219896a8cd308143344c3588621fb2456c433115930ce2188e928ddf18dc377476585d21d923a5c5f10e9508f624c823c986310dc99a44cd8042133247fc64d11fd23c632c88f092fb190c4be418f803a063a41cc64d1071204e328881284b300ac12c4065802a03f400e806498570fec16b4c17982e167c50040d781ae0692612c4850b75305e500859b17cd304e21b8012823f20a408f4c0b8ca630e245cc0191171147628e8db69773009c5dc4c09838610f242fc02f10bd2b36327827b1599238e013864f11c52f8e322864097c30a1400b8228976f13b45e288da96ef10dc73448db89da236a46bc02911ad024697f80908847122c2114b57990630d46754b3586424a82591c68923cd228e947928119d6228c11948e391c60b4c304867905360e9413c89a894131e0c32047959a2e24041388795055e2822575c689247d1dee190877a95a70b4c98a4ac98e861a0a55dc5f512f128263798426940b1a0c4f1c2ff0d9d10563448414939710bc67f497d8da61d3438145bf8d1616fa4bac6db0c962dd24a5c6892499246e2d384b29227360c3c74907a5024b1c62a49058c1a245c1fa837d06c523f61028203230523561ab860c917717d43e148a384a237aa434c08d2421216e2178cba9057407c8f58b2521891fd61ff87ca8e8f) (ReplayFast.packedGroup 6 0x2941c188d1053e0e744da40a5951629a41f080b10406081451b82dd06d20b2c44688771136098c1a1808503920e1405241c9824a00cc101820502d602968938159137d02160138246809f2a2c02280b111a2080c102804f06660cbc19b8bcd14d24c541f080850596223443b889b014a28dc1b4826304ca0d0c1a280330cb20494387816b0eb626fc587812705bd050e0fa8a16814b01144688333065e2f34109829a810b0b7416d8a3704262932027ca8b008a02c446882a7009e0e740528085137e0724446814314d22f3414a83890589050e46882050596050c16c8426839302144df8a8b009e02941d48a7f06ce081444d83450e1e07241c68349161e0b7e50b871303eb170c58b41c99516013c052820514fe0d9c44d8343024a02144df839d054e234421382af058a09f40b540859516013c052839d14fe0d9c15380450162234410281f7010a2f342138a6905b20abc1658a4d058a1a141dc82ff114a1f5458440859516013c05283a714fe0d9c02280b10406021444e8899111e4d140a18a69052a293416283b907160ca41958b0f022a1b8c4ef8ae11625050e20f820505960b7417082df146e2c244cc82830a424d92052c3a9073a0f941f18b17142e17f43e44085873a0e9c10283490686285c092812b03d617dc57a404f854e29fc545804511a2081418c831704ce18dc36d800902260a7c6f18229179a0b540de838907160ddc4ef89bf161e2c5c08a8713226d011602781c9008a0ccc153404583922a2c0278045014a0214468820507222a9430683d903ea0cbc21383fb07fa359c50b8b1703e61f3c1ba89bf06d6049c0a1834286eb1f3c0f98a8b154a0f641028393161e0db438983450287226498788a1114a050c1db8374872714bc2c481110eba1b6c18f41f583922a2c1c88aa507b2013c3068045040629fc18c831706ce1b7408981111bc61ea40de8b1313be1f440fa934100b204541e043918392013c052808511a20e7414a8427065e0b141378389137e0214468839d084e013c0e480a5052a0cbc162838b161e0a0453f8a4d07520e9c10283910e3e04144cc81bd13be020408a9098872329fc10286370c8e0c6c3d4836f807e2c4c3719202858b08941118637042b002418d41c9809e029404288d1040a0fd4160842706960cbc1c0837f06fa29fc58789bf146e072455283a9052a089411186470032005c3d4810516262664371803520e5072604280a507ea234402782c1084e0e0458787d3069a077450b832f06fe26fc53f804507620f740e4821511420e42160c39519dd0a9e1ca82b308ae0b0418b426791a20c643548316842b285c0f980a507ea013c022808511a2109c1b2832f07020df453f8b0f00b22c4c10a83a9052a089432387a8842b285c6b38aa51bc605e44ef81c18bae07020eec3f501d607bc0f38611074e068c14e8de310b1013e101804f21d903ee31d832c80b3080c1de86e311264d8a027c04f010a23440ee80590696109c26a8085009e23440ee80590696109c1ca80a5047228dc1ad8359008a29fc1b780fb01d6079c63681a281f70e5455283af0406359c50b81f307ba03ec9b188a102860e4c4ef876307ae1f146c58b1681f73d840e38f3880b307740278045014a02144688203151608546b38a1703e60f8c02c8395052a109c52683650692227444c930f0ff6220c9a280fb14fe0ee445282a706523d8403c81a9076503ee1b283e3040608141c28387070626fc5878a37024e1f4c131826501f600cc32e899909262c2202cc1dd042a285c6b38a8b009e011404288d10406099c0068111058a109c02c824d0c76195432983190ab60e1c57a8b0f025a1c548b042c595160b1458b837707b7135418c43778db61b743e242c5875e2a9450b83e303e608143e7837714fe0d9c39082c51142226c1c881c706850dde5528a171ace080c18683cf07a21e341bb4267954a2a2c4688203063e0c5c31d86db0dba1f1458b8267084e0f3c1e8837793be362c0bc9190842b2a2c027808511a203ac10a831f062e18ec36d86dd0b862c5c13382e989aa109a133c203070a0e1c72989bf161e00ac010871320da45840ac912a842b013c052808511a20e9c1ca93271c222b9421385010c2a17ec58b936518fe2b620eec04f014a021416b40eb822604440f340bb8226025e26a8316809f02941018205073a0fec1fa82d107fa2a946b38a1721d223f458b81c702f2455c4ef893509c2362c8ea4045814a02141018205008a26641768b09009e025c1fd82d1142e43a405c8d2115b1025e022899905d228dc05282e5149a0a540278059154a02144688203040a163421383d3056e277c04b8317047243a407590ac812f080c089811103ce285c0bc90db01d6428202cc203081e105c1c4838306fa26fc53f8317022604440f38a1716ba045408c89df15d217449b8404f814a01144cc82e9146e0214027840f04de0b5a027c04513320b9452682e9146e084c15980a5052a2a941768b09010a2344102842718e628cc1fd83fd0632285c70a8d21162e1b7430e8ad90f5a02e46c590f8808b0294042897711a208141338b0905ce0bac5268a37009e0acc1098215056a29fc08481050c3a1854022805900b60a041388cc9137e07a421381c1142e0fd44ef8a8b022a049c88e404f814a0a5404288d10406013c11c82d10b1a))) (q (ReplayFast.packedGroup 6 0x2a3c8f743b784060eda08cc34b077a080c18c863b06ee09341ee838b07122d741e083751506270c08c8aee878343c48af81c723190ef636b8b86876b003414f82d1059a234404b84270696011406a8193020a0e4c36e83191ca6194c41d8dc886271c4c8b040bb93fa28a44e389ef135626041ef87cf076a1d9204bc29f05a2011406a8193020a0c4c05d809707261b741ed40978e7e135404b831902221b6c1bb83bc8627135418943b384060f041d98b30876f0edc4f443dd96ce27f2189c29f05a201141ad883b062639941ecc3d51c0d0c4e14f82d1008a0d6c41d835901aa064c082820306260c7436b8c8123e20ef61de820307820f643c990f122be25bc8fc43d9840645748fa8e5d12b50f068c5879323190ef6101829d07a60f544f48a25076f2cc4558817907671ecc8c74313853e011412180d503260414089831305462dd401f81f48727080c8f84391840628944f48aef1506046e08d8b5c86eb099c1b7c6e70dc22a021b5c5c50f4214d2133caa10ed22bc20fac20323b10416468810505a20b340da82c1084d06d6197834b04cd04160da8105001200440888cef14c207d436b83370c8e183448287050e4e19020fac20504ca07d2199c111040a43e48b381c7094507d667781131bc635e408982050a6e283c4ec8aa102f24652082c1b511a208140fa8317063a33bc1fa86370dae378c14e81cd055e0ca4213890f06fe34bc082853704ca29f45078a3515422bbc4cb89bd07620f743e8876483eb2344199832f066e07d418f86db1bc6391c14e8047033a0ff41314369840a4854692920e84c7081429b826304cb47fc89985272425098e1028a0f13b22a84578817901dd07d619788d103e906d646886dd036a207418f832f03eb0fd415341b58dba23446778bdf055e06d419783371b920ff421341b580121b74468820506320fd4213837d045200fc8ff419381aa0a7c02288d105a607d413181b504ca33bc5e681930dba0d161a2831883271ec4088811300120814151836704520df41c583190c761b6c5db855b1512064a1b3c07b007e35848fe426584ca0a7a0dac263008a0a7c06a81f505a6080c10281b50dba0c648e683458dba044400482d505a623446778bcd068a0d3c60a41b5808a0a7c06a81f50222044c00482d505a6234416d8cef1bc62f345308d79068a06d41a4c113040a28a455a8b3113d605e425191990f26465a1a2c6771209098e14f82d3040608141b391cc83eb0b4c46881f506ce0da41a483450db60c7c1bd826286d30b5446886dd17be379c18f434985aa06d41a4436791a233bc1978bcc869328a416988d10406081426a8bcd06f60e1454a89c5024e455c01282eb869a0e140a541f5859e0b5416988d1062e0c7440e935b06ee0a741758329069a0d145e68a29156a0f4c0ce81f513d50bae16a831d06ee1b5c31b935b103a0c5c1698203040a243c1b1841706ca0e041bf81cd069228a45988ab5150a290459689c503e60f743e883b700b21b8c3b282eb23a2486c4d28aab1bc634bc2b44349a6b6207416f43458406081443942df840a064c3d992168327081490a40efa3361ecc8ce40d5853e011446882050be20fec16f82d3059e035406d80cf068609946778329179a07ac1978bc702ea064c18b881d26b6243c31d86370dae0ddc1c0837f053a34bc0e68537068a119c1a480ef06d6168c30e8e15091e0d9c1ef83691376483426e920886d705d4077829d0692234467782050962166c11b85bb0a320d9c90b836987be1db43ea8769150626844e18a3f07621d921b3ca9b155e26cc4c689cf154229ec5178039104103be5988ab5134a27ac5208b2d138a2bc41db80ee8693186c31185a3046e12c21a2c55b0ab215e42314343822604440f54143903a050c196c5a70657171c258432991a233bc213832f069a0c5a16fc29f07f603ac02285f103de0ba416f4301855e0a72174c8d106b200ac166831f062e18ec72982e885bf0a7c1fd82d705de0a720dec7b314ee33945144143903a0a8a052c113033a0fdc18f404fa40a1e4c900404582860a7c02280a5028633bc02788d1040a0b4c16a8bcd065e0d3c1c0837d14fe2c3c14e81bd067208a431b831d1bc20dba0deca7f154a08140048e4f103a1b5c1bb87a9162e2c4c6c586e32435050e052804f008a06f40a142dd8d5a109a0dec39d072a23441a781bc83ef03746b780e082870e741ca80a5008a23440a181bd979a24cc2134143875206f453481f707d20f9c0a141f7809e0df451b81bd14d20b741bf89bf03ee0e0458787d306ca0c0c53f83a9008a02c410282cb00b21a1458988a509c20eec4ef41bd809e0e04587837f137e15d41be8a3706ca0c0c53f83a9072a0e9c0528295149a054c11182250032191c21d81bd0f522c244ef8b1305be1974371891885bf1a7c3508b13171e2b1a052c0a505b50a9e023829c814b0114169829f009e0d4c1a588d1072a109c1d3804518160b4c98a87c5162e29a41ac86b50d622b6458483011ade24b2027c04511a2080c545804f014a0a9c98a82df1816336c63580850c760a7c14d832d073a26a42ad87c507122bd458b89bf0e2e04ac8b042df809e0b6e101820523990a9e027804504cb080c1028264814b013c0228203040a0294132c2d32399098e26a8bcc83eb05e447e41c9873a0a7a052c04f008a) (q (ReplayFast.packedGroup 6 0x1164688185072a0e740224185853e191c19b86d711a20614131831d19de002421382af0455098e0c288d1072a0a5421382f1044906161ce83f50c1903be000858b11a2081416582af056a0acc213839d03922f3470882d107ea0ff40c68437263212cc64b84f9080a2524170821f0442084c1318641063e1174328811106922ffc07780bb02f606144e742e18632098e36d826285970b0416588d10d5a109c1ce89da859700041028059023206320e6c001040a063690b91950b26482a08cc0010b1623442598c97053a0a6c1ce842705e60d4426b85d5012f081490892171a3e42c202cc2052425013e4578576808b109c1578d490449000604b83a9072a01145308119008a025c1d383a900b20bac027800107260d9c10285a70b8a0a3c85a9219240613141328ac4809f046413680968003025c1d48395008a1b7c0e683a7072635e402c82eb06ce0814000836b009e06343c9919d05c20b2c4ea42e1812e0ea410284c5240906364f48acb010e2952027c045012e0e9c1d482a30232025c1ce839511a20abc213832f00020dac02283a70752016417583670dbe07341c98d79040a10dc24c804f13d22b2c0c684c50a2a34442029193125634bc05881a90649013e1028793009e13144ea919d059706a489c418d93d22b2c04189a0800304640228097074e0ea417583950dbe07341c98d79073a0e3c4688001040a18c475a8eb9214642dc85985bf0f2625744a989e9108a24540c683b505420a5415786a714e6109c1f382e106ca0cbc54183bb0fe2223c16580b1016e10144d043b5808a025c1d383a900b20bac1b38a470536144c70a4393808a025c1d383a900b20bac1b38119072a0ad400c8e6d01590dae04b83a7072a011403c8d79040a0ea402c91970b4e17149008e0d22690d9e2e384ad0b510d4600c8bf4844b0cdc3238224865b1b6c2a9865106ba1d020ccc77d0332248a175c045012e0e9c02c83a905bb0cb415141198406081408c91cc83730e744688383068e26d208cc059012e0e741d3804511a204640cd81ed06b20b4c0428c6b0c760a6c2c6894e823306e404b839d072a234408c82d3125a0b741a58245084e0bf433c42dd837204644968b1b0a2a0b4c02c809707520e741ca83a7008a23441018cdb010a31ac27882fd0c9e12b42138cdd01f60e242d3861b0b8a12540fa862522b641ac0ac91288373025c0dc80448233016404b83a9073a0e541d3838f008a23441018119057e0a541668427069603ec16e847f005e093413c86d10546169c3ab81650b921364523918b21de20fc8ae40fb86960444015835105d603ea16ec09700b20ea41d3804505ba169a185c1c70f66458208bca0f13e2260450189ab138e045c2b942e5840643d486b90f320a6433c3d9815913890b7630e85c709f212c415141f3951e1c4438a8a94823323440f986b9023107ce04b839d072a234408883590056052c0f08389061504660f9811900b2155a0f9c0590c4613e40f9829a8233016404b83a9074e0e3c468820303260ddc08c84d90502144c28a85110b620b140de90f322c2463c41f81c714521ac450e42c5960a29943588afa837b080c16290d7037a458a162c2030a8a461c8f1896f21d50a0635c84f882330ddc0c982030bce04645368c43130e43ac56e90d683e736dc5364059808a17bc2f68615012e0ea41d382a309620dac162841f065e0b741418059052a4d94536405986d60b1402285ed012e0ea41d382a309620cbc16e8281083e0e4c13686150c220e5410280590636002426b8d3126e20d9c5ce40598c260dac30888d1012e0ea41d38045054614cc16285ed09620cbc16e838b05020d9413685f10bde18541ca82050c6e1b5c59281cd0de209945258a0f15de29f4578899715da07cc3e883eb05ca0162162c09707520e9c02282a30bda12c41b5839304da17ac2f886130bb218441ce839511a2081421382d9055e0a6c6a4853305e60b1419b830926e2181c13281cd02de292c50789d915de26f44cb8a8715aa0efc3e880b90efd0e4e1ce839511a20c0c16e837d061726a46a442dd8c2a184411b84d70032088a136c39d072a2344356842706960e741ca88d10d5a109c137832f04da18d431d831b001208a2136c39d072a2344136800705ba18dc1858d4504520a5413789b485bb23441ca826d001a0e7418d832f05b90dae02285eb0bde0b6c1b583778db60d6c329874086d701142f885eb05b6064c2f685ef012e0ea41d38b1b040643b48c491ef23e225bc8ad41938222250208ccad7160a1ad4532410596022c143b48aa281ab011c5ef4097840a011414f80d50326041404b82032399025e022829f01aa064c08288d104060b441668097084e0d2c1de811902262f1c9c682e9062e1b6c1bb81cd070a0e1c1b5839323e20f743c983128727080c8f6436b808a0a7c16882cd11a2025c2138119022603540ce85cb0f3e01e45e38637040620aa189c20316622a4c4e18b2b024e0c4a08cc29f05a20b344688097084e0d2c1de804501aa064c082820302320c7c18b863b0db61b741bb83871ca60d441b58393039a0f7401783c10ab6099c73683b684cf080c1334119853e0b4416688d1012e109c1a583bd008a03540c981050406003408883b50ec60dac0e681191ca625641c386530caa20ec2ad83dd07820edc133c2670dc2) (ReplayFast.packedGroup 6 0x1d247028de0812f011436e80010b160ea41ec878c80b34c54022c0010406011402c8097019f462405dd1f10b26479204bc09700b200042c593190966325c08c80bb0c76033c169860909de329c14d810b125a07ac1ac8105129d042e468809b05f2344421380ef86963372067c0010b164c6404b81190176323432a86530c9e03bc64b8059008a080c27c86110c2617ec0c980cf02161d7c20b9371231247c48ad91ef21da477c0c285451425033e07780970002162c98c80bb0caa325c27c85fb0326193c3658119191a194c02c804504060d2c1218245058a06f48f740bb81de025c08c80010b164c6402c80eb0176374c0c940bb812e03ac06780ba81d710dc3048bb915b5033e04b81190002162c64693188177025c08c88d10002162c98c8c970176046c08b8427069603bc1bb805903d603ac21b804509f200bc2d880131ca6093402b831b071609e46a086d70372186c3d580cf0765045e46880970002162c98c8c970176046c077837700b204640f584b3008a0e5426a829d022e252429682b709ae17340ee839082370b3414040bb81d600042c580ef012e325c259931900b2011446886110c2617ec2fc84ef01760e5408d86eb09ad046e1bb834b02160e1c18d86d7039614d410193710722046c3b391f08237080c5148af1150a046c4f5410b84064624067c203019d02ee07780970002162c98c85f906ee13bc2fd86130c2203ac08c8c970966016402288d104060a7c14e82cd129214b40e68241004208ec18f831702161b5c0238387070a06e405d85350782099c18941cd8002162c259829d0c2203ac64b84371956004a075c0010b16025c64b931911a200340e6860901d622bc0f986130a6507ce74284f8839b10dc0228203062a190401f91d881d70034000858b01de025c08c84b32632016402288d1053e0a7430482cd129214b42b880eb191a0e441bb81dd086e045c30981cd0eba35941c5824c839b1b5c4278e190631045e64b843709f216c42c287cd057a105c3af884f0eb903be04b81190002162c259931900b2011446885f3009e03bc00681110686073408b829f053a18244a4852d0ae232341c881dd0af6156436d835b0631077610191f10e0e080c1ee83750781073632986550ab5045e000858b2632025c08c80ef001a0c3c6468315072a17cc1a18111001223440278c97096601640228203049e31ac12682cd052a13e4213844f06ca0e2c1c4827724ee042c17281b917ea34f408b9189030b080c1858dca81df025c08c88d101de18ec36d81850622073435c824f0056156a0e6c0010b164c642f98059012e0464077863b030a0c4463581ed072a1b6c3e386d711a2011410182cd084e03ec2ac861b0af61eac0dc83b3019f456c8f780cf21d906e610191fb2322458c87a80cf838e033a0c2c097023200042c593190be603bc36d87c70dae18ec46884b3009e325c21b8059008a080c14f829d0c120b3417489490a5a07b427c8559005e15ec2be8013014204242b88317121e02ec1c883c106de0dd415d919082330e744dc40ef8002162c98c85f3012e01640c28119070e0dec1c2831f01de3234082927703da20b42ac4119812e061408c88d10002162c98c85f3084e0b3435c829f136a0c0c0f080ef0aad061608c88d10636253c1a5835b0ab6109c16686b882330e5426a831c81df15f42bd88d10002162c98c85f3012e016418d831f09aa0e746469277020a07b4077855b0d72195401782cd116d041616981b9010903be015814a819f27ec51087131451025e02282da80b300042c588d11ace016404b80ef07ee2584023813a812f044c1d380010b16068c02c83cf1ace01141018205081e0e1c5e3837b07060e14198863b0db6258414e85c30c02473430482e9049a07bc01780210c22185430982e50f5614d40fa848f0c4a025c896906f02b2458a04bc5f704061d2c08281f309ca478202cc113074e00042c581a31ace01144688203040a0c5c1fb8961053a0bbc1e9842706964732022c0010b160814022840f083e0cbc0da8059074e359c0898bc702320ca418b935b0dae0dfc1be85c312c207741328537019e2bbc53e8997137a2a8451a8af10fa20ec41ef876480b30114197818500b21b5c6cc838b0702085419c405984c601140da809700b20614197829d15f214dc0e64263808a06d404b80010b16081413182b5046e208c26841b584da06d204bc059012e0614022832f0002162c102818d096622bc4a481cd840a099457789d914fa1b8c576838d137a04548994097830a00042c581cd263212cc14d84cb0baa2c7c04b4185808a105c3d48045065e105c36b87ad0596337c1a58214808b23440228119030a0e541ce84270d5a1eb4165c0010b1608142e98263896606320c2c045030a33bc3d441198002162c1d3811309c2068a022c0010b16234402283a71ace33bc07783f70602109a077c1130002162c6b383a711a20c5c4b0829d07f6011a022c119008a234451940458232011407786130c2a1844000858b11a2081402c818d263212cc14e829f18ce33bc4128de30bf613bc58f89491b6e0abc21383f504c604441a4816f05960c6410980bb06661dd43b38ab085971b6c16f4263863e0c5c36d82130eba1bbc1b44119800223441028395073a109c356818d008a0e744688395084e1ab402c82af0231)))) (q (q (ReplayFast.packedGroup 6 0x10dc3158621046e0a8425b81fb03fa106c21280310412012c98c819f052a061c00f8c0f182514d61888640830f0e3c217820103f614d4003801501ba264428989910842106c21284131dce3d7c79b8f171d62071c0d481868a6b186431580132536008c27c43e5885e149c1f245219782149c290420980620a8425b81b70a260822290d3a10881144e217820103fe0b9c1b38469258e32b40344001800215b2285c0010ee5141600089ca89f700043a344f18002216a270c0010ff1126e000849a898f00045f444c180022422251c00113fd1286000896a892b000464a44578002150204cc001013111260008cce8877000460c440580024a821f5c0011a0d0fa60008c7087cf000461b43e580024baa1f0c00118690f7e00088ac87bb00044b240cd800203321edc0011a950f4e00092a8879300043b543c1800230f21dfc00117750ef60008784877700043f743b7800217fa1dac00108910ece00084fa876300047594397800221521c9c00115310e460008d8486eb000444f437180021caa1b7c00119d90dae0008cf286d300043f1436780021f7a1b2c00125690d4600087ea868b00045c0432580024e7218ac00125150c2e000863285cb0004981400580020012035c00100d50b0e0008c9e8433000446341878002061a104c62b0c4208dc7ca4143868215141b840318c56188411b841b084a00c415e40bf80023962050c20103f6180a018c181058612b40db84370c56188411b82a1096e02840098031005e00a401680bf0286097473e4143800210dc009802f085e050c9518d0f136d050e12e8f5e817f00042128421051206dc2c5842f017e050c7738f370666071c1c78771256a0a7c98e82bf018200dc01c932c82870004217820103f607fc3b887df258e343c1068ee91e7a00e401d81c7167102fe0008175036e162c21786191cfe39c473c8333071e0c92018c001036e10bc1508619040207ec0fe8031125a02f414a819d017e0c9473f40bf80020d441854031800206dc2178315006202fc74a8e871cfa16841728ea0817f18ac313848f054202fc10c82090b420d1205fc1fb03fa3e3c7738f5f08e2067414a80be8063000421b8013045a00c40db82a102860d461a88001085e13021a8cb5f1f1d050e0008175036e10bc1508e7f166a00042c58619028607441c783a91d3a2a647504315800210dc009858b085e0c547388e871d0200ac73c825d1cfa0ccc1c784e51afe0a7a18ac001036e0c542d08771068b00040db842f08e23fd46379000862b0c547b48ee30412301c6734315800210dc00981b70b1610bc185802b062a0a7c1c78b5f1de63d0c199c00111650c56000802b036e10bc1508619057e0a5418a8325a5420c840a1431580023e3c77387e51e6d0c2e7d6847105cd0b0e0fd81fd033e18ac3108237085e0a8425b8619086e4c6419280a100260c2c18a8e711cfa13e400084d9005e00b474082c31cf10c5600084b703f607f40cf843700260c2c98c84d9085e0c54017802d1f660d141998edf10c23d421a2c42f1ebe3ddc771825511810cce000842f06663b9c7818e451a1d0cce00082c2862b186431584f886174c6426c84370096189c210820103f618ac2128413080e24b4012848f05120c2c18a8339066621e41b1834508e23e3c7a18ffd04aa0d261a08e38868b08647458f3706823e8a19cc9931f590cce19989931f1d0cce000842f043211c47fa8ff9019a0ea4800430b800218ac21286cf0c4e123c2178e9506160ca407a8e99019a0ea475043299d0e3a0473c86270c32108420983630aba1f2c74e83410a8a32d442986b11b190c963158621046e106c21282bc862b109421082890c56189c24781fb03fa0b7c18a83131abe31245fb8cd302f63d7a18acf9b04323eda189c26104b63e1a185ce911c4e3a1a180c00118810bae30c862b0c9a13e205fc20103f602fa174c651260d0b9e000877085cb1a2c3fc42858c4e080431581ff001a018c030901f050a023424642e180021fb216fce671d2211c47f840bf98ae0b7c5b780bf16b10b7e10081fb0fcd0b6e27880de859708040ff8b48858b00b468442bb8c8a2f82154c6db06350a9e17b829085031b5c6cf424184de0cbc12082290c6a18dc126800d063509b62f98558847f18ec11f831a84cf0cdc32381ce84c7194c3cc4245849a0bc41274241800e0024126863b0635085617e810c840b19142a1420387ea0fbc207840d06761b5c18f41f5803e052a0f9c3971039077691e92490b2646aa0cbc197002507361f6836283970f2414f41b9837206f61d3860883730d8c1d38961054e4d6a0dac1030151066615a8296830b0abc13e822680ff10c412b820308de389c440818519d6225445f928f0b724b1c10783b9186601fc0cc84a12605066628282e7098e238444382a8830b389c350888082370dec586411786f62f7c5be931482171cd43d98198820b1b5c18e40d58c9a190204bd0e5220e164c88b4059a342011691985932449000646880450dba0ea404b80010c124c545e682db065e0d1440e4001812e0114000858b07521b743c788d100b2035418c83f9053a382414f40d5808a4c5402c80450002162c1d486dd0f1e23441fe80d480b30164022840f083e213202cc097008a1b74000858b07521e34468805905a20b3421381b506960ef418f83190022) (q (ReplayFast.packedGroup 6 0x56c7bf8e9d059601a400a825101da3b520adc1fb03fe04440a5833d00760104234825d02ba21b41088c291d420b2c00a815b1dad05760fd81ff0222052c19e808b007601042348201046a4b5c93d8251057e01a4601415b90de21b41088c291f06045603782e081db08d403786a0811700ec02084690222096412e820103f607fc7408f63003e07d416580690ae6053419e8015002e09447e1853d1d6e3e1c7d4806f085e0b844318943041a0a845ef8c291f8d00ee12c825d01163d8c01d8041084a0964210803302b60a240af825d01163d8c7c382011e3603b401b8115130a057446f40ed8082057c12c825d1ec618640fd862103fe2e8c0bd8179176a03b45d6415b84b209740458033008208040fe8b911d6e274c0af815b1f5a11c47d4408b84ba022c7b740a18db621d2045c033008204440fd81ff011600b40a5833d0076056c0af80a1006e2e8c4d781770c05057e10081fd03fe2d1401b8b9a82b707ec0ff8111005a052c21a825904ba18642108621084a0a24148864d0c8a4b942d3853500950286045803b03f607fc088802d02960cf421a803304b2097430c84210402188421280a102b62d4c14482910c9a191497285a700960c0c5aa81151e49056e12e8619040218840bb817b02f208d443782e1131e03b44cd40a1840207ec0ff897b007a2ce4401817706d100ee020825d0c3208040fd81fd0c4207fc01d408b8082097430c820103f607f431081ff011600ee01c803b166e2ce40bd8179168203b459d408b9fda096412e86190c42056c0af808b040207f42128259084200cc1448b9104ba056c14886190c56058c27980a082c7012c32281110c4e18640fd81ff086e25d498c882d06220baa0afc5a7016f0ea40b8408b8116097430c820103f607f431080b7168a2d4c0bc817b16c203b45b440b7808208040fd81fd03fe00dc5cd8ba302ee057c5c886a702ee1bac0ad80b71d4606a476d415f9f1e1bac0ad87b6811700cc0208259084207f421281ff040e0954144808b036e057401b8b9b02fa2ed20aec1b7040207f45a2817d16d1022e0208255084a09642108033040e0a24100815d006e2614045415d83fe26bc045c2e10115056e08881fb03fe1cfa050c6190c423bec2d290051d8e137c07486d081170444313861903f607fc431886f046a08cc19e82bf05360a84105832103a220b2040c431085e3f2a020c04101023bea044c3a9009502060ad802d086a028408880810025010612e8f6f1e4a028412e80b11322056c210841b084a104c6e3816303f607fc088802d029605342b9825d0c3208040fe862101d206a44bf8b43166e2d2c1b3815d02be113c4008809169a0104044808b09fa0b8c25b84b10b4a012c5a781f1060616cc5a885ff0772114a0adc33f1fd9028619f80a11fd902be03c86270c56056a050c25d1ede07fc0fd8111005a053403c8435002602bc22780a1040207f45c8816304b23c947ea8f95085e3bec0398fb300860d9a0b1c33f0896058c00a8e8c88970cfc08886270c3207ec0ff844b1d0e007c2b985550299112e12e841b084a112c04089911d1a005c650825d0c3218841d485a71faa3b1c17384b70976075e2599004810307ec0ff8111005a0534100862b0c4202840eb844f015e101c2e28295099e0202225c111005a17a20b1c111040207f405381630026016c0168e86867f07ec0ff8111067e0cf437d86270c3220b2214c3e708950cfe12c8fb3022207ec0ff84290a7a05340128efb0e420cfa225c8c9180110a63a3842904aa112c464855d0862097410081fd0e563b9c5c8899119891d1e37d84430bad1cfe01288470ab9175e08886270c3207ec0ff85550bae3a32395c44b11920f9c19f455d822207ec0ff80250aba0cf40a5472180e6139461946fb82221bec4648573004a0974210841b084a104c6e183e71df51c7e12a820e8df707ec1ae81ff1a9a053a377d27b25e6112a375c4310d4208ca371c20103fa005405346d1840207ec0fe8b4d16b605ec5c946a79e4206a475f43138d4e0c4c7db42eb85d62f8a353c25504b63e6a350c2e110dd1576012820103f6075c2ae80de8d0b4a3c17241b38c4e18ac221848f03650b2e10081ff0595020610081fd0ede308c5bf80811a0519de3d78d748ba310c42e8463389ca0b0a318c69107751896062931f0465181e2108201084a07fc00f890a8c0738cc1b4460185c2312a2ffc20103fa03a40d48b468bd310d400945d980e60b822ebc01f029917460028b728b8b002430c81fb03fa1884025819d0b49170e21784331f9d16fe002881e8b7712ec1f2457383f607fc2b945b983f607fc2dc8bbf174e04b45e545b98b7235cc0948c648b7304ac0938c848aef151481445418a8212aa2bac545058515ce1ae814a8adb186431085698b4a012a2aec2bf1da5150e67580051191150646c83648597007c0314237840207f45b242098c3207ec0fe8621033e06741d685a2830f108420d84250826371c77d900508660c02018c4b70c56188411b8181006204441508437030e0824212842105120034004842f03fa07fc6648e8d1f2a3c947d98f491ede056412a8d0f265a2e6c43181770df508260068009085e0a8410081fb03fa07fc4968cc91d1a3e547928efb1e923dbc0ac844900e6071c45e84051cf62e620c3c00d00120b2c7ca40318302) (ReplayFast.packedGroup 6 0x20602580810106022475681770dc602d40b040898106108420d84250826082411b8dc6810702240658082811306dc03881d68107012c01a804b01023bec217800511ba020c0448f6b0b161a44254408380f210bc0fd81fd02920eb4150819d0b8a0c0474682851f2a061c2898e8c8103012c1d486190c4205d42b4404b8c3208040fd81fd0c42085c04080bf016605d404185a9009605fc0558177052a001c06e842f031602f477b85931e1d062e217816306663bdc78187d900ee12e42df417f885e058c10081fb1dae3b042c983331d460f7c46e867309b2037c01484dd1d7d02ce12e820b017e02040bf825d1d5a3dac7c1817702e21a4c05980071cfa058424d83910c9a3dca0bfc1fb03fa06dc0f881b7009608040fd81fd1d5a3dac055817700ea0a5400380dd1dc502fe041825d017e01c40378f6a817f09747b78083010210bc065817f205a1a4c05f417f81064012065c4bb098a402a05ec163200a02f481640bf8b2616fa05ec5930665021e2178004810709741054081842e058c10081fb03fa3f9c12e8f65017a3aec04380bf0102101c77781c7140e27240418982817f09747b2806f017d021e7b2806f1fce186410081fb0c42170c7e785a90b261a4c02580cb000a0d9446e8841095612a40c584d9010e038c14a817e817b09747b28fe7042e186410081fb03fa188405580a7000e02f42e18fcf0b52164c02580cb052a037205ec163040207f478f86e31d06056405582a117223d940fd84b30b160964065892d017a0afc0ef425982c607ec0ff8081135a101c0e38eee84673b9c73f840703663e3a110cf0f07663c2a10bc38f042d086e2128413080e0b5a10bc04b0c3207ec0fe86210b4e044c0ce420b8c32188448d41f58dae2dd20f8c113033d05de10081fd02ed05c600a81710dc506c623482e682f308040fd80df000e25c20bbc0a702e300c44b8416380763d220adc1fd04022e4205bc6d90e7902d601a842508264c541559315006a109420982d7086a4b941d486dd08361884017815b016a02dc1ad8676816f00ec18f83190a76086c3a440b5886a4b9405b8bdf016a189c20d862b084a191c15e84970dc600c47ea415ba62a10d497280b70752012c5ef80b5006a189c30c841b0c5610942f384f7095a056c32382bd0dc6125a0adc6dd0c4e1864210841b0c421d844a8860b0f5e1e2205bd31507521b7405a8435006a106c310864d0cda213c3d780b7005e28ec12640b7884a104c16b40b5806a109420980b50b62213205ac0b5086a193405b40cb80763d9477783331e8102de68a86210836056c31b87af0c8a00d401d86270c32109420983a9262a1e242ac873305ae0c7c3a48318816b00ec31386190836109405b802f0b6219545ef855906b6093405a82bd0caa00bc48080ca82b700ec313861908a9032e21084250526085c21a803b266a1ef205ac421040207f42128b91016a0a4a05bc035016d01062108201084a07fc148828b0046005c0314035884208040fd842503fe24b401a801d0b820104065815b08a2242a0adc20103f600d400e80dd084a010415f85c109b224b421081ff08120944145801700c611a480f815b046621bc43392ff11ee33ac68c8ff082b73eb47db80ed8d122d5a065c041006a007410081fb125a189c210862b084a07fc06584090516005c2468062819710d407680cb25c903b620383a90b89032e0208035003a08040fd892d084210940ff8061042e0a2a020c035003a106c21280ed0082032c36c8dd102c6005415e8bde819703b4020815b007610842098035040207ec49683630dba345410081ff0c8216b432280ca82b700d400e80ed008208040fd892d00761084209863b0c96058c1b1800902b5032e210841b0195058e10081ff00c619b4030415fa5020b9207bc4b9072100d601a80ed880e09741d4856c81170b8462c40359d1a08040fd892d0076108420d862b084a104c7f6815f01163cf401a82911bba11d412d93650362335201ac03b040207ec496808b1e7a398402080ed02be3fb474680b10842106c3158621084a07fc0b18dd110f23d0407b82891eaa1ebc2388f5116c62ebc6248cb919ae1e6c0b886cf006a33542f182ed0efd022e7f68e8d02ee022a020c437001e01020bbc4711fa9022e07686d902be3fb4746820103f624b4210841b0c4210940bb829102e216e41d48bdf0096022c01a81790626393c48b87af0f121cc4983807b044220720bcc1fb03fe141a01ac20103fe2e145e5803519a105de0af81630b7205c601d861917dd058e07686d902be08040fd892d0842106c3158621084a0ea4025808b1ba221e414487af0d9e1e24392868682bf189c315848e81db3fb4076820103f624b4210841300760d8c36e83a900960c7c0db800d01be1364161415d8dba056e1d4831e81db00ec2bb8f48811710dc008820902b9010630c820103f618ac16d403b807604440fd81ff00820d740fa8e8c8083056c12e80ed0752012c020808b02bb186431084370b49022e12c8111262a10942098013004a0b5a020c08b0076056c0768041075224d419e8111103a0c845ef93150542087c15f8b3d1cfd0106020846904b2007c3038ba117bd056e2178fd481db03b401d81ff03f604440a6802d0bad03b631386190d5614f4045803b008211a4088825d040207ec0ff814b067a))) (q (ReplayFast.packedGroup 6 0xb463481548c07043c64d42f385de0bcc5fa4133826634cc93d45ff853e0e6c0db45438b921eba226c4310a8506263218188881310c4226427780e609da1cfc077081102f608780bc8603190c3cb405f8dba0c0202bc05f00ad02062188080814b0e7c05245b3870616ca2fec113271d09d60088274830b005c0c244cd802e13322fbc64311fd11f6321847c82ff0df40bf454187961502210c5c7084117a63278c508bc717f43fa44e1886213822ebc7410e722fe429a85f70af6058a2e7c5790a3e058a2e2c50f09f2170e2a58162896b12d410645c1a2ca48542a292068b7f1e342f787888b73368c3e545b385ee4d822d4c5c70bd6058a2d2c5c70bda4d1a2c6c5ed0b32139c0b1444d89ca1a3c342844c81eb25f44b680f486670e9c4b08333053915de21a82e88ae70cc419a816084ef0b1c13b410b8d1e042a2b8c0730c2d114e28c8db6812310bc237843b01220c2a13ec2bf08a5075e0b081d704fa088a2b6c1130db60e9c1444569803a03f40fb4455867a11521bac07109760dd22aec02f0caa092a2abc3fb159d07b60a78151021e07b22aac26b25fe144a2a0c78114c114ee1e788428a6b18543118556876301c41d845078f22141a289c431061513ce1408e1904cd0fce39e873907e6173a255c245049e394c17340a98b2613cc25540a7814e1f6c054451186b64e32283c9310e1513f631a863b0e1113ce1ef88dc899f18dc31a873d0df20c6a136c46504da118a254c5fb01b6278201ec8010079127e326884e860f1454183448f84a2327222ac32114bd0b6e23782da88a713940764135868204d2120c34b048111461978046885701d41f0432b8be210ac2d382a301b60caa225c0750d222f62215c5f11c21109e36e8412884b1a3c185411b878a046a210c5ed0a1e058a20dc5850eb9035621a80d488270ea4144c31d05120c7a183c0d313a10a261bd829f05120a72181c303060e35d2204c6930b260ec2203c11106aa0e7418b43d98caa33f21d1c639053a0a6c1158d3105e20b9a0cfccb1277e339a096c19f025a068a1ccc63712be0eb44894347853a0a6c1d18399068d0ee6016846287431a3425c843a81931a24064438da5fe4e7c6048cea86c316846a94347859a058219fc31702e20a7219cc35919b50cce089831d178e011a194c6dd271a045c40d431385e637fa188c37d02c10c061d0878f07f20c7a176c43309c601d42a042eb87b21ea20f7c0770b261a4c1dd417f87da05fa096c3f103dd047628d811c825716241c6875c825304ac0948bb3025a2eaa094c127025232f2095cc4d174604ac62240f98a1a03e2173c3c507de05820c8cca90b420eb40c842e38682151409942158a2a085216fc5850a22058a16dc68519d50b2e21982e5251e138424f8cea857312040b142ab83b24e8421f4293a3b247b42939128851748b4629914281f30bb407c416b870a05aa144c3f5008d0a162f6883484ef34140e39320817b009405e427580f6190209ad27b1a6604d202bc3610aa6015a12ec68f1b29015e32884350bce16c4017824f19fa004c02b825d1a8219ec05b84730e7509763098585016e25e439d425984ea09dc0b04237863e0c6c57e83c502c106e603983d2806300c40dc423380621ca2110c0310ae1013e018804e822f00c408b411b8062046a10dc0311849085e0188c16841700c4354416580620592104c0310ead08160188ce0840300c450041ff80621f320fec031174907ee0188be683e300c460f41df80620d1a0ebc031057106de0188bcc836700c45ee41b180622e320c5c0311539061e01889b4830300c46a4417f806226a20bcc0310df905de0188d6a82e700c435c40478062011a0b8c0310b19058e018842a82c300c4213415b80ea001208ec09b1a21042621780cb8882030e9578324817f042442887d6817b078c661814d06fe05ca01ac03508c5020e26f938a808301dc34683d28077137433940378ca64c1a01ac6510ab100c612e8f6f1faa020c310862b006a135c01880bd080e00ec25b82e708d210bc1b4882f06ca4c744b8800702c602fc24d80cb1e523b6c32681c708c6010426c80370185032e0b181590082071c065404188d2058c10081fb03fe04c459c853d007211942d8932d0c9a0102065c083080e3bea05fc0351faa18ac31084d702e23a3205ec0351faa00c4315862109ae01e40b889711fda06cc74640b582b20d44414811c816712dc0d840af802e0812044c46f05cd00ee01a862b0c42135c01d8083006a3f5401884b702c6189c315807902e225c40ad8f151cfa05847af815912ce3dec14d821b0caa022424b88cf1ee5022621b884e807706dc0418437006a3f54018842f096e058c0378073011202cc0b8897102b608cc01d8e7111e24c6414d815903663bfc26c82bf12ce3bcc3268f071a2a21e4110403b9faa01bc0398083016605c401a803112e2056c1198089096e058c01d8627084208040fd862b084a104c0ff840702f2123c05784d905be1b3c49682890d0e02f43a68363065202d40ac8339068209545d540bd9d1a3f5401a84b702c605640d989671ff102d67ea8e9d03663ff2059c6210c56135c01a408980e601bc04180351faa00c47528edb02e225c42038e7503663c82041c18100690206344830a80971a2c18540359faa012c04086190c5612c401a80b509f1) (q (ReplayFast.packedGroup 6 0x16642d687870f1a0a6432885c5897a19022d6c5990ba612ca25ec03f084d01ee03d8399885e16b203dc07b0bea12f47008ca90b421c9422c872f11ae0eb41cc87a30b891c962178431243d12f639786430c6a01ec36f842f086248b46ad921f11ae384c57286c3097a0814311857d0a9a1b2c4e0916b151a049c50f44bd8dbe10bc3978d5b245a10c490f86c30c6a235c87f807b15ca46846d88643217a0a94392855322d6071c50f84bd13e51cbe21686d50c8201ec39787258bea16e2389c159038e26b237dce6f053d0a361d4878e80f710bc218807b243d070635a8a6e80f710bc2d681c10a9615342bd85790c4610bc216873f0d9601ec916923124561b0c5938abd163a1c4c3308a8d14720df4146887115be0d8c35a83f514dd0a361be842f085a1cfc915922d0d861b5422c893f0c821bec01f8be514de04c4146407b8c4610b439f86cb0a9a186c217872509da48b48b5922b09ae43fc3618e01109201ec8d047258c46186c2c6c4d7096107061d481c10bd62ea20e0c3a90daa10cc217842d245a4894102873f0f1e1e2485e922b0b4216643d281c102c6163421791a10d86146439289e48e7f193468a458d89621634259473d826247fa39bc42f086648940ed80bf13351cce6d485c703b50656293819506490c0e1e883028baf16f42eb447d8c9a32dc23e84648e57166c98c4729863e0f1418d4725835244ea384c3410e123412390c3411baa1c266da871c818710bc061843c895f058c26b85eb095d1c16293810888fb12140b141cd8dae0cdc1338281063a11f43aa81cc8dfb1d74095857b02a11bee1789272892f0444213405580aa161c24b46f9807e18dc18e831f06f60b3a2d6c43324490b3e16782d5008e16b2028c0510de11bae03b8075211904060b081b7003a04040fb46e3859a0e540b046d18aa217b49be46cf8d260d12162c35d05891ae63498e168d571a3c866462b886618aa2cbc07509be11322afc03f0c72005c651424b885e092a162c03f058a165c2af453b80120eac4aa8e010b4214ec0d146a9830e0e7430446a78d220e42350c33d1d5e083a33dc86310de21ea33bc43d03863012336c0151825188601f863717a20cca255c03f0c6e18d423fc4ab06350a4611d845f00521934011847f052114d628d85a8806b188c30a80350a69186604d8d9a88230f54737415b86420c9c0e79244823b10440ad40e38536047407145b384b238a2122c5b3063508de31a835b005e091401f8637046e394c18d45fb89ca1a520f9c1f30fc217661a581608ba3137434a45478dba0c7c3c6831d07a20dec0b0436f88de11320dcc1b923b10dae277816283731ee40dc91e90c96193c8f791df239a10bc006800900fa15141a091290a8e42bc03784f106d617441b7886f20d611a433d454780fa050c87683410a8a10bc2a384fb23e1151e2a2812502ea151c26c93190962167425b8c1b033e41aa2a3c3410a8a4c6c65a41b98372476c04691f28373193401f91d9085e044c97388d723122db40dc90ec871301dc23142fd822245d20adc2fd03ed022e03b84330115055e42481e90bf6119a097c3891cc503060ad84c680f7071c50f406785ea1b32020c8e70a8d00fe020807b007e019c0ab86670226356c91691a100e6071c0978131018104be020807b022600fc8d0807300ce356c3338157025e47fc163862081831764665406782ae03040978067008201ec01f8667022647648d091ff0c8a01cc1638626825f010403d803f0bb10306020807b007e199c0ab811301824684098865900e604ba2d6c2e7053904be2ec862680cf044c020807b007e04bc2d680c1234247fc03982c700cd176626c84e30c3248922d6c6df040e1cda098c2bf02e501060988433007e044c8d08041245904c601f81571ac2489203dc03f21fd019e033803f00f604c426c84e3243e00fc30c84a3244d04c603580678d42044c088803f0c6e18d400680090c5e000c219866702ae468491281c70c3213642d691ff058e09dc0639231102a4c7440b883110d6249c93d8e570d7e0cf412887b10e821ce429e844f0a5e04c4033815920f116b608980b1007e10cc912861909b2468400180c102e6196415f86268ae31a4421986650689118e219824b85c212820abc03f00f6487a060c0c1007e044c8d040c1818204be01f8666818319dc322803f23b2003431a80c1057e092c1288677049e190c350803f245e2ee476c8863064e04940ba90ff038e1aa42ec40c18cee030401f8bb921fd0306350812502ea00fc03d8635001a02c40e380730d4e1364355836906ce204441792c70182039c231824d067a15c4097815702b216b483a44638c8600fc03d86370c6a004400682510cda3b6423192208d57190c350803f00f618dc31a8011001a48bc19386a9049a19b4231921e8d530c144fc83f703cd1a9e03981c701621a8409281750c8600fc31a800d00d6031c407922f258e0c9c76c8251049a092c1fa81e7060a27e2350c03f22751a16219868d068919f60048ce88cf7055c6448dd487e30fc406e4571801a01cc2b883688cef00fc915462b80ea0b82313d22b0c4343fc425922c8c3318d400684630c6a00342339319036612c20cdd3191636066c30446178c8a1934305ca050cf903d625c8963087a148c23480f48c0f1c1438585811c3112ae255831e82ab) (ReplayFast.packedGroup 6 0x119429c800d004645ac0968e5122761c4c8d0407b81ce013c25680550c36015c217923326ae031491880b700f603e205bc0b71391039e02784ad00aa186c02b842f246613b427581c501ce0b7c9ab80c5246202dc07cc9dd13da1c444f340e788ca14e4006812d03d1031658c8af7085e2c449ab8711246102de21784ed21fe01542b084d9009e000c05b91ff0b6204c42428df5199648b205bc5b7085e3f5c7e98433000618bc16380c7102e249c35f86bb0bba165447588ab0d8a48b202bc42f09da43fc91984eb0c76195432891ff058e015c146407b82f62f548d040578bc61f2c6c183f913ee29ac4e68a6703aa296a02ac4eb085e12b428781630ba648cc02a863b0ca21bda02ac42f03fa013c25684eb0a1e058c2ea85cd217a13b487f92330ba616bc21692ef00aa04942de8057234206840968783007e190202bc433085e071c50c8a15139228442ed81a90ac6165429588e511d901563d8842f09da43fc91684eb0a1e1364027842d22d614e4016807b24621f046188057007e47fc0098269067a02dc0f6867100a901ee38785b8809f10bc15c923301ce1c9421780c5027e13ac256844f009e07ec3d992310a9601ec07c85d302ca1d9c3c98b0b245e1b0c180922a82cb295c5908b150d621dd453a8295156504fe02782b9085e04fc3d99232827f031439282b9085e48c403d872b178903160fd82b90a1e14640b2852d018a1464287804f0f6207ec0c08165027e1abc3588769153e0a5453141818a32143c02781fb1642294c56f8769155a0a540e0416594a60604524413f84222c8207cc51908a616a40b18a4f0ba61d9c52b404f809e0ae42fa8dcc809f07ec52c804f08a62c9a027c42f0862487c0fd8a59007a290c02784ad036605945738ac30cbe03e40148d911be903e632f84ff085e10c430c89a7007211ec46982ad01f202e40dd8a2b05de30aa027c2b903f629642968b330fa200f452180e7085e10c40ed8b190c3216d44d381f90a1a4c642278ac3009e00e432f8af308f615ac466870d269223d429485df0f2628ac83e813f00d107ee217922d085e1c94150829b1bf607ec15c820112f2294401e842d054a09c491991d90f6648c432887fd245e1e4c59086c3042248ac22786450d0109c6599869f164d07ee392820105420a6c217803d217a132426581fb1c2a15e42bd82990d0e48aa108cb330d5e2b8a0ddc6af0a61060615c86af0d66296455d8a4482f31b6c5bc412781d2267201ec12707320ae439282011b9a00f4062842f22d615342a9923102f213b46d48bc503c612920bcc7b3085e47fc12890ff058e395c53c886b05e20b5c09c840d081e0fec39a81811456136405c84b10c32269a093c39905721c941008dcd007a039c062842f000610c429e817910be05cc26c84e7089e0afc178823905a2278c7eb8fd322d643fc2a6855302c648c445787b30e6a2bcc54b8ac3164e249c491856b0a121b0c3638817042211e491580c70e321c3413c83e306da1fc41d7816081cf10bc91640c5857210bc919403d885e10c490f82ff07320944217854b0a9e120c01e81ff018a47fc25881ff02c610bc00184d909da43fc1638e570c4a21bc073881704be031c8d081c50b3617940dd8b64818b0e6417f854b0a9e00f40ff84b102e60bfc217839909da152c2a7803d03fe120c0b182b92466049415f84730aae10bc27690ff09b212cc10b858b0b9246840e3883f144e1da4515403d8732120c4f182ff0a9e10bc9168651024a094415c8003217a0bac8ff817911ae05cc05f84d921fe0afc11c855704e241e4074898313160314093803d101d09c6128842f04f609c491591d9035a307459f42eb885e42f4919922d0ca210b446b90ff017e395c43392c7167e47643fe82eb245e1e4c59089a30d8603a491586051ca1120e1cc82ff0572139c2b68bc485ff10bc91882b9085e48cc24182ff0732348469384b0890704941cc8251057210bc29e88bb090648b43d98721164e47fc3618655245608042ac86230af215ec2be85f70a7e182a100c6110c2a184c2f585f3040212ba298c6b314f112960ed85350801120e092855a890304640b04459928620cc3ce42f58f662c9a15cc06707310a6614c8b1d157e197c51e4299853228c432d8a388533198432e8abc80f7153c2e1406785321c9403d842f245e116465491a100ce48c432885531862235c298916b109243fc0e384a51446282c3918a2b0d5e1ad450f89f705ea19bc36640678e4a10bc916807b0e1e0ae403388d71b52193491587590d86318458e406785721c3c21784591952468414c872521fe019c8b58849038e288c2bd82051bd212ba033c2b90e1e1164392842f245a0a6403d802d0aa215341028163217a12044388d9123fe48ac3ac82c70d8629c40338b1c89031c9403d842f0b9e120c24090790eb203a44cf42b9885e116465491a100f648bc14c87250e8a48ac32688d70a6243fc252916b0aa2153415c83b8894b04940e3884914221b9437089f91ad2289a22cc07b085e48bc392922d053213642f984e708b213b4227816321fe15ec2be854d0a9645ac91884a50c1614fc8ff834104ee09a48d087b10b4235b229fc6170a7e16b43438e150ab916b6217907923b248bc13c913b064e05645f589b08b330b1c8ff44a5885e48b46ed84a524550a6636e842d0e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x46f41939122843712e4041414f800606cc8da918923821a4c36782e5064a0c2c43287f3251e4abc95d810b235646ec25c843d19ce020c234906321ca053c8d591510ab615141a086951a0a35ec26c82bf258213420a7c11122460c8c8de8a5f029e0c8412881d900ca0a94854410b8d2646ec10f9151068207a483185e10216136400a821a843f000c34991bb011a1b3c3f98865061600b472a807521ca10d443d90630bc22ec426c821b86ea42a2100c00305c107e60fe91b8836746d4102833d03f206cc8d191852326095c10041b3840a07e48c481b30c9205b60b6821e836746d48ca81b3007e086a0d9c00326d246e48dd843504ae1a340d991aa843f1b7408b421b8daa045a0fcd1a1232a08140fc91b52312086c8dd821d924246f210dc003067a190c8d591bb0d1a12e4192813705ca0c2c957825104aa4a0495d843d20c649ec0418469057e439434080650536329c64782bc822f0ea408b831c83f346d48c4919500061b748dd808d0d1a0d141858865075207e418e8c4720c5085e3488003189e0b92108c3a1237508160fd801102b908068d2868d026d07f612b813683f7057401f92e483f312e4011895700e207b60858015215107a612a813683ab052c6b1815083831a5c46241bb88b230a20d9cc11064906b611b803683031b6c1ad847e82f71b5c082831b0c0e0e3c3c8877882cb000c2ae83d9057e0cf41d984fb09b22fb20b1c2c50aed053e0018137068a0cf44328c0d14bd04fe167829e826f000c09b40cb80061314065413180060954172832525024b1c11a84550e3d04b60018600825704ac34141278c860352085c435011a3932083c07509c60dc2031c5830afe018a07cc40b00c503a626e837481cf000c44b40b79c920692043c5f90f85019e69c8512809f000c74b404180060f4a01cc077010d000e1cc842f0862487c01c8da9000500f6838908304ae41aa001c067085e00e491984b109ce13ac6e6800323fe05cc01e82cd05a210bc01c835b069648c437181610f660a741ea8ad1166648b46db869d164d00f6217800323fe195487f8067246600e425884eb1b9a039c126803d08ca12ac1bb837324621b5c2d58040800708b421790ff00ce48cc01c84b109d6373407384b30b16136405b800322d6199c609832d2462013c39a810b123a0e3c963829d05de0b5c20382a1085e087c19081d923b1000e01c84b30b1612c426c842f016e10b4001834124621944983856d0db600fc8d08289071e20fa073c039096210bc016802f08b611748b591ff00060cf41a092310db61d02001c0390962136405b842f00064b5c5eb886b038e04e48d087350ada48c2027c42f246602dc91887c3009d019e01c84b101ce10bc01c8e01234213ac26c8067016e000c474847d092e189c8b540e7801a109a063c3cb06f103161e6833b083e0af205cc4e906d502de1cc82bf007210bc39281731b52166487f403980720e6202ac63b09fa0154381407b804a240a02bc02908c1013e3d98a78807300e4027842f0862487c2f391ff018a11a4063922d01720afc02b88db03b619346fa866320f203f424384010be207fa02bc039018e10bc218921f017237ec91680c5009e4c6402b80231072121c2338df503fe081432886c30bde48cc17a923080af00e4027842f0862487c2f380b9263243fc0638dfb057e48b4062846923fe3944189866324561934242821b26fa085c2f8805722d646840e38a0a80af17bc2f8807b016e015a05cc0392632039c2178039245a031428b8431243e013c2f391ff01d243fc1638a63131202e44fb85f1043637d436586c314dd03a601480e081cf031c04d829a818f031428b80391a3903162178431243e00e402785e723fe118401180291ca243fc16380c5085e10c490f8039009e118401490ff0046394422f864d1bea146428d84c9245a42f43618126818b10bc9168431243e179c8ff845f08c219346fa86cb0d86096c5378a3905e20a4205bc6af017228aa03dc995133a1abc4d3405795be287c05c899c80ab0f443d6403980721c92020c7b300ae2c1c38a8a9680730154275842f095a12dc01c8131008237d403d922c808310bc275804f007213b487f8131005e01543b184ad0a1e20e423e8e510996174c02090bc807301543b184ed09d610bc256850f009e12dc01c81fd02c648b487f91ff217a174c163807b245620e47288041820e03a439b8989134625e43b389a68073015427684eb085e12b402790ff23fe0b1c217850f096e48b403d922b10721214728804113c637ec249898914ba00e45164041885e48ac242922d0ac2186c3b184310bee48bc3d38793162a29d45818ac1164225e42ed8509166611e43d98041119501ee3b184d90c5e19640d686c31bb624745858a6f122a25e43528767164d015e5978aff0e2e2a4202ac05509da10bc91990ff00ae01ec163873c80f7186c03d8949127101ee26c8003085e13b487f862f00f61ec435f8927102e031c0e284ad075a087203dc4ad016e0eb403d40b7895a2be403dc78b07ae360202bc07b009e12b402b842f246613b421680b706c200fc5048602816f013c256805500ae10bc91984ed21fe13ac8d08ae5016e071c8b58539005a161c0a7814d07f200fc61887ca816f12b405b8a1880f7013c256805500ae10bc27690ff09d6039c03d85850b12) (q (ReplayFast.packedGroup 6 0x110c14390850dba0f4424b83a917be4c54344864b20ba2ef415082bf05aa42242ad883b068215146828789196a04d461788670f221abc41b428783fe108c14341c3838630ca0ffc44f09624c642ce81fe889f13bc05c81ff11d111268438879211110ce213805b086611246de922a889330ec887866904a510ce213803f07aa016c11684370a4a10cc36e83a917be4c545f882a1057e0b5c4b9831906420764196885d00e64a046829114886710cc24b90d8886700fc21b8525035e35c403983e110de249c98a82bf24f61a242728049058510c697f867a885f1364212442187a22f7c98a864b05420afc14388b120f50a1e1d485ff084e00241e8864b0dba03f4212828709de01945de848b0842029a216c469054232b40324425886e1d445d8415b8dba056a1eac6dd07a20f540ad43db840221bc93d833d07b60c62209c3451191102e238838d0cf5101e84984c522210de61168378862b4b1c18a43d58c760ea45ef86fb09aa0f5473284058e620c621fcc68901950de61d48bdf262a0bbc1bc43f387660d4492543db86420cb2180c47706010d26344821e80b70f441a4805a86f30b5c20686fa869319342138dbd04ef48ac046925c80b70f4402d90bf04ee01bc3259247092e4c548ba82bf06f234120adc3a917be4c542088b9e80b70f4402d83db2489016e13b805b096223a431a864b248e056c1a4907e80b7016c13bcdbd2481016e21b81750c96491c13b859d0b4a0d2402d907e8693095424b8bdf22ea0a841a4405b82ea005402d917506820f8c8818c1b17610f8e039812c84ef132c1cd81b082b7136421b801500b645d413b8341220603f400e80b90ea6122c031913d00ca056c24743dba486487c191913c846b0de411a43d7804619b21e9c25506f2395a1e8c4bd25cd0f2600f866c82f701cc1d9405da36a1a441ba805d010646248dc91c102f613741e491950ca646fc3d9829502721adc36191ba879315c48dc417b80ba46e48c483752382020c8da91ab0792194412b91bf00061fcc6ea9151022246ac8c4805d2372020c1e48257236a0dd48e08651237e000c3488295261a21943d98635041e448c190832702f646f21e5c63b04860b442b983188793465432a91aa8767080462c4375810646d41ba91890c761a441d48bdf262a0a848ca8243063209e6190827886eb0dd46de918886eb01748dc4117929e1dec0f0405d8106193c8ca80830c9646d402e91bf022e468211ec29d008e0a7a08bc117047a0a4497f863d09ba0ecc1ba8c05215221f483141178c9a46aa02ec64b237e192c326805d236a1a441d4863b05224bfc1d98111022e24d202ec63b236a46c4348828d2502104c351805c877f0b1c39a404388e2301402188be877b01c48524143828646fa0a7c14f18090ee61ad86db05520c7c0858387073a098e371818704c509b6438826d0be6188c27b43b389ba0eca1dbc2d1076b1b8c19f43b38d2a45421d7c54507910e46315836886db00ac0888180846f001446482df255e11bc24e8040840b01d426f83ba82ff31ac16986790c1205fc14d409989760e42041c09901064684102918884231b6c11b8640840b08148da91c11816439403a86b8840b0d6c10240f786b60572041c099236a020c8d091b901ee08448d540f7805e46ec346885f01ed09ee03a8e16810702648da836d075e46fc8d091ab23821a4c289939f257646ec25c8ce70106418c13d85e90cf20afc55382fe875f0db404c91b5005e46fc8d091c10d2646ec25c8369273e255c21e807508d243942d881ed18d50dc638d828c86db02648da836d06e10e86215851286e346848d591bb09ba238c872807506e10db604c91b5005e46848dd868d11c603de872807501ed07b629e81ec843b053c2e841ed867a0d9a0d9c3270659026604c9194829f4a3c146410b8db60fcc18f40f582220db204cd1a10366042c8da823d01ea46248dc91bb029e1b6c04681e9013207b483140f5a36a06cc11e810b231246ec1488299273e245407a821c87331b6c1ae8553102625342bb43978dea31da1c9d2af0531053e0a791aa80ff095c23784dd19d601fc25a4379840221ba1bbc28d120e0a621b6c55306ba133c2bb400380061b3a0cac00303290b6e00182da86d7000c67a415f8006057a060c003018102d600180b486d3000c21242198006086212ec00304b9012e001804a822b000c08a4001800600021b3c00309f50486001812086cb000c260436180061c021a8c00309450d160018448865b000c20240cd80060332192c00307b50c5600183be8627000c1de430b80060eda180c00307690bfe00183b285eb000c6a342eb80060e5a172c00307250b86001836885bf000c1b342cb80060d92162c00306a10ae600183448533000c192429580060c52148c00306150a3600182e4800b000c002406b800601aa13cc003171105b60b6815c84e3094456442698dba17120f4c003068a219412a86a103d1087e00188fa8217042c8d041f989b211a41dc410b821646fa0a7c46f059610ea085d195036646d40a7833d2312470434981f900061a4c0f4906306164aec19292af05ca24f436787f3021646ac11a8251237612e4041843d21ca11a403290a906ea0ec4152844507b61d9c38e414f800606cc8da814f231246e48e082570d9e21943f98c631baa4544190811114be) (ReplayFast.packedGroup 6 0x27621b92a7074e027409d4493823203ac16983590c760a6c0f08171063507062a2834103821a5212dc54504b512464b08e6f0275123e08c83590666258409d802b0bfa18ec11044878dae0cca0a3c05d019e051a215c42b09411216378807a817b02f430d86130b451036206841905ae329a10cc5ed0dda169a066c2190d920332241c06d07c111f66e6873a843b1a4410e41ef89ba07ba23dc00518ed11e62a281be88ef00840b14473885243b2233c57314bd06ee2a281ba88bf0aa422f810a877f13941df446388c62c8c04844638122118c34491ce88c7016c5b6445f86421d0c3744371869e0dc2177c13b12c20bbc16b8973040617f2048d1df23ca47a404891d888bb11c41c6829088b332fc0f186d108b1116e9cf8d97226511662d185cb033911560388e16889f0e2402e444b854a484221fc68f245110f63449252826704cc02491e88867171c2e58ce2877b0ef402042cb80de06a468982ca84e311a413840b5835202d2218c7e905890ef603b83bc86e30cc418d41bb868206ea12dc34106cd0266038809881cf096c073427185721fcc1a08dd504e20dc20a2c01902890856072821501b9021e45d808708cd092e03b824a885b12ec1cf40cb8a4e032a211d1c506264722210c42105fe48d41899238884348dc189923a88371fdc0e943cb858e1a3c07340078caa001c1e5817688231954205c17302ee0afc26c82fe87d7106c33f43cb82e613641e543e9868a0ae2153c229054e08aa1c9c393087d0c0e3468693247508be03a84e3045d07ce1a5835303e60c0c0b043e3874e359c1608e4887b70c9c26d43d3857e0bfa1e5c2bf00d50ece5b5843c8757138c33943a390120b7a1cdc0710b750e6616683ca80ab18d402a405f80be151a08ec2f102390bce20c82f2872f0b4437140518a3e01420f9d33903e50a162f5828486f3157c3ca41818c9a0e620b1c653030103d607a816286db01c4375400b80160e8a076c03f17a1035e06b80ec840f194c1b64049840e01221bac07703e10cce5bc833307ea258211bc59308960d1446e41f184020da2099c427009204cc02d91e48267012402d811306ea01dc8ec823723be02348f5408b81fa19f2024c05b084e044c1ba808b026601241bc8dbd24a2450498a90c300ee2f7c15f82010542218c4378bc11a0a497c0f8926086f3016c213811306ea04cc03782df101236f49289141253e4972045c13300b6109c1298d9301161a6a04ec1e31916067404e8e4a868701c4231421b80ee1bd449488c90d2213741cb8d0d0776113428185db0b1e15942a487d50f9e1ada099c4270266016c36e811307524c545ef8375057e0a8403b83da828f01dc1dd412b807e19345c58489025504ce213805b007e0044292821b02660444840922524ae45dc2a28146826700fc0088525001a0024088931517be495c8bb82bf054215141a08e390266346c377421b84364892171c07109761a9a074c69101d1063e00e80fd13ae063a143c06f217506ae2168140828f10c4658404980b601241948374828701dc090c4dd0c61012602d8049028601dc0a3805b084e01240a180770242138c163806b04a5050e6e2807302424942024c42700b6050c1438077009200140d54287a20e0126143803f02221b74024415ba62a0afc1f5404980e60b84334869102b601248bf4287822219a48bb4143884e1b740a1803f01aa440a0a1c42700b60a1c01f80110222050c8ba82c709c601aa143c21b21fa01cc1e9821b00e60b2c98e807320ee48745c185e1038e0b1c55b421ba47a07fe04692528387150c3c441aba20e1a148884049858e137c9479281123e249402492d6834b1a3410d41a180ee1a442704191856205820adc64b07d2249c03982e109ca0b1c1f182c311460cf429e86c10d7a1d020a4c10317e9051e1d9910e8287193497240a38d22385a044c07700e6375a02dc05b0286028c044414380b608b40a18191011302248c4414380b6051c8c490af00de0d448f5405b8286016c051c5a11c0232a4051814680b7016c8d0814300b610dc213931517be00fc15f82a11d9a46e413e85252356102c831828702b5050e02d8379028603b48724143845a06448d08497084e36f48dd9151007e46e40468975028646aa051c3ad12be052406d80a30341064670084cb0b420eb44af8b7b17e20b5a06bc1130b4232a421b853b0756035c66440ed8b4232a408980ec828f16841d6895f029210440c883fd0f1503b607681130dba0eac0a385f90f1d051e9c683ab19820692076c5a1086e14ec9c683ab0026051c0d2408980b6476417181ab00b602241cd91e908de07fc3098427262a00348f582bf05aa198c076834320d61364444408985c6016c857806f073647a423781c300de02221eac471071909f632688d68357016c87682e304fa1b74039805b084e125c09a915923ba071c0d5427d85c60e6c02d91e908de4c5413e91ea87370e6c17143c9879241aa1cdc05b0cb21b7409a842685c7016c8ef842723d602348ec41ab89ca357209ac1b904e90366221922d2456124423a80d880b70f54219805b035605d489d8427092e36f409a8667245619ec0ac842110660b8a0d5cc3b081604d61cd81ff0c26186c221822d02ea04d484186dd07a2109c24b83a90fba306c32b84ad03e206aa09ac17503fe186c1cd93710c26))) (q (ReplayFast.packedGroup 6 0x46840e383c1141a07ec0224193a44a1a4491881e103260be48b54193a44a137c247923124661ecc91291a100b20a8c5e18e210a7a178c0c941e1a462489426f8075062607848b5825986b205720f0c3af2449037e07d90ff04c648c41ab84e5246248cc08c840906d20bfc2a292ff057e45ac06f81e1194e096483c435781ae468403984e5084e0c4e2ba8666861f01bc86f4263861e042e1ad86db0ca6046413a810b05520c7c1c38262861f194c1e8430b868a23242fd4301891e017217cc29125fe17ea177c1b90d32010211cc3590056044411c42d38192010211cc397070a075207dd0ff01f6487a0f8c1f11296010207dc05301f60b4c91992252462059426384e30782094443282ff00b2083415f82a118e9086e0b28299057209449638345041e083402e8321054208262fe823918e903ee16980fb00a600bc32a8119028605cc0bb82bf09b2086c03582ef041245c2177c11106b21404177421b805e19548d4840b234d08260178655081645ca07dc209005e195408c814302e605dc15f84d909d6086c708811106b203ec177c3b507b108260178655028605cc0bb82bf09b201ac10442d38336487a155c3d107520e6498a42938d121aaa143c46f05550a16329864f1bca4982130c07300da4292122d05504c243fa06fc4e5048a33ac919923122d611d417f80df24550986033911684bf11c446488bd0ced09162728c04847f4394037909284431954017840a834716847008c390345086e8b6831322dd08268d18313234907e60368da083e701bc262849a83cb137439a41bf83c606720dcc691087902165698084835b1a44575417f8a0a31ea0bcc32118b505ae9249259230249bc26e80770ae90216013802d05a60a7c14d830f05420214128820d258e032414c4155a1162b34931413380764202096c077050d033e22380ce804f0b4c01381bd025a05fc31d864f0c120a6c653839d03ee0be40b0834b19ba0914123412d85a60d640f08c6b047e0e0c354410d84c20c02066c5450aea33ec21840a5959a4942030c0fd002a018204fc41b178102661f58680810f1cac2c6402d826a00b48e68087035a04ca043d1f1021a479404383752311021e08691e523e200b48e6808721da138c03a82c70c5604b4493833d0e6a0552043c181026a044c08691e523e21a3c21a802923b2021c4538099215d021e8f8868f021a47948ec91eb010e1b5c14882930ffd021e09a9129005a47c4347810d23ca060408983a708b2456c8ec8029086a332400d91eb097241ac0ac8b7910362f1c190816b010e048406691ec810f47c48f7808706c61ecc5e7809f014905560bc91ee821b47c4347802d026a04348c4815507d243b20aacda909da12dc5e2805723b211a4061410d828e0432016c135086a195401683a90dba07ec320805302a900b609a91f1005a479442f839121d900b609a885f21da00bc32a8143005a05cc0bb80532312456c15f84d923de1cd440c825e835b1b7425e80d483371b7425e837282ab00fc1a58d7503e60c7420c86ff0675014e21a81ac800f001c609402d805a0444609865502e608241ac81d509d60f640298111005a05cc1ac81d51c2204bc0aa419585fe07e41c94121874e044c36d935b16f22f1c1ab8120830318ec1994147874e044c144863b11ad050e0a1802f0caa044c0b98119027605dc1668221095217f464585d882870e9c089835906720f64168833e81eb060407a4135809a477a090c3350ae606dc1588c74821b044c17740eb805213b40ed828505b9033e2f685a2819b1e4c0ca40bb881e066a04ac33300b9024e2c984568123164c090406788e20e341b4404da3b20134008803f022601f48c4806723ca137434880770aea0dbc1dd91ef23d2149405d4067807e004422184990122019c4ba803708c5024608991890dba0ea402d8135239a11bc304847280cf01f48f78545088604442ad8113002247c434787b300ce0f7426c91e903724c6442782dd052614dc2f78e2c809b0134048915b012647bc8f284270ada017406781428127479426e8545084e47c45e1847918aa0172048c04d024a47947c98427012247bc36d820706ba47345bc80948123479434884dd028e137419491f107a62582026c42723e21a3c24c843723b2110c026856d2312024c06691cd012219644ba864b1b5e47ac025830b0f260ae497f84f1121a1fcc60290af08be41ac19e8bb125ae43b2066c56d2312302c23b821b21d9024e21391f10d1e126422184d909624c6425b858b012219644ba8daf019a47aa026c04d22b6109c8f8844323de156c2a28067084e47c407585450f66136427284b1263243b416e80930bde473438482bf0d660a6c2298e4081d715143d9833312c218ec15f81bf0e1213948e680eb21d901368ec804d021a462421391f10d1e144c97f84f1180a0f24857419b883e0d3423340678d1e019a026c4d909ca0134876410d884e47c42b6809d12c247bc87682bf09ca0bfa077c3330c76258409d83a7023200ac1ac8221062d013698c8427013a01340f282dc81270464249802716ee0b4c0cd829b12c2329c0fb84e905f2024c08680ef02c1086e6ab842881bf0afc06f414d89664c6464b8dc109f1037e280864f06be061c71a409584360172026c437254a00942588bc501be146c0a68095009a1bc224ec2dd2631) (q (ReplayFast.packedGroup 6 0xe9c03082c112c20a741fd84511a5e0582077c2c102c60a6a076c0ef022e0102073c019056a0b0445c803f0c4203b414d80f705e604ca025c04b056a22e414d864520f248b491982bf24561a2c073404ba45a48cc85e804b022a1a2c15c91a10fe600ae08983a700c204ec4b082bf07f649ec228802a82cb0294169409d813a48f20b1c2af039205820aec0772151056e30d85810f5a0a3a0abc32f1a5d0556322832f050608a20a7c0291991050e157827f044904ce197816080f7121428d807a82330c0c21f41178d121a3c91d410f8d1a1a2c92c410ba3821a2c8dd4107a0a2117485f40fb855e089c178829681ef051415a8bfd0c6e1914111862905360c6c1be81d71c790226044836d236903d603a8071212903be130830f211d037e1d681a281b31b641d287c101af070c3c740a98f6636b2052c1f9047d028e03784e0813b01c485f4097857e072a01ec0030079025608781be8127043c04e406182260f8a00ec01d00c102463698370810b00542194053803a31e2022d1cd0007021400140338066036201bc015031d00be4378d4e80570cf418b40218a8a09c42aa4003800600b2003c61509ad000e0038021220e00bc86c8037040e44541ac802b09ba011488b800305fe219415f81170c76093a022c3590222057201bc0212206001c01091070336445c349802f21b20d6401581110caa11fc36b8339057e081c88a80450f6a0652017c021000e441c0179117006e087488a835b0db613740298b7921c9014e3498699015100de0109103086a19541088021222a00848818007220e00bc88b804502ca000c1288865041a083c15083210412441c02e80970d32142c888402f8042066c8818007220e00bc0519114805f174446483df06524392010c09500a600bc003841500421b6c103835b22ee460404980368043001c04a8053004200bc92b926f22fe0c0403a8090812b014c010802f012a028e32986dd04ea03da04ad17f035e0962029c007008a00bc0298021012a10541d04095a4b2495c36d835b09ca2de402e8073068a01ac1b7844d11ba0afc92884710bd204ca029c021005e001c029802f000e0ca40ad805c80a7110c27a86dd024a495c329835b0a2213942eb805d038e28340fd4021805e0114003802100a6025420a80a306b2123c02e84df029e0bb416d859302a9028e083917a812b10548bb835909ca053c16d80a52101014e003802f0042014c36e8045075230b421382750b2e193c237917880a745dc34d8258804300bc00385fb25fe008420a8512804300bc003830b00ba044c2a28020805f001c0518095005e491c91e924906b61b6c11b8b79235500be0298007014600bc06b809522fe49bc247823700b9035e8bb80f524ad00be02280070146025406b81d500a6049420a802f09c6499c25c83b308d209b42d840d780a6495a051c0d700ea028c02240d7812a001c91e9259082a086a04ac007012a035c13d804481af066c0d64095833648f201bcb7900b900860ae86dd067a0d9404a4007808a001c010910301ae037c08590d9006e445206fc11101bd035e21b826905562f7c869864f22260a843da910f064e0a1a01bc545222e1a3c1b3824507ba0cf4566910e80431954017817302ee014c1e882bf09b2445417f9116800f001c21b80d7006e035c0108007084e037c085917e81af00840038437008a03bc0888d9307ce139463d80d704a6193c13440ef8042001c022842709ca035c06fc0ef01f5035e8c0868f05fe117416d82bf20ba17a48bc4021800e008406f843701ae00de01f8037035d037e8ba8207248d035e017816301be45fa010c0070042044c0a180ef22e90086003802101ae003408882fd0822460206bc0070042046406b8221008201cc8d541198d1e035e92480df23010086213819b05f9001e022800702ae049406b81190216044c21b926f0d1e04bc1d389610b3e166c4f0845d033a322c844872d0042065a08cc0d7021613948df8119068a01ac464825f057e0a148448ca70b65035e21b86dd01ae109c01f8275006e0a1420991be82af055c0d9811302ae06cc09285fb117e4b1c08c8192836717ec46492ff068a0da48e041578dba035c1e883a917be4c5432782a104860c64190832d03b201cc4328c7b2371001e02281b302ae075421b8007007e078401b924683c300fc04687bb24cd001e0ea80070772491a003c02f02c6050c00391be82af07c40f086df0a6e044c01f800d024a091c0fa92492292071c32a81570a4e0c9c5ba830d18bd078609281e12492046434782b910ca0d148d58193825e258409d859f059a27841508c8b0325078601781e100e6050c0fac2472381078632a814303c107c60f8800d007e044c0fa824786d208040398411235507d6924926d0caa07d20f8c24703e201cc8d58221238107c612381e10caa07c2123c1430473121c92241e183e200bc003840b2381075632a8653248d06ce06b81d517be066c89e82a1235601cc0d941d587a20aac32a924481f700ac1ac80fa832705840ec834b02e30c842fe412f92c2359c254931881f7046407d863b05120c6c11c829b02e2091a07dc3590056093c12681d5025e0eda06fc35907b20ce401786550232123c19f81d5025e0e5a003c02f000d011607d90ff01be489426f844309ea064c32986db040e0d6c8b585d716f2) (ReplayFast.packedGroup 6 0x390c83840afa2ca44cc0d4806f015e41c405a811f01960c8429182a108960114322822b0012073413240afa26602bc022844b019502be06b80ae823f056408f82c4816b01bc05a41ad917242c205dc111017506ae8ca824b241506960d2921710d2109a0d2d20b003e0e7a064c16105620552027c0c9009d04260648108834703241bb40cd819203320cec0c908a9066e0648204832f03243824021819200820cac0c903f904c60648130832703240f4419181920daa0c7c0c9076106360648360830b032421d417781920c920b4c0c90839058e06482f4828f03246a8413d81920a5208cc0c9094d040e064877881df005409d829b053a18a4179839515520b5a041c0c90205019606482b880bf01bc0204005800a2ec2023c015000a004a00fc1192415001631c88b90009003e06484e0800b003c0b48005003e017c023806501fa05dc0fb80110c7e0b3c0ef831c80cb10dc31e8083005a01944b9843501de10dc0ee82a303ce286c0a381c7027a43ea0a3c43522e904f60648435086e071c4a2910080cb0cf403280dd857e0472032c29f194e0a6c1f68190808f017c0b4863f00220c7c3948015073a011a02fc16901ba017c21b863d00ca020a06ec41f086e18f40b48083002218fc18d831d01ba019208ec0c91a45019621b82ee803f05a4008863f00ca007c1a6805f06350196008863f00ca0c7c18e8355047901960b48064822f032470b4065802a0e741ca8047828e0582002c4370c7a05a4041804702c643dc0b18435086e47fc903920b00e6001446e81a52421011e023806502d210641588116823312e4908411781fa00545fa4065802218fc032831b01bb037400ec37f06fa007206ec3ed002a159c0b083c71841019607e800f078a017c17383f102c1017e1c283830039011e21b863d02d2020c0b180110c7e005418f831d06f6011402f90f701fa05dc0238161079a0f3c610404782c6017c87b863f00220c7c07e8177086e482c03b91ff063a0dec00780dd0ad20474023806481bb106407e816323fe18fc008831f001e00541798117023204f406e405f82c610dc9058435240e032426f8077002218fc18e832102c610dc00a83e708ae0cb446e858b031a0a849c5805f096e06d20bbc00f02ed04f609e801c82ef0fd41fb80dc82db47fc903846f241d05a631f833282cb485417f921682c718e431e84cd0005030e06480c282bf0324146415da58e056e064829882af032413c81d082a3032414841498192087a051c0c90145051e15881488217058462e846681f70324015802d03d20a6407d905680830324020404b87de012a000c0012171032602b80c9021606e202bc0030d5a0b041208480803f103c00f8111069a059c0a88d290295014639984ed03b6051c5e285a700ae17c4028840082ab0a6c0ef829c8217042c0a7c02b00b5050e015804c81d7235c0c080ea8283048c21341378056475c0249222826712cc6fe84b0825f23e4259411988320bdc5fa41178c361f7407e801502d212dc5fa82a1006d043e858848321ed042e344921082130ae433291b906c2443a082c2a5019503ee96380fa8167297c15486fc809f0ae4432841d009e12dc0d5406580ca02cc0a040fb84ae1a840fe40cd851a04dc947928104a249ec03282bf08d2134a017c34107c200bc06640ef809203b6015802c81b3000487340d78542032e03783a3253900ae01583a90582032c3238337020a183498a800907ea03ec1888916819700ac36e82c10752035c06c80cb0f9637842df40cb8056032c076863904d103b636e8641002205b206cc3fd2629032e1d486dd05822f7c98a80d701b211442024061886a053a015c22d00561b5c32380cb16ea0b0419b86470dae01840848009122e08ac33583c280c30cdc36b80ed00c20024140810501de1c9c13380c71b31018619b86470dae245c030822a819700ac19b80cb0576050c36b881b0c8e0514119810900120b0448b815504a205841ce860d067a0fdc1fa8235042a0222084c143066e191c36b8281020a0e741ca816118ba1d54063826681df0cdc08282810c8e1b5c07740cb805603b43238337028a1b5c065881b082a042401583370dae191c0a2881b020e0102084d253236a494484081f32181041e038815c81df181c06387ad0c3613ca076c3370dae191c00b818502ae08ac15983c302c2056c1ce88d50ebd032e01583370dae206c32381450232032c8da9227025a0d42065c02b0dae0cdc40d8647028a0ef2030c2a707160f0a025c2f105ad00ae025802b0c42039c0768165007e18e431a892b11ae041a015c04b0056055c03088b901de0b040db80c901960d843da84070211018645c81168057039c076802b00c20592065d0a9224646ec8de810b0195018616080610276258415783fb02c211442fe834d1982167c097402b81da039c025802b01d6041e0648291020e045483183d5235500ae073802b2502032414640f7a27e426c216914881db012c07680e701ee0ae4099810385720104282816281ef043c149914324a60e6c93240ed81ce10540af802a8097012c00b81770c72188401f929b01da188401f8017056a2ff46f180f717ea0a6c197810305cd05de025815701de0b0445c81b7022e03b20b9d1bf1a0a4542072c3ff01ca037428a8dde82c701c48da4133a1820f7c8544117830a)))) (q (q (ReplayFast.packedGroup 6 0x24213401f80120a2200bd1df0056481a008c4ed000e076a006c0db06564c62004c017007e0044004800d05d20bf2006c009003e044400b802f009246046c9803f03de45dc4ba82531876199a004c01700120bf4088801f005e01246c9818d21b246041b4939f001a45dc1cf916b097235c2006c01f0222005c0178049022600346d484ed22d612dc5e288268013005c088801f005e01246c9818d21b246041b492bb009e1b5c0bf8113007e0024051803b1b1245dc5ba917b069245ac82e80fd006e2442027c111002e007c017911f1b2605fc8be815b258e2f0476c82a104a2095412b905d22f204ac8ba80a301de3622017c01702fe048a00fc01702fe04448b2802b00f9005e00f802b005a013c00f8017034648aa00bc03f002e25d4029827d009e487c00b804f003e00ac02d81b90222044c0069231227648cc0dd802f038241e403781b280ab432412d90ca80a7013c0dc80b521fd013e00f802b002e016c0888113007e00440048053096e12c4259812f0bda172c30d861d009e0ba46d4855900aa20e4020861f0149015600b804f003e014c25b8da902260422027c017003e014c25b84b109b2044c015805b025e12cc0dc803f008205240328151031a01bc33292ff00aa01fc02790bf010a440a027c15125fe12dc25884d9071a1a5421c90c9009e445202ad07f21061a544ba908880a7007c015801700b60044029805500d61b7c0a4815f034641fc845893d210602a4224406b803e014c0a48063a0b2065c84340558886023403980552285014e00f802b002e016c0888113007e004402984b1096604bc2f6861b00c60ba46d4855910720422031c0170226007c015805b00a604bc45784b30b92187425885ed007e01fc035807900c61b5c3858bc9027e13e203fc0170966044c00f802b00b604bc30e861b096217b4088803f001a00244ba84f9091a021407c8b1f0eed01ae00f861b09b206e4088800d0012030c0c6806b08d2440c85f80fd01f101ae00f81b90222003400481510186063497f84690d2a03e486480fd2229018e0dc804102d201bc6e74053803e00ac00b805b007e014c8a19149011a44f461d914112ea096c8a34053803e005c0dc817f0222044c01f805300aa1b5c5ba807300d6018c01b924102f6440a039c6d7003e00fc008808d05d2049c933819504ed015602a808d051605a202ac1972489014e00f8017037205fc01f84431876014c02a8063014605a40c685271b9e1ed493583410199018e00f802b002e016c528817f00220034004884f00d6132c077809b00e6018c29940738dae044401f800d00121c0c5e4866b0e9d01ae36b801f0056005c02d8a51022600fc20181b50299015632b819716ea1b5c92f4053802e007c61d81b902fe0444089803f002225d4983925d032e19a492f910f006e0414861401f802e06e40bf8111022600fc899807f008a007c8ff9211011a481c03584b70116484c36b8b7500a641c401b90f700e6125408f863280a711c467388b5251e200c1358c2701ae485201bc4cb096e03bc21282a1056e169405c80370362014c2978054811701ac25b817f003e47fc03f8045226606e408983e50a4236e403982a120e243dc045829c80d705fc00b801f23fe48440469207226601fc02281b9022600fc00484b109661364053806b2426099440388bf05be1a54039921521ee25d407e814080d7005c258801f0012044c25980a70a2a17b426c817f23fe48440469207037200fc36b84f900d603f4184854120e203fc385401f82fe48440bf90b100fe011489981b9054a032c0bf801e80ff06e40bf803f1172484485880af003f13148ff401782fe007c0159211241606e4088803f035a00ac25f8016803f06e40bf807f003e06948ff401f837205fc03f920b00ee481c1ef84dd11ba046400f91fe80ff06e40888113001a00b402481bf00fe028491e913f24b219a4883816b2102071c92b86db0c96070c2459253244a0b2492a874d03120cc419a8305020206dc0728738838f012412d9258838744fc0dc81110226489492984c3059643020b5c0a1247a09540b58471244905ae89f8cd91006057a050c1b900ee028408b921e814301fc02481b903de06e4088803f002202840b5407f80fe068c928407f8092070c924926300fe48ca0e1c1b900ee0fcc0f781b8832b0d040ca41bf8372010403b81ff244906e60bf8113232a00ac02e811302fe465401591890092470400891a1037206fc8d58c3b237221e412d91be837f1b5c089817f232a00ac8c48127034646e20dcc113237a46ec089817f232a00ac8c4804923820b2489141b58e162f2409fc309027d06ce21790bc835f068c076417f801a000c356824104160b040b0839d06a60b44379831904260a5a0b6c1f90081056626b812e829b053410c800789620b742e38006828347fc8999071008a0f6c907412580560cea069ccf70cfd02d6039804080d712c426c829f057e12cc2218175016a050424b842700d6002401f90f701a6029c858806f0586113408fc5c112ea05b205ac17509621364259829f057e110c90b812f0c3a04cc37c80d3016a002405391ff02ca42c40bf80d792ea483a05ac29f057e0a2436d82ff242902be0928017815e483c8b2913300de0b8406588030542005c90983e523fd005e3238337044a08ac128801723fe) (q (ReplayFast.packedGroup 6 0xc40c691ad004a01e40bc801e8063000c116840d005604ec4b084910bfa0ac403982d6804b000c015802d001a002c8d691af0592467a00fc003005600b4006822d090e01e4853906106422dc4077400d800600ac026800d003304ec4b082a1057e056c08e92c7067a05c40ec400d801a000c015804d0886053c1168031081a00cc36b801f073a006401281330c22184c5288533007a00dc07782b1010e15cc0b083810e0d00de01b9054807b01fc0014037831a418a019c00d0062002c001802b009a110c0a7822d003204cc0ad815f096e4b1c940887b006603bc1508bc1222606348de403380c641e2018c00d000600ac026814f00160014018815b02be4b1c940887b20f2421c84282c9211500c60068003029e1b5c00f839d072a00c420f8331010e0e0401986430142031c0e74033801a1b5c00f8031073a107c043833d000a000c015804d023a0afc14d82a11c72095401e4031872a0e7406440258006053c27c849c80331874264812e801b00342438cf100320544001814f090e01b43088dcd115e16bc22180470dae007c1c786df005601340ad813d00ca4b1c9868665004a42a48df8805238246ec3d982a50a0e040a012c003005601340a7807f01621b5c00f8395073a0e3c08a8201217a3b2476290cb219201541c6846d08d61ecc172909f0b1616440be818301764c643078bf302c20ab406882d901e62d4200cc003001a121c22180470dae007c1ca839d0056013421b8879010a05541508157036e061c036861d0d96000c015861b0c220134221800b03d604045fc816f009e136400c8255008600ca00cc003003238e419e81290346417a00cc02b00790036005800300560134221804700620064036861b0c3a003414d829f0eee0a8406282bd1b6e0e7420f82f7004a074403d8101067a38e412a815b258e2f04843402585360a840058003005601343ae815b02be0194963928f0cca343c5e08037004a038426c8ceb08d21a1c92f40378202421a006c0190886000c0a78437057e06dc006805700b600dc03d838700bd01b6001814f025e05642878007192d017e001814f0c222fe423e405b800600ac953802500be059c00d40378006053c007803700de015484f40378006057c94081728033000c26a8395194e006401b4057867a0472018c003005604ec4b084910126031416a8417006217f2023c003029e00ac116840d0922053201dc003005608b419d80c5083e251a01ad06719f2419200cc33d01b9002e01a800b000600ac0169141227e10dc01d8879228a056c0af92c7250221ec82c856d2286448c89d8019031a426c00290d28077451c001802b005a01248a48035227e002c8a08163002604e482c803b21a60b1c1df82ff107a44f201dc003002641640a8914104fa44f401d9123008e447c0128009227613c484d40478092096c8a4403b800601248a4809304b6447a01ac00b000600ac0168049093200d48a09149228e011c89e84dd0382447c0b182ff11b20afc163803b21a6448c5cb81e3019e359a023c64d2276004c82c80230012009a01ac0352276057c94784dd180a03a482c909b000a030486940358006002c015802d228244f432586db00fa416401180092276009e171909a8033056c96382a5098a0fe40ec86e702ed0056001802b005a004e0a48002801706bc001c041006a000c01a8015008e002c5dc80e70111002e01a86ad00ae0de401382b5003224bc0a2800b0116004c4b4823b02c20e740cc4027806a011c00a80270111015e1208034808f00d435680470c9e09cc322892f00ae0acc0c5805b02c20b4412483f70119016e322805b19ee14743164057806a011c13986ad02a619d408d829c808f00d41208035068e00d40de82b505420054023805700da430202bd1092122442c17584c521f9011e038807501ea425c17584b9211d00d68ff80150356121c01a91fe808b01c423d4035802a482c909921108b6054200ec15d1781005602b9211006a42c40738045005e47fc0239195013e1b5c00f8395073a00541588161010e15cc1c083c30c86483c086806520e20d1400e90f6802b015c04f86d7003e0e54023803521620a6c05184b7096212cc73680ad0156005418340a380ae47fc01a90b101ce011490880a3241e06149038081021a41c2051c29b057e015c04f86d723fe00d4858802f086e190c43c80d501de059490380c320e211140cf409f80ae47fc01a90b101ce01148999211005e485c9098265013e074c3c982a1127624dc9cf930d088212dc0a3404780ae47fc899802f242e00d485880e7008a484409d84870542027c909403580ae00d489940098012011a050c0090215026e00480fa81230024059408d801202da013c009004d022e0048e68810f0024233408580120242040c00907ad01fe004813080fb00240c9407b80120aa203cc00914bd00c6004803080e70024101406b8012322a033c00918250016004800480bf00240a540138012004a029c009063500d602b91ff0012015c02f919500a6011403c9211086e037c90b8035002e019c04090711256043a01ac00900f210dc477804100da43dc6c38da909da09f44fa807b08c200d4043405380ae01ac02b9211062a014a035c05f2329016e137864f01a5014e09d848705422f04909404f81c612c201fc02b00b900de0048316805f) (ReplayFast.packedGroup 5 0x17434c8116802f000c015906b004200640008035000e0184019801b2112048400b8062806b054482a80070c564202019c003005641ac010801900020604017908b000e00a400b80c300c611a436b846503da2de2010c06520c6001c01c9080803300640014017a10a12e4840401182920042000c021000608b400b800102a2004c83f80050c56440a000c0010043001c91e4001a17e000403884bb0932000c116801700924924015842d027a063c02e880b0b1603c40d38c3f011d0006001803502a2000487d8007243a0e248cf80330ada008201ac035000a00cc83a403582a243ec3158007243900ce001802b0026475a018c0030043001c018802120f2001485e921f006612fc9164033800a011485e4031806241fc002809d008100c6010802b026a00bc015813d0272045c0ce807700ba085c29e803100aa1514002908880630e9c018905d017a32fa018c3a7000a4324865909f03ca025404b8e4a8043420491e802b23ca489400290c124ae020c0d1862103020e9c928802122ee078c0358e4a804b2de4227401f83420172008c143000500360768002800f000c015802d001a007c0408003005608b40a7802300ce014420684910016004421b8065004a0a6c14e82bf00620e74003403180ca1fcc43281510dae049c018833d00a60c84107825701b242aa018d2d70462095c8734007800608b4006801f0102053c011806700a2002c21b8011081a00ac2488065004a0a6c16b841f00da187470a829d00960afc00384d9017e00ec01886490aee00ca003c003029e001c98c403388460bfc21091c70592472a018c0231072122434380690ade024429740258fe6219401582a1057a0bec5e0820d03b2107c17b82570642009496b833d00a601e403d863b0c6e02648e14025a1ce127c889401f801600340018011029e08b4075840d003e019443287f310f6418c09d896100620ac45fd401f8006053c075802b0922007c36b812702da026a00fc00300ca21943f9887b006a413a008c17500060034008801f0102063400191110692415200fc00d001602d40ba80110006058c4058175014a444487f87bf21250046001814f01d60014008400d80160034001802b005a007c01292430006053c9248033006e001485f40378006052483f4033835201bc90f8369101a331a012c00d24860094001802b005a003400580332356003411c40338592487a012c003005600b4006814f001649348d984870065007e001802b005a00340a7800b003e49340128033a49e0c8c09b4025800600340a7801f220a121c0c691b2803f000c015802d001a056c0af92c7250221ec881825d067a))) (q (q (ReplayFast.packedGroup 3 0x160008031002a1b6c1998003000e00140068017025a003a00bc03f000500560008031002a001c00090810006003c0389050802b001c84080070db6000c0158015069e009200ac007000600ac00f86db0006048440d8b79024a0cf406e88c2801b00540068007002e006400080230012000c017802b0036008407b805c8043000401180090302009c89f401b80460024001802b003601741d38181053a121c150801d24aa0b8c863401b82ea006c04190c0803705d408380408033005c003801b000a008486080190105008600b800700360084001802b03de006402e4021800a00bc92c80e92195006e00c80030056) (ReplayFast.packedGroup 2 0x489470d85f3045e0eac2d181c51ace0172000c00d0002001c9124001800a003487f8499005e000400580590335002e2438005001e002c001802b005a0044003801d054204ec8da818d220d00460039254801f0014000800b0932000c015802d0856444c032801d054204ec4798016800b001400180110001)) (q (ReplayFast.packedGroup 1 0xac00691d9002641e40038009244a0d0c85e40058002000c015800d23b200bc91990ff058e0f2c0af81510322095c40892bb20f248ac00385e11072) (ReplayFast.packedGroup 0 0x400280290006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42443 : (runProg 6 (evenMask 217) (s42443,get4 s42443 0) p42443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h41 h50 h51 h55 h57 h69 h74 h85 h89 h98 h105 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s42443 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3351,Z6598,(R u1 Z13 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4212,(R (R Z7592 u98 98) u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),Z5104,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2457 48),Z5809,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z261,Z3528,(R (R Z6856 u41 41) u105 105),Z261⟩,⟨Z1029,Z4457,Z1029,Z1029⟩,⟨Z1850,Z5267,Z1850,Z1850⟩,⟨Z2677,Z5978,Z2677,Z2677⟩⟩,⟨⟨Z385,Z3765,Z7137,Z385⟩,⟨(R u96 Z1247 96),Z4685,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z5459,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2992,Z6148,Z2992,Z2992⟩⟩,⟨⟨Z632,Z3981,(R (R Z7382 u41 41) u105 105),Z632⟩,⟨(R u96 Z1446 96),Z4860,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),Z5683,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3141,Z6344,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,(R (R (R Z6635 u41 41) u105 105) u118 118),(R u65 Z117 65)⟩,⟨Z927,Z4241,(R Z7738 u98 98),Z927⟩,⟨(R u96 Z1653 96),Z5147,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),Z5831,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z292,Z3591,Z6932,Z292⟩,⟨Z1095,Z4525,Z1095,Z1095⟩,⟨Z1881,Z5308,Z1881,Z1881⟩,⟨Z2750,Z6026,Z2750,Z2750⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3821,(R Z7188 u74 74),(R (R Z483 u2 2) u9 9)⟩,⟨Z1307,Z4715,Z1307,Z1307⟩,⟨(R u112 Z2076 112),Z5543,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3028,(R Z6198 u74 74),Z3028,Z3028⟩⟩,⟨⟨(R Z668 u69 69),Z4041,(R (R (R Z7446 u41 41) u98 98) u105 105),(R Z668 u69 69)⟩,⟨(R u89 Z1505 89),Z4916,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2341,Z5714,Z2341,Z2341⟩,⟨Z3184,Z6392,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3445,(R Z6686 u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨Z979,Z4309,(R (R Z7776 u41 41) u105 105),Z979⟩,⟨(R (R Z1737 u2 2) u50 50),Z5189,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z5859,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨(R Z321 u3 3),Z3644,(R (R Z7009 u41 41) u105 105),(R Z321 u3 3)⟩,⟨(R u55 Z1155 55),Z4583,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1936,Z5360,Z1936,Z1936⟩,⟨Z2840,Z6070,Z2840,Z2840⟩⟩,⟨⟨Z547,Z3855,(R (R (R Z7272 u41 41) u74 74) u105 105),Z547⟩,⟨Z1380,Z4746,Z1380,Z1380⟩,⟨Z2207,Z5565,Z2207,Z2207⟩,⟨Z3051,(R Z6254 u98 98),Z3051,Z3051⟩⟩,⟨⟨Z721,Z4107,(R (R Z7473 u41 41) u105 105),Z721⟩,⟨(R u32 Z1534 32),Z5001,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),Z5746,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3250,Z6440,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z188,Z3493,Z6784,Z188⟩,⟨Z1005,Z4389,(R (R Z7821 u41 41) u105 105),Z1005⟩,⟨Z1813,Z5242,Z1813,Z1813⟩,⟨Z2648,Z5891,Z2648,Z2648⟩⟩,⟨⟨(R Z349 u69 69),Z3679,Z7073,(R Z349 u69 69)⟩,⟨(R u32 Z1210 32),Z4641,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u55 Z1991 55),Z5391,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2958,Z6108,Z2958,Z2958⟩⟩,⟨⟨Z588,Z3874,Z7318,Z588⟩,⟨Z1406,Z4788,Z1406,Z1406⟩,⟨Z2242,Z5621,Z2242,Z2242⟩,⟨Z3104,Z6295,Z3104,Z3104⟩⟩,⟨⟨Z749,Z4172,Z7537,Z749⟩,⟨(R u32 Z1577 32),Z5061,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),Z5779,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3318,(R Z6560 u98 98),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,Z6608,(R u65 Z21 65)⟩,⟨Z894,Z4221,Z7604,Z894⟩,⟨(R u32 Z1633 32),Z5127,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2465 48),Z5814,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z268 u2 2),Z3536,(R (R Z6867 u41 41) u105 105),(R Z268 u2 2)⟩,⟨Z1036,Z4489,Z1036,Z1036⟩,⟨Z1854,Z5274,Z1854,Z1854⟩,⟨(R u55 (R u49 Z2682 49) 55),Z5996,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨Z403,Z3773,Z7146,Z403⟩,⟨(R u89 Z1286 89),Z4693,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u48 Z2047 48),Z5479,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2996,Z6160,Z2996,Z2996⟩⟩,⟨⟨(R Z640 u9 9),Z3995,(R (R Z7404 u41 41) u105 105),(R Z640 u9 9)⟩,⟨(R u96 Z1456 96),Z4865,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),Z5694,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3153 u117 117),Z6352,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,(R (R Z6646 u41 41) u105 105),(R u65 Z127 65)⟩,⟨(R Z933 u81 81),Z4249,(R Z7747 u98 98),(R Z933 u81 81)⟩,⟨(R u96 Z1657 96),Z5160,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),Z5836,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3616,(R (R Z6939 u41 41) u105 105),(R Z296 u69 69)⟩,⟨(R Z1119 u21 21),Z4536,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1896,Z5332,Z1896,Z1896⟩,⟨(R Z2757 u50 50),Z6038,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z519,Z3825,(R (R (R Z7208 u41 41) u74 74) u105 105),Z519⟩,⟨(R Z1328 u25 25),Z4720,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R Z2157 u41 41),Z5551,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3035,(R Z6210 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z676,Z4049,(R Z7452 u98 98),Z676⟩,⟨(R u89 (R u85 Z1510 85) 89),Z4932,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2345,Z5726,Z2345,Z2345⟩,⟨(R Z3206 u118 118),(R Z6410 u98 98),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z175,Z3452,Z6708,Z175⟩,⟨(R Z984 u81 81),Z4339,(R (R Z7781 u41 41) u105 105),(R Z984 u81 81)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5198,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R Z2574 u98 98) u118 118),Z5863,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩⟩,⟨⟨Z331,Z3651,(R (R Z7020 u41 41) u105 105),Z331⟩,⟨(R u55 Z1168 55),Z4605,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z1954,Z5369,Z1954,Z1954⟩,⟨Z2866,(R (R Z6075 u41 41) u105 105),Z2866,Z2866⟩⟩,⟨⟨Z557,Z3860,(R (R (R Z7277 u41 41) u74 74) u105 105),Z557⟩,⟨(R Z1386 u25 25),Z4757,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R Z2212 u41 41),Z5573,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3077,(R (R Z6266 u41 41) u105 105),Z3077,Z3077⟩⟩,⟨⟨Z736,Z4123,(R Z7482 u118 118),Z736⟩,⟨(R u96 Z1548 96),Z5014,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),Z5752,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3261 u119 119),Z6448,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z192,Z3500,Z6793,Z192⟩,⟨Z1014,Z4401,(R (R (R Z7826 u41 41) u105 105) u118 118),Z1014⟩,⟨Z1818,Z5253,Z1818,Z1818⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z5934 u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z354,Z3719,Z7082,Z354⟩,⟨(R u32 Z1218 32),Z4653,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,Z5404,Z2007,Z2007⟩,⟨(R (R Z2968 u50 50) u57 57),Z6118,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z600,Z3879,(R Z7354 u98 98),Z600⟩,⟨(R u32 Z1418 32),Z4794,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2249 48),Z5646,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,Z6314,Z3109,Z3109⟩⟩,⟨⟨Z772,Z4181,(R (R Z7546 u41 41) u105 105),Z772⟩,⟨(R u32 Z1581 32),Z5067,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),Z5785,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,(R Z6568 u98 98),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,Z6624,(R u65 Z32 65)⟩,⟨(R (R Z908 u2 2) u50 50),Z4227,(R (R (R Z7613 u41 41) u105 105) u118 118),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1645 96),Z5138,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),Z5823,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z284,Z3542,Z6893,Z284⟩,⟨Z1040,Z4503,Z1040,Z1040⟩,⟨(R Z1867 u98 98),Z5286,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6006,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3799,(R (R (R Z7153 u41 41) u105 105) u118 118),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1293 89),Z4699,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2061 112),Z5508,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,Z6168,Z3005,Z3005⟩⟩,⟨⟨Z647,Z4011,Z7410,Z647⟩,⟨(R (R Z1487 u21 21) u25 25),Z4875,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2311,Z5701,Z2311,Z2311⟩,⟨Z3158,Z6372,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z139,Z3427,(R Z6656 u118 118),Z139⟩,⟨(R Z958 u51 51),Z4275,(R (R (R Z7752 u41 41) u98 98) u105 105),(R Z958 u51 51)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5173,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2501 49),Z5849,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z300,Z3620,(R (R Z6964 u41 41) u105 105),Z300⟩,⟨(R u85 Z1124 85),Z4545,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5337,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u55 Z2796 55),Z6046,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3830,(R Z7219 u74 74),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1337 89),Z4729,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2183 u98 98) u105 105),Z5557,(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨Z3043,(R Z6224 u74 74),Z3043,Z3043⟩⟩,⟨⟨Z680,Z4071,Z7459,Z680⟩,⟨(R u32 Z1520 32),Z4943,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),Z5733,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3211,Z6420,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z180,Z3460,(R (R Z6724 u41 41) u105 105),Z180⟩,⟨Z989,Z4353,(R (R Z7797 u41 41) u105 105),Z989⟩,⟨Z1797,Z5211,Z1797,Z1797⟩,⟨(R u113 Z2615 113),Z5868,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z335,Z3658,(R Z7040 u74 74),Z335⟩,⟨(R u85 Z1185 85),Z4619,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5376,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R Z2892 u118 118),Z6090,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z562,Z3864,(R (R Z7300 u41 41) u105 105),Z562⟩,⟨Z1394,Z4767,Z1394,Z1394⟩,⟨Z2233,Z5582,Z2233,Z2233⟩,⟨Z3086,(R Z6274 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z740,Z4148,Z7498,Z740⟩,⟨(R u96 Z1558 96),Z5043,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),Z5764,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6540 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3506,(R (R Z6811 u41 41) u105 105),(R u1 Z201 1)⟩,⟨Z1018,Z4411,Z1018,Z1018⟩,⟨Z1822,Z5259,Z1822,Z1822⟩,⟨Z2668,Z5958,Z2668,Z2668⟩⟩,⟨⟨Z366,Z3756,Z7092,Z366⟩,⟨(R u96 Z1232 96),Z4669,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2024 u119 119),Z5409,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2978,(R Z6132 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z616,Z3886,(R Z7360 u98 98),Z616⟩,⟨(R u32 Z1425 32),Z4828,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),Z5658,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3119,(R (R Z6324 u41 41) u105 105),Z3119,Z3119⟩⟩,⟨⟨Z777,Z4193,(R (R Z7551 u41 41) u105 105),Z777⟩,⟨(R u96 Z1601 96),Z5071,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),Z5792,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3327,Z6578,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3390,(R (R Z6631 u41 41) u105 105),(R u65 Z67 65)⟩,⟨Z923,Z4235,(R Z7624 u118 118),Z923⟩,⟨(R u96 Z1649 96),Z5143,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),Z5827,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z288,Z3574,(R Z6904 u74 74),Z288⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4512,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1871,Z5303,Z1871,Z1871⟩,⟨Z2743,Z6018,Z2743,Z2743⟩⟩,⟨⟨Z475,Z3813,(R Z7166 u118 118),Z475⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4707,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2070 112),Z5529,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6180 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z656,Z4029,Z7420,Z656⟩,⟨(R u85 Z1500 85),Z4904,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2329,Z5706,Z2329,Z2329⟩,⟨Z3175,(R (R Z6376 u41 41) u105 105),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z160,Z3436,Z6672,Z160⟩,⟨Z967,Z4299,(R (R Z7761 u98 98) u118 118),Z967⟩,⟨Z1723,Z5184,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z5855,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3637,(R Z6992 u98 98),Z309⟩,⟨Z1133,Z4569,Z1133,Z1133⟩,⟨Z1930,Z5353,Z1930,Z1930⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6051,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z541,Z3847,(R Z7226 u74 74),Z541⟩,⟨Z1348,Z4734,Z1348,Z1348⟩,⟨(R (R (R Z2187 u74 74) u98 98) u105 105),Z5561,(R (R (R Z2187 u74 74) u98 98) u105 105),(R (R (R Z2187 u74 74) u98 98) u105 105)⟩,⟨Z3047,Z6239,Z3047,Z3047⟩⟩,⟨⟨Z697,Z4085,(R (R Z7468 u41 41) u105 105),Z697⟩,⟨(R u32 Z1530 32),Z4956,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2359 48),Z5742,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u55 Z3226 55),Z6428,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩⟩,⟨⟨⟨Z184,Z3467,(R (R (R Z6757 u41 41) u74 74) u105 105),Z184⟩,⟨Z996,Z4367,(R (R Z7802 u41 41) u105 105),Z996⟩,⟨Z1808,Z5230,Z1808,Z1808⟩,⟨Z2628,Z5872,Z2628,Z2628⟩⟩,⟨⟨Z345,Z3665,(R (R Z7061 u41 41) u105 105),Z345⟩,⟨Z1201,Z4629,Z1201,Z1201⟩,⟨Z1977,Z5381,Z1977,Z1977⟩,⟨(R u113 Z2930 113),Z6100,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z567,Z3869,(R Z7310 u98 98),Z567⟩,⟨(R u89 Z1400 89),Z4774,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2238 u105 105),Z5597,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3099,Z6288,Z3099,Z3099⟩⟩,⟨⟨Z745,Z4161,(R (R (R Z7524 u41 41) u98 98) u105 105),Z745⟩,⟨(R u32 Z1573 32),Z5055,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2401,Z5775,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z6544 u41 41) u98 98) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3512,(R (R (R Z6841 u41 41) u98 98) u105 105),Z247⟩,⟨Z1024,Z4419,Z1024,Z1024⟩,⟨Z1839,Z5263,Z1839,Z1839⟩,⟨Z2673,Z5966,Z2673,Z2673⟩⟩,⟨⟨Z378,Z3761,Z7106,Z378⟩,⟨(R u96 Z1241 96),Z4676,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2028 u119 119),Z5414,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2987,Z6140,Z2987,Z2987⟩⟩,⟨⟨Z621,Z3973,(R (R Z7377 u41 41) u105 105),Z621⟩,⟨(R u32 Z1432 32),Z4848,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),Z5671,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3127 u57 57),(R Z6332 u118 118),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4203,Z7564,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),Z5083,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),Z5801,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3335,Z6590,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3352,Z6600,(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4213,(R Z7594 u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1628 32),Z5105,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2458 48),Z5811,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z262,Z3531,(R (R Z6863 u41 41) u105 105),Z262⟩,⟨Z1030,Z4461,Z1030,Z1030⟩,⟨Z1851,Z5269,Z1851,Z1851⟩,⟨Z2678,(R Z5990 u98 98),Z2678,Z2678⟩⟩,⟨⟨Z391,Z3767,(R (R Z7138 u41 41) u105 105),Z391⟩,⟨(R u89 Z1281 89),Z4687,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2041 48),Z5464,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2993,(R Z6150 u118 118),Z2993,Z2993⟩⟩,⟨⟨Z633,Z3983,Z7398,Z633⟩,⟨(R u96 Z1450 96),Z4861,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),Z5684,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3144,Z6346,Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3397,(R (R (R Z6636 u41 41) u105 105) u118 118),(R u65 Z118 65)⟩,⟨(R Z930 u81 81),Z4243,(R Z7740 u98 98),(R Z930 u81 81)⟩,⟨(R u96 Z1654 96),Z5148,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),Z5832,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z293,Z3613,Z6933,Z293⟩,⟨Z1113,Z4529,Z1113,Z1113⟩,⟨Z1885,Z5309,Z1885,Z1885⟩,⟨Z2754,Z6030,Z2754,Z2754⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3822,(R (R (R Z7195 u41 41) u74 74) u105 105),(R (R Z484 u2 2) u9 9)⟩,⟨Z1321,Z4716,Z1321,Z1321⟩,⟨Z2136,Z5547,Z2136,Z2136⟩,⟨Z3031,(R Z6204 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R Z669 u69 69),Z4043,(R Z7447 u98 98),(R Z669 u69 69)⟩,⟨(R u85 Z1506 85),Z4921,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2342 u105 105),Z5720,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3190,Z6394,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3446,(R Z6688 u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨Z980,Z4311,(R (R (R Z7777 u41 41) u105 105) u118 118),Z980⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z5860,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3645,(R (R Z7016 u41 41) u105 105),(R Z322 u3 3)⟩,⟨(R u55 Z1158 55),Z4587,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨Z1941,Z5362,Z1941,Z1941⟩,⟨(R u55 Z2841 55),Z6072,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z548,Z3856,(R (R (R (R Z7273 u41 41) u74 74) u105 105) u118 118),Z548⟩,⟨(R Z1381 u25 25),Z4751,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2208,Z5568,Z2208,Z2208⟩,⟨Z3052,Z6258,Z3052,Z3052⟩⟩,⟨⟨(R Z723 u74 74),Z4113,Z7476,(R Z723 u74 74)⟩,⟨(R u32 Z1535 32),Z5002,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),Z5747,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3258 u119 119),Z6442,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z189,Z3495,(R (R Z6786 u41 41) u105 105),Z189⟩,⟨Z1010,Z4391,(R (R Z7822 u41 41) u105 105),Z1010⟩,⟨Z1814,Z5247,Z1814,Z1814⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z5914 u98 98),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z350 u69 69),Z3708,Z7074,(R Z350 u69 69)⟩,⟨(R u32 Z1212 32),Z4643,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u55 Z1993 55),Z5393,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2959,Z6110,Z2959,Z2959⟩⟩,⟨⟨Z590,Z3875,Z7319,Z590⟩,⟨Z1411,Z4789,Z1411,Z1411⟩,⟨(R u48 Z2243 48),Z5624,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,Z6298,Z3105,Z3105⟩⟩,⟨⟨Z761,Z4173,Z7538,Z761⟩,⟨(R u32 Z1578 32),Z5062,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),Z5780,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3319,(R Z6562 u98 98),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R Z6610 u118 118),(R u65 Z23 65)⟩,⟨(R Z905 u50 50),Z4223,(R (R Z7605 u41 41) u105 105),(R Z905 u50 50)⟩,⟨(R u32 Z1642 32),Z5128,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),Z5815,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z269 u2 2),Z3538,(R (R Z6868 u41 41) u105 105),(R Z269 u2 2)⟩,⟨Z1037,Z4493,Z1037,Z1037⟩,⟨Z1864,Z5280,Z1864,Z1864⟩,⟨(R u49 Z2686 49),Z6000,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z404,Z3774,(R Z7147 u118 118),Z404⟩,⟨(R u89 Z1287 89),Z4695,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2048 48),Z5480,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2997,Z6162,Z2997,Z2997⟩⟩,⟨⟨(R Z643 u9 9),Z4003,(R Z7406 u118 118),(R Z643 u9 9)⟩,⟨(R u96 Z1457 96),Z4866,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,Z5695,Z2295,Z2295⟩,⟨(R Z3155 u117 117),(R Z6362 u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3418,(R (R Z6648 u41 41) u105 105),(R u65 Z128 65)⟩,⟨(R Z934 u81 81),Z4251,(R (R (R Z7748 u41 41) u98 98) u105 105),(R Z934 u81 81)⟩,⟨(R u96 Z1658 96),Z5161,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),Z5837,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3617,Z6940,(R Z297 u69 69)⟩,⟨(R Z1120 u21 21),Z4537,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1897,Z5334,Z1897,Z1897⟩,⟨(R Z2759 u50 50),Z6040,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z522,Z3827,(R Z7213 u74 74),Z522⟩,⟨(R Z1329 u25 25),Z4721,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2158 u41 41),Z5554,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3037,(R Z6212 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z677,Z4053,(R (R Z7454 u41 41) u105 105),Z677⟩,⟨(R u89 Z1511 89),Z4940,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R Z2346 u105 105),Z5727,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3207,(R Z6412 u98 98),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z177,Z3454,Z6710,Z177⟩,⟨(R Z985 u81 81),Z4341,(R Z7782 u118 118),(R Z985 u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5201,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2603 113),Z5864,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z332,Z3652,(R (R Z7021 u41 41) u105 105),Z332⟩,⟨(R Z1169 u21 21),Z4613,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1959,Z5370,Z1959,Z1959⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z6076 u41 41) u105 105),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z559,Z3861,(R (R Z7278 u74 74) u118 118),Z559⟩,⟨(R u89 Z1388 89),Z4758,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2223,Z5574,Z2223,Z2223⟩,⟨Z3078,(R (R Z6268 u41 41) u105 105),Z3078,Z3078⟩⟩,⟨⟨Z737,Z4124,Z7486,Z737⟩,⟨(R u96 Z1549 96),Z5015,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),Z5757,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3262 u119 119),(R Z6534 u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z193,Z3501,(R (R Z6799 u41 41) u105 105),Z193⟩,⟨Z1015,Z4403,(R (R Z7830 u41 41) u105 105),Z1015⟩,⟨Z1819,Z5255,Z1819,Z1819⟩,⟨Z2663,Z5942,Z2663,Z2663⟩⟩,⟨⟨Z356,Z3733,Z7086,Z356⟩,⟨(R u32 Z1219 32),Z4657,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2014,Z5405,Z2014,Z2014⟩,⟨(R (R Z2970 u50 50) u57 57),Z6119,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z3880,(R (R (R Z7355 u41 41) u98 98) u105 105),(R Z612 u74 74)⟩,⟨(R u32 Z1419 32),Z4803,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2253 48),Z5648,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3113,Z6318,Z3113,Z3113⟩⟩,⟨⟨Z773,Z4185,(R (R (R Z7547 u41 41) u105 105) u118 118),Z773⟩,⟨(R u32 Z1582 32),Z5068,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),Z5787,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3323,Z6572,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3385,Z6628,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z920,Z4229,(R (R Z7615 u41 41) u105 105),Z920⟩,⟨(R u96 Z1646 96),Z5139,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),Z5824,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z285,Z3564,(R (R Z6894 u41 41) u105 105),Z285⟩,⟨Z1041,Z4505,Z1041,Z1041⟩,⟨(R Z1868 u98 98),Z5293,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2698 49),Z6008,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3800,(R (R Z7155 u41 41) u105 105),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1296 89),Z4701,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u112 Z2064 112),Z5511,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,(R Z6170 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z648,Z4017,(R Z7413 u98 98),Z648⟩,⟨(R (R Z1488 u21 21) u25 25),Z4878,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2315,Z5702,Z2315,Z2315⟩,⟨Z3163,(R (R Z6373 u41 41) u105 105),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z141,Z3428,Z6664,Z141⟩,⟨(R (R Z959 u3 3) u51 51),Z4281,(R (R (R Z7753 u41 41) u98 98) u105 105),(R (R Z959 u3 3) u51 51)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5174,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z5852,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z302,Z3632,(R Z6966 u118 118),Z302⟩,⟨(R u85 Z1126 85),Z4547,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5338,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u55 Z2797 55),Z6048,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3832,(R (R (R Z7220 u41 41) u74 74) u105 105),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1338 89),Z4731,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),Z5558,(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,⟨Z3044,(R Z6228 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z693,Z4077,Z7460,Z693⟩,⟨(R u32 Z1521 32),Z4946,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),Z5738,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u55 Z3222 55),(R (R Z6422 u41 41) u105 105),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨Z181,Z3462,Z6734,Z181⟩,⟨Z991,Z4355,(R (R (R Z7798 u41 41) u105 105) u118 118),Z991⟩,⟨Z1798,Z5217,Z1798,Z1798⟩,⟨(R u113 Z2616 113),Z5869,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z336,Z3660,(R (R (R Z7046 u41 41) u74 74) u105 105),Z336⟩,⟨(R u85 Z1186 85),Z4620,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1974 u118 118),Z5377,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2921 113),Z6092,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z563,Z3865,Z7301,Z563⟩,⟨(R u89 Z1397 89),Z4768,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2235,Z5583,Z2235,Z2235⟩,⟨Z3092,(R Z6276 u118 118),Z3092,Z3092⟩⟩,⟨⟨Z741,Z4149,Z7499,Z741⟩,⟨(R u96 Z1559 96),Z5046,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),Z5765,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z6541 u41 41) u98 98) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3508,Z6815,(R u1 Z205 1)⟩,⟨Z1019,Z4413,Z1019,Z1019⟩,⟨Z1824,Z5260,Z1824,Z1824⟩,⟨Z2670,Z5960,Z2670,Z2670⟩⟩,⟨⟨Z374,Z3758,Z7093,Z374⟩,⟨(R u96 Z1235 96),Z4671,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2025,Z5411,Z2025,Z2025⟩,⟨Z2983,Z6134,Z2983,Z2983⟩⟩,⟨⟨(R Z617 u74 74),Z3902,(R Z7361 u98 98),(R Z617 u74 74)⟩,⟨(R u32 Z1426 32),Z4839,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),Z5666,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3120,Z6326,Z3120,Z3120⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4195,(R Z7552 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),Z5072,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),Z5793,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3328,Z6580,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3392,(R (R Z6632 u41 41) u105 105),(R (R Z87 u74 74) u98 98)⟩,⟨Z924,Z4236,Z7631,Z924⟩,⟨(R u96 Z1650 96),Z5144,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),Z5828,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z289,Z3575,(R (R (R Z6910 u41 41) u74 74) u105 105),Z289⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4513,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1873,Z5304,Z1873,Z1873⟩,⟨Z2744,Z6020,Z2744,Z2744⟩⟩,⟨⟨Z478,Z3816,(R Z7174 u74 74),Z478⟩,⟨(R u89 (R Z1304 u81 81) 89),Z4708,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u112 Z2071 112),Z5537,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6182 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z660,Z4031,Z7421,Z660⟩,⟨(R u85 Z1501 85),Z4905,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2330,Z5707,Z2330,Z2330⟩,⟨Z3176,Z6378,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z161,Z3437,(R Z6680 u118 118),Z161⟩,⟨Z968,Z4301,(R (R Z7762 u98 98) u118 118),Z968⟩,⟨(R Z1734 u2 2),Z5185,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u113 Z2512 113),Z5856,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z310,Z3639,(R Z6993 u98 98),Z310⟩,⟨Z1138,Z4572,Z1138,Z1138⟩,⟨Z1931,Z5355,Z1931,Z1931⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z6062 u98 98),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z542,Z3848,(R (R (R (R Z7250 u41 41) u74 74) u98 98) u105 105),Z542⟩,⟨(R Z1359 u74 74),Z4740,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2188 u74 74) u98 98),Z5562,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3048,Z6240,Z3048,Z3048⟩⟩,⟨⟨Z706,Z4089,(R (R (R Z7469 u41 41) u105 105) u118 118),Z706⟩,⟨(R u32 Z1531 32),Z4969,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),Z5743,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u55 Z3228 55),(R Z6430 u118 118),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨Z185,Z3488,(R Z6758 u74 74),Z185⟩,⟨Z999,Z4375,(R Z7811 u118 118),Z999⟩,⟨Z1809,Z5236,Z1809,Z1809⟩,⟨Z2645,Z5874,Z2645,Z2645⟩⟩,⟨⟨Z346,Z3668,Z7068,Z346⟩,⟨(R u32 Z1203 32),Z4632,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u55 Z1980 55),Z5386,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6102 u74 74),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z573,Z3870,(R (R Z7313 u41 41) u105 105),Z573⟩,⟨(R u89 Z1401 89),Z4776,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2239 u105 105),Z5603,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3100,Z6290,Z3100,Z3100⟩⟩,⟨⟨Z746,Z4165,(R Z7525 u98 98),Z746⟩,⟨(R u32 Z1574 32),Z5056,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),Z5776,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6546 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z249,Z3514,(R Z6846 u98 98),Z249⟩,⟨Z1025,Z4425,Z1025,Z1025⟩,⟨Z1841,Z5264,Z1841,Z1841⟩,⟨Z2674,Z5968,Z2674,Z2674⟩⟩,⟨⟨Z379,Z3762,(R Z7128 u98 98),Z379⟩,⟨(R u96 Z1242 96),Z4677,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2029 u119 119),Z5416,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2988,(R (R Z6142 u41 41) u105 105),Z2988,Z2988⟩⟩,⟨⟨Z622,Z3975,(R (R (R Z7378 u41 41) u105 105) u118 118),Z622⟩,⟨(R u96 Z1440 96),Z4849,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),Z5674,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3130 u57 57),Z6338,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4205,Z7566,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),Z5091,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),Z5803,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3337,Z6592,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3357,(R (R Z6602 u41 41) u105 105),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4217,(R Z7596 u98 98),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1629 32),Z5117,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),Z5812,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z263,Z3533,(R (R (R Z6864 u41 41) u105 105) u118 118),Z263⟩,⟨Z1031,Z4465,Z1031,Z1031⟩,⟨Z1852,Z5271,Z1852,Z1852⟩,⟨Z2679,(R Z5992 u98 98),Z2679,Z2679⟩⟩,⟨⟨Z400,Z3769,Z7144,Z400⟩,⟨(R u89 Z1283 89),Z4689,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2044 48),Z5476,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2994,(R Z6152 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z634,Z3987,(R Z7401 u98 98),Z634⟩,⟨(R u96 Z1451 96),Z4862,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),Z5686,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3147,Z6348,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3399,(R (R Z6642 u41 41) u105 105),(R u65 Z125 65)⟩,⟨(R Z931 u81 81),Z4245,(R (R (R Z7741 u41 41) u98 98) u105 105),(R Z931 u81 81)⟩,⟨(R u96 Z1655 96),Z5150,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),Z5833,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3614,(R Z6936 u98 98),(R Z294 u69 69)⟩,⟨Z1114,Z4533,Z1114,Z1114⟩,⟨Z1892,Z5312,Z1892,Z1892⟩,⟨(R Z2755 u50 50),(R Z6034 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z512,Z3823,(R Z7196 u74 74),Z512⟩,⟨Z1324,Z4717,Z1324,Z1324⟩,⟨Z2154,Z5548,Z2154,Z2154⟩,⟨Z3032,(R (R (R Z6206 u41 41) u74 74) u105 105),Z3032,Z3032⟩⟩,⟨⟨(R Z670 u69 69),Z4045,(R (R Z7448 u98 98) u118 118),(R Z670 u69 69)⟩,⟨(R u85 Z1507 85),Z4926,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2343 u105 105),Z5723,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3191,Z6396,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z173,Z3447,Z6702,Z173⟩,⟨Z982,Z4315,(R (R Z7779 u41 41) u105 105),Z982⟩,⟨Z1770,Z5196,Z1770,Z1770⟩,⟨(R u113 Z2552 113),Z5861,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3647,(R (R (R Z7017 u41 41) u105 105) u118 118),(R Z323 u3 3)⟩,⟨(R u55 Z1166 55),Z4593,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z1943,Z5363,Z1943,Z1943⟩,⟨(R u55 Z2843 55),(R (R Z6073 u41 41) u105 105),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z551,Z3858,(R (R (R Z7275 u41 41) u74 74) u105 105),Z551⟩,⟨(R Z1382 u25 25),Z4752,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2209,Z5570,Z2209,Z2209⟩,⟨Z3054,Z6260,Z3054,Z3054⟩⟩,⟨⟨Z724,Z4117,Z7478,Z724⟩,⟨(R u96 Z1546 96),Z5007,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),Z5748,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3259 u119 119),Z6444,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z190,Z3496,(R Z6788 u118 118),Z190⟩,⟨Z1011,Z4397,(R (R (R Z7824 u41 41) u105 105) u118 118),Z1011⟩,⟨Z1815,Z5248,Z1815,Z1815⟩,⟨(R (R Z2650 u50 50) u51 51),Z5922,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z352 u69 69),Z3710,(R (R Z7075 u41 41) u105 105),(R Z352 u69 69)⟩,⟨(R u32 Z1215 32),Z4645,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u55 Z1996 55),Z5394,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2962,Z6112,Z2962,Z2962⟩⟩,⟨⟨Z591,Z3877,(R (R Z7325 u41 41) u105 105),Z591⟩,⟨Z1413,Z4790,Z1413,Z1413⟩,⟨(R u48 Z2247 48),Z5642,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3107,(R Z6310 u98 98),Z3107,Z3107⟩⟩,⟨⟨Z768,Z4175,(R (R Z7539 u41 41) u105 105),Z768⟩,⟨(R u32 Z1579 32),Z5063,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),Z5783,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3320,(R Z6564 u98 98),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R Z6612 u118 118),(R u65 Z25 65)⟩,⟨(R (R Z906 u2 2) u50 50),Z4224,Z7611,(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1643 96),Z5133,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),Z5816,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z270 u2 2),Z3539,Z6886,(R Z270 u2 2)⟩,⟨Z1038,Z4499,Z1038,Z1038⟩,⟨(R Z1865 u98 98),Z5283,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2687 49),(R (R Z6002 u41 41) u105 105),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z405,Z3793,Z7151,Z405⟩,⟨(R u89 Z1290 89),Z4696,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u48 Z2050 48),Z5487,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2998,Z6164,Z2998,Z2998⟩⟩,⟨⟨(R Z644 u9 9),Z4005,Z7408,(R Z644 u9 9)⟩,⟨(R u96 Z1458 96),Z4867,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2303,Z5697,Z2303,Z2303⟩,⟨(R Z3156 u117 117),(R Z6364 u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3420,(R (R Z6650 u41 41) u105 105),(R u65 Z129 65)⟩,⟨Z936,Z4259,(R (R (R (R Z7749 u41 41) u98 98) u105 105) u118 118),Z936⟩,⟨Z1659,Z5164,Z1659,Z1659⟩,⟨(R u112 Z2487 112),Z5842,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3618,Z6946,(R Z298 u69 69)⟩,⟨Z1121,Z4539,Z1121,Z1121⟩,⟨Z1899,Z5335,Z1899,Z1899⟩,⟨(R u55 Z2789 55),Z6042,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z531,Z3828,(R Z7214 u74 74),Z531⟩,⟨Z1333,Z4725,Z1333,Z1333⟩,⟨(R Z2159 u41 41),Z5555,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3041,(R (R Z6214 u74 74) u118 118),Z3041,Z3041⟩⟩,⟨⟨Z678,Z4055,(R Z7456 u118 118),Z678⟩,⟨(R u85 Z1512 85),Z4941,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2347 u105 105),Z5730,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R Z3208 u118 118),Z6414,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z178,Z3455,Z6712,Z178⟩,⟨(R Z986 u81 81),Z4349,(R Z7790 u118 118),(R Z986 u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5202,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2604 113),Z5865,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z333,Z3653,(R Z7030 u118 118),Z333⟩,⟨(R u85 Z1175 85),Z4615,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5374,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6080,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z560,Z3862,Z7294,Z560⟩,⟨(R u89 Z1389 89),Z4760,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2224,Z5576,Z2224,Z2224⟩,⟨Z3080,Z6270,Z3080,Z3080⟩⟩,⟨⟨Z738,Z4135,(R (R Z7494 u41 41) u105 105),Z738⟩,⟨(R u96 Z1556 96),Z5020,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),Z5759,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3264,(R Z6536 u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3503,Z6804,(R u1 Z195 1)⟩,⟨Z1016,Z4405,(R (R Z7831 u41 41) u105 105),Z1016⟩,⟨Z1820,Z5257,Z1820,Z1820⟩,⟨Z2664,Z5954,Z2664,Z2664⟩⟩,⟨⟨Z357,Z3737,(R (R Z7088 u41 41) u105 105),Z357⟩,⟨(R u32 Z1221 32),Z4661,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,Z5407,Z2016,Z2016⟩,⟨(R (R Z2971 u50 50) u57 57),Z6120,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z3881,(R Z7356 u98 98),(R Z613 u74 74)⟩,⟨(R u32 Z1420 32),Z4808,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),Z5649,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3114,Z6320,Z3114,Z3114⟩⟩,⟨⟨Z774,Z4187,(R (R Z7549 u41 41) u105 105),Z774⟩,⟨(R u96 Z1599 96),Z5069,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),Z5788,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3325,(R (R Z6574 u41 41) u105 105),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3386,(R (R Z6629 u41 41) u105 105),(R u65 Z62 65)⟩,⟨Z921,Z4231,(R (R Z7616 u41 41) u105 105),Z921⟩,⟨(R u96 Z1647 96),Z5141,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),Z5825,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z286,Z3566,Z6895,Z286⟩,⟨(R u85 Z1070 85),Z4509,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1869,Z5298,Z1869,Z1869⟩,⟨Z2736,(R Z6010 u118 118),Z2736,Z2736⟩⟩,⟨⟨Z471,Z3810,(R (R Z7156 u41 41) u105 105),Z471⟩,⟨(R u89 Z1299 89),Z4703,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u112 Z2065 112),Z5513,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,(R Z6174 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z650,Z4019,(R (R Z7416 u41 41) u105 105),Z650⟩,⟨(R u89 (R u85 Z1497 85) 89),Z4900,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R Z2316 u41 41),Z5703,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3166,(R (R Z6374 u41 41) u105 105),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z158,Z3433,Z6668,Z158⟩,⟨(R (R Z960 u3 3) u51 51),Z4285,(R Z7757 u98 98),(R (R Z960 u3 3) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5182,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z5853,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z303,Z3633,Z6968,Z303⟩,⟨(R u85 Z1127 85),Z4549,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5339,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u55 Z2807 55),Z6049,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3842,(R (R Z7222 u74 74) u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1340 89),Z4732,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2185 u74 74) u105 105),Z5559,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3045,Z6234,Z3045,Z3045⟩⟩,⟨⟨Z694,Z4081,(R (R Z7461 u41 41) u105 105),Z694⟩,⟨(R u32 Z1522 32),Z4947,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z5740,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3224,(R (R Z6424 u41 41) u105 105),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z182,Z3463,(R (R Z6741 u41 41) u105 105),Z182⟩,⟨Z992,Z4361,(R (R Z7800 u41 41) u105 105),Z992⟩,⟨Z1799,Z5224,Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z5870,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z343,Z3661,Z7053,Z343⟩,⟨(R u85 Z1188 85),Z4621,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5378,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u113 Z2924 113),Z6094,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z564,Z3866,Z7304,Z564⟩,⟨(R u89 Z1398 89),Z4771,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2236 u105 105),Z5585,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3093,Z6282,Z3093,Z3093⟩⟩,⟨⟨Z742,Z4153,Z7500,Z742⟩,⟨(R u96 Z1560 96),Z5052,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),Z5767,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z6542 u41 41) u98 98) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3509,(R Z6839 u98 98),(R u1 Z207 1)⟩,⟨Z1021,Z4415,Z1021,Z1021⟩,⟨Z1828,Z5261,Z1828,Z1828⟩,⟨Z2671,(R Z5962 u74 74),Z2671,Z2671⟩⟩,⟨⟨Z375,Z3759,Z7094,Z375⟩,⟨(R u96 Z1236 96),Z4673,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2026 u119 119),Z5412,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2984,Z6136,Z2984,Z2984⟩⟩,⟨⟨Z618,Z3906,(R (R Z7363 u41 41) u105 105),Z618⟩,⟨(R u32 Z1430 32),Z4843,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),Z5668,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,Z6328,Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4197,(R Z7559 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),Z5077,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),Z5794,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3331,(R Z6582 u118 118),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3393,(R (R (R Z6633 u41 41) u105 105) u118 118),(R u65 Z115 65)⟩,⟨Z925,Z4237,(R Z7733 u98 98),Z925⟩,⟨(R u96 Z1651 96),Z5145,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),Z5829,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z290,Z3577,(R Z6911 u74 74),Z290⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4521,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1874,Z5305,Z1874,Z1874⟩,⟨Z2748,Z6022,Z2748,Z2748⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3818,(R Z7175 u74 74),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z4711,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u112 Z2073 112),Z5540,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6184 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4035,Z7422,(R Z665 u69 69)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z4910,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2335,Z5712,Z2335,Z2335⟩,⟨Z3181,Z6380,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3439,(R Z6682 u118 118),(R (R Z162 u2 2) u3 3)⟩,⟨Z969,Z4303,(R (R Z7769 u41 41) u105 105),Z969⟩,⟨(R (R Z1735 u2 2) u50 50),Z5186,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u113 Z2513 113),Z5857,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z3641,(R (R (R Z6994 u41 41) u98 98) u105 105),Z314⟩,⟨(R Z1147 u118 118),Z4575,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1932,Z5357,Z1932,Z1932⟩,⟨(R u55 (R Z2812 u51 51) 55),(R Z6064 u98 98),(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩⟩,⟨⟨Z544,Z3852,(R (R (R Z7258 u41 41) u74 74) u105 105),Z544⟩,⟨Z1360,Z4741,Z1360,Z1360⟩,⟨Z2189,Z5563,Z2189,Z2189⟩,⟨Z3049,Z6242,Z3049,Z3049⟩⟩,⟨⟨(R Z718 u74 74),Z4093,(R (R Z7471 u41 41) u105 105),(R Z718 u74 74)⟩,⟨(R u32 Z1532 32),Z4981,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),Z5744,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u55 Z3229 55),(R Z6432 u118 118),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩⟩,⟨⟨⟨Z186,Z3489,(R (R Z6772 u41 41) u105 105),Z186⟩,⟨Z1001,Z4383,(R (R (R Z7818 u41 41) u105 105) u118 118),Z1001⟩,⟨Z1810,Z5237,Z1810,Z1810⟩,⟨Z2646,Z5875,Z2646,Z2646⟩⟩,⟨⟨(R Z347 u69 69),Z3670,Z7069,(R Z347 u69 69)⟩,⟨(R u32 Z1206 32),Z4633,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u55 Z1989 55),Z5388,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6104 u74 74),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z579,Z3871,(R Z7315 u118 118),Z579⟩,⟨(R u89 Z1402 89),Z4778,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2240,Z5610,Z2240,Z2240⟩,⟨Z3101,Z6292,Z3101,Z3101⟩⟩,⟨⟨Z747,Z4167,(R (R Z7526 u98 98) u118 118),Z747⟩,⟨(R u32 Z1575 32),Z5058,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),Z5777,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6548 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z256,Z3515,(R Z6847 u98 98),Z256⟩,⟨Z1027,Z4441,Z1027,Z1027⟩,⟨Z1843,Z5265,Z1843,Z1843⟩,⟨Z2675,Z5970,Z2675,Z2675⟩⟩,⟨⟨Z380,Z3763,(R Z7129 u98 98),Z380⟩,⟨(R u96 Z1244 96),Z4681,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z5417,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2989,(R (R Z6144 u41 41) u105 105),Z2989,Z2989⟩⟩,⟨⟨Z627,Z3977,(R (R Z7380 u41 41) u105 105),Z627⟩,⟨(R u96 Z1444 96),Z4854,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),Z5679,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3131 u57 57),Z6340,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4209,(R Z7588 u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1607 96),Z5092,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),Z5805,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3339,Z6594,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R (R Z6604 u41 41) u105 105),(R u65 Z19 65)⟩,⟨Z883,Z4219,(R (R Z7598 u41 41) u105 105),Z883⟩,⟨(R u32 Z1632 32),Z5122,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2462 48),Z5813,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z267,Z3534,(R (R Z6866 u41 41) u105 105),Z267⟩,⟨Z1035,Z4485,Z1035,Z1035⟩,⟨Z1853,Z5272,Z1853,Z1853⟩,⟨Z2680,Z5994,Z2680,Z2680⟩⟩,⟨⟨Z401,Z3771,(R (R Z7145 u41 41) u105 105),Z401⟩,⟨(R u89 Z1284 89),Z4691,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2045 48),Z5478,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2995,Z6158,Z2995,Z2995⟩⟩,⟨⟨(R Z639 u9 9),Z3993,Z7402,(R Z639 u9 9)⟩,⟨(R u96 Z1452 96),Z4863,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),Z5692,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3152 u117 117),Z6350,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,(R (R Z6644 u41 41) u105 105),(R u65 Z126 65)⟩,⟨(R Z932 u81 81),Z4247,(R (R Z7743 u98 98) u118 118),(R Z932 u81 81)⟩,⟨(R u96 Z1656 96),Z5152,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),Z5834,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3615,Z6937,(R Z295 u69 69)⟩,⟨(R Z1116 u21 21),Z4535,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1894,Z5330,Z1894,Z1894⟩,⟨(R Z2756 u50 50),(R Z6036 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z518,Z3824,(R Z7202 u74 74),Z518⟩,⟨Z1327,Z4719,Z1327,Z1327⟩,⟨Z2156,Z5550,Z2156,Z2156⟩,⟨Z3034,(R (R (R Z6208 u41 41) u74 74) u105 105),Z3034,Z3034⟩⟩,⟨⟨Z671,Z4047,(R Z7451 u98 98),Z671⟩,⟨(R u89 (R u85 Z1509 85) 89),Z4927,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R Z2344 u105 105),Z5724,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R Z3205 u118 118),Z6400,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z174,Z3451,Z6704,Z174⟩,⟨(R Z983 u81 81),Z4333,(R (R Z7780 u41 41) u105 105),(R Z983 u81 81)⟩,⟨(R Z1787 u3 3),Z5197,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 Z2557 113),Z5862,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3649,(R (R Z7019 u41 41) u105 105),(R Z326 u3 3)⟩,⟨(R u55 Z1167 55),Z4601,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1948,Z5368,Z1948,Z1948⟩,⟨(R u55 Z2844 55),(R (R Z6074 u41 41) u105 105),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z555,Z3859,(R (R (R Z7276 u41 41) u74 74) u105 105),Z555⟩,⟨Z1385,Z4755,Z1385,Z1385⟩,⟨(R Z2210 u41 41),Z5571,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3075,Z6264,Z3075,Z3075⟩⟩,⟨⟨Z735,Z4121,(R Z7481 u118 118),Z735⟩,⟨(R u96 Z1547 96),Z5012,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),Z5749,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3260,Z6446,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z191,Z3498,Z6790,Z191⟩,⟨Z1012,Z4399,(R (R (R Z7825 u41 41) u105 105) u118 118),Z1012⟩,⟨Z1817,Z5252,Z1817,Z1817⟩,⟨(R (R Z2651 u50 50) u51 51),Z5930,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z3716,Z7076,Z353⟩,⟨(R u32 Z1216 32),Z4647,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2004,Z5399,Z2004,Z2004⟩,⟨Z2965,Z6114,Z2965,Z2965⟩⟩,⟨⟨Z599,Z3878,Z7331,Z599⟩,⟨(R u32 Z1414 32),Z4793,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2248 48),Z5643,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,(R Z6312 u98 98),Z3108,Z3108⟩⟩,⟨⟨Z771,Z4179,(R Z7541 u118 118),Z771⟩,⟨(R u32 Z1580 32),Z5066,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),Z5784,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3321,(R Z6566 u98 98),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z6620,(R u65 Z27 65)⟩,⟨(R (R Z907 u2 2) u50 50),Z4225,(R (R Z7612 u41 41) u105 105),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1644 96),Z5137,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z5819,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z272 u2 2),Z3540,(R Z6891 u98 98),(R Z272 u2 2)⟩,⟨Z1039,Z4501,Z1039,Z1039⟩,⟨(R Z1866 u98 98),Z5284,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z6004 u41 41) u105 105),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨(R u65 Z443 65),Z3794,(R (R Z7152 u41 41) u105 105),(R u65 Z443 65)⟩,⟨(R u89 Z1292 89),Z4697,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u112 Z2058 112),Z5505,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,Z6166,Z2999,Z2999⟩⟩,⟨⟨Z645,Z4007,Z7409,Z645⟩,⟨Z1466,Z4874,Z1466,Z1466⟩,⟨Z2304,Z5698,Z2304,Z2304⟩,⟨(R Z3157 u117 117),Z6366,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3424,(R (R Z6652 u41 41) u105 105),(R u65 Z130 65)⟩,⟨Z941,Z4269,(R (R (R Z7751 u41 41) u98 98) u105 105),Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5171,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),Z5848,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z299,Z3619,(R (R Z6952 u41 41) u105 105),Z299⟩,⟨(R u85 Z1122 85),Z4541,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1919 u69 69),Z5336,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u55 Z2795 55),Z6044,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3829,(R Z7218 u74 74),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1335 89),Z4727,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2162,Z5556,Z2162,Z2162⟩,⟨Z3042,(R (R Z6216 u74 74) u118 118),Z3042,Z3042⟩⟩,⟨⟨Z679,Z4059,Z7458,Z679⟩,⟨Z1519,Z4942,Z1519,Z1519⟩,⟨Z2348,Z5731,Z2348,Z2348⟩,⟨(R Z3210 u118 118),Z6416,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z179,Z3456,Z6716,Z179⟩,⟨(R Z988 u81 81),Z4351,Z7795,(R Z988 u81 81)⟩,⟨Z1796,Z5203,Z1796,Z1796⟩,⟨(R u113 Z2605 113),Z5867,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,Z3656,(R Z7039 u74 74),Z334⟩,⟨(R u85 Z1177 85),Z4617,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1972 u98 98),Z5375,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6084 u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z561,Z3863,(R Z7297 u98 98),Z561⟩,⟨(R u89 Z1390 89),Z4763,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2232,Z5581,Z2232,Z2232⟩,⟨Z3081,Z6272,Z3081,Z3081⟩⟩,⟨⟨Z739,Z4145,(R Z7496 u118 118),Z739⟩,⟨(R u96 Z1557 96),Z5028,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),Z5760,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6538 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3505,Z6805,(R u1 Z199 1)⟩,⟨Z1017,Z4407,(R (R Z7832 u41 41) u105 105),Z1017⟩,⟨Z1821,Z5258,Z1821,Z1821⟩,⟨Z2665,Z5956,Z2665,Z2665⟩⟩,⟨⟨Z359,Z3741,(R Z7090 u118 118),Z359⟩,⟨(R u96 Z1229 96),Z4665,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z5408,Z2018,Z2018⟩,⟨Z2976,(R Z6130 u98 98),Z2976,Z2976⟩⟩,⟨⟨(R Z614 u74 74),Z3885,(R (R Z7357 u98 98) u118 118),(R Z614 u74 74)⟩,⟨(R u32 Z1424 32),Z4816,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2255 48),Z5652,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,(R (R Z6322 u41 41) u105 105),Z3115,Z3115⟩⟩,⟨⟨Z775,Z4189,(R (R Z7550 u41 41) u105 105),Z775⟩,⟨(R u96 Z1600 96),Z5070,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),Z5789,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3326,(R (R Z6576 u41 41) u105 105),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3388,(R (R Z6630 u41 41) u105 105),(R u65 Z64 65)⟩,⟨Z922,Z4233,(R (R Z7617 u41 41) u105 105),Z922⟩,⟨(R u96 Z1648 96),Z5142,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),Z5826,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z287,Z3572,(R Z6896 u118 118),Z287⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4511,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1870 u98 98),Z5299,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2742,(R Z6012 u118 118),Z2742,Z2742⟩⟩,⟨⟨Z472,Z3811,(R (R Z7157 u41 41) u105 105),Z472⟩,⟨(R u89 (R Z1301 u81 81) 89),Z4705,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u112 Z2067 112),Z5526,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,(R Z6178 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z651,Z4021,(R Z7418 u118 118),Z651⟩,⟨(R u89 Z1499 89),Z4903,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2318 u41 41),Z5704,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3167,(R (R Z6375 u41 41) u105 105),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z159,Z3434,Z6670,Z159⟩,⟨(R (R Z962 u3 3) u51 51),Z4293,(R Z7758 u98 98),(R (R Z962 u3 3) u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5183,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z5854,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z308,Z3635,Z6970,Z308⟩,⟨(R u85 Z1129 85),Z4561,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1924,Z5342,Z1924,Z1924⟩,⟨(R u55 (R Z2808 u51 51) 55),Z6050,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨Z539,Z3845,(R Z7225 u74 74),Z539⟩,⟨(R u89 Z1342 89),Z4733,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u105 105),Z5560,(R (R (R Z2186 u74 74) u98 98) u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105)⟩,⟨Z3046,Z6238,Z3046,Z3046⟩⟩,⟨⟨Z695,Z4083,Z7467,Z695⟩,⟨(R u32 Z1523 32),Z4948,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),Z5741,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u55 Z3225 55),Z6426,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩⟩,⟨⟨⟨Z183,Z3465,Z6742,Z183⟩,⟨Z993,Z4363,(R (R Z7801 u41 41) u105 105),Z993⟩,⟨Z1800,Z5225,Z1800,Z1800⟩,⟨(R Z2626 u119 119),Z5871,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z344,Z3663,Z7054,Z344⟩,⟨(R Z1199 u119 119),Z4625,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5380,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6098,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z565,Z3868,Z7307,Z565⟩,⟨(R u89 Z1399 89),Z4773,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2237 u105 105),Z5586,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3094,Z6284,Z3094,Z3094⟩⟩,⟨⟨Z743,Z4157,(R Z7522 u98 98),Z743⟩,⟨(R u96 Z1561 96),Z5053,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),Z5774,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z6543 u41 41) u98 98) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3510,(R Z6840 u98 98),(R u1 Z212 1)⟩,⟨Z1023,Z4417,Z1023,Z1023⟩,⟨Z1834,Z5262,Z1834,Z1834⟩,⟨Z2672,(R Z5964 u74 74),Z2672,Z2672⟩⟩,⟨⟨Z377,Z3760,(R (R Z7100 u41 41) u105 105),Z377⟩,⟨(R u96 Z1238 96),Z4675,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2027 u119 119),Z5413,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2985,Z6138,Z2985,Z2985⟩⟩,⟨⟨Z620,Z3954,(R (R Z7370 u41 41) u105 105),Z620⟩,⟨(R u32 Z1431 32),Z4846,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),Z5669,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3125,(R Z6330 u118 118),Z3125,Z3125⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4199,(R Z7560 u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),Z5078,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),Z5798,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3333,(R Z6584 u118 118),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3394,(R (R (R Z6634 u41 41) u105 105) u118 118),(R u65 Z116 65)⟩,⟨Z926,Z4239,(R (R (R Z7734 u41 41) u98 98) u105 105),Z926⟩,⟨(R u96 Z1652 96),Z5146,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),Z5830,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z291,Z3589,(R (R Z6925 u41 41) u105 105),Z291⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4523,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1875,Z5306,Z1875,Z1875⟩,⟨Z2749,Z6024,Z2749,Z2749⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3820,(R (R (R Z7181 u41 41) u74 74) u105 105),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z4713,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u112 Z2074 112),Z5541,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3026,(R (R Z6194 u74 74) u98 98),Z3026,Z3026⟩⟩,⟨⟨(R Z666 u69 69),Z4039,(R Z7444 u98 98),(R Z666 u69 69)⟩,⟨(R u89 Z1504 89),Z4911,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2336,Z5713,Z2336,Z2336⟩,⟨Z3182,(R Z6384 u118 118),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3443,(R Z6684 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨Z971,Z4305,(R Z7771 u118 118),Z971⟩,⟨(R (R Z1736 u2 2) u50 50),Z5188,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u113 Z2518 113),Z5858,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z320,Z3642,(R (R Z7002 u41 41) u105 105),Z320⟩,⟨Z1148,Z4579,Z1148,Z1148⟩,⟨Z1934,Z5359,Z1934,Z1934⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6066,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z545,Z3854,(R (R (R Z7265 u41 41) u74 74) u105 105),Z545⟩,⟨Z1377,Z4745,Z1377,Z1377⟩,⟨Z2198,Z5564,Z2198,Z2198⟩,⟨Z3050,Z6244,Z3050,Z3050⟩⟩,⟨⟨(R Z720 u74 74),Z4101,(R (R Z7472 u41 41) u105 105),(R Z720 u74 74)⟩,⟨(R u32 Z1533 32),Z4992,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),Z5745,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3234,Z6438,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z187,Z3491,Z6773,Z187⟩,⟨Z1002,Z4385,(R (R Z7820 u41 41) u105 105),Z1002⟩,⟨Z1812,Z5240,Z1812,Z1812⟩,⟨Z2647,(R Z5887 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R Z348 u69 69),Z3672,(R Z7072 u98 98),(R Z348 u69 69)⟩,⟨(R u32 Z1209 32),Z4635,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z5389,Z1990,Z1990⟩,⟨Z2946,Z6106,Z2946,Z2946⟩⟩,⟨⟨Z580,Z3873,Z7317,Z580⟩,⟨Z1403,Z4779,Z1403,Z1403⟩,⟨(R Z2241 u105 105),Z5613,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3103,Z6294,Z3103,Z3103⟩⟩,⟨⟨Z748,Z4169,(R (R Z7532 u41 41) u105 105),Z748⟩,⟨(R u32 Z1576 32),Z5060,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),Z5778,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3317,(R (R Z6552 u98 98) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z257,Z3527,(R (R Z6849 u41 41) u105 105),Z257⟩,⟨Z1028,Z4449,Z1028,Z1028⟩,⟨Z1844,Z5266,Z1844,Z1844⟩,⟨Z2676,Z5974,Z2676,Z2676⟩⟩,⟨⟨Z382,Z3764,(R (R (R Z7130 u41 41) u98 98) u105 105),Z382⟩,⟨(R u96 Z1245 96),Z4683,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z5453,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2990,Z6146,Z2990,Z2990⟩⟩,⟨⟨Z628,Z3979,(R (R Z7381 u41 41) u105 105),Z628⟩,⟨(R u96 Z1445 96),Z4859,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),Z5681,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3138,Z6342,Z3138,Z3138⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4211,(R (R (R Z7590 u41 41) u98 98) u105 105),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1608 96),Z5097,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),Z5807,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3341,Z6596,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42443 ok42443)
