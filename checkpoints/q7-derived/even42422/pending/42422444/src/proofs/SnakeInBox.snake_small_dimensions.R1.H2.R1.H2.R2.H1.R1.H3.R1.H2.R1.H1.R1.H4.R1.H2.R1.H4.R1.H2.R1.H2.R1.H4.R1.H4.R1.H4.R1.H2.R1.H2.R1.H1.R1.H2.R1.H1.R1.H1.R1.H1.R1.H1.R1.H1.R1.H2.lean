import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s20344 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 9150512897748741242926) (lf 1597579) (lf 1597579)) (node (lf 138001394393243) (lf 111059801817096) (lf 138001394393243) (lf 138001394393243)) (lf 778333) (lf 3244331)) (node (node (lf 79724190736521) (lf 9371927887421373104206) (lf 79724190736521) (lf 79724190736521)) (node (lf 1728707) (lf 115458653700116) (lf 1728707) (lf 1728707)) (lf 13429788193594314407980) (lf 3309935)) (node (node (lf 85837127663781805736280076) (lf 141296773971982) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 936861435992506508) (lf 1099005860212703268) (lf 936861435992506508) (lf 936861435992506508)) (lf 69826975260759) (lf 7822194189957278826520)) (node (node (lf 130304812884109) (lf 141301337702442) (lf 130304812884109) (lf 130304812884109)) (lf 47834326425623) (lf 1153060609606975676) (lf 8043618178033072422952))) (node (node (node (lf 10403045515) (lf 8043699252721969889338) (lf 10403045515) (lf 10403045515)) (node (lf 12685107381) (lf 9395535884) (lf 12685107381) (lf 12685107381)) (lf 1917122) (lf 3342661)) (node (node (lf 99516339658901) (lf 9372026973210245202010) (lf 99516339658901) (lf 99516339658901)) (node (lf 117661570228418) (lf 13153894422) (lf 117661570228418) (lf 117661570228418)) (lf 8523751531) (lf 3219847)) (node (node (lf 86441664369572614550798350) (lf 1157562553120800788) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 114363102445710) (lf 108864805060676) (lf 114363102445710) (lf 114363102445710)) (lf 66528305946681) (lf 9371720694350722990108)) (node (node (lf 3288702993) (lf 17248977012) (lf 3288702993) (lf 3288702993)) (lf 8120901719) (lf 1056889) (lf 8855220876281263800364))) (node (node (node (lf 112711552835723) (lf 9372026955618059157562) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819325103) (lf 137448349712396) (lf 12819325103) (lf 12819325103)) (lf 13282196226605860044872) (lf 3490125)) (node (node (lf 84628054252200188107210760) (lf 1157540562082611208) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1486246157188956235) (lf 111061009776666) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 132507057856721) (lf 1135039060579942512)) (node (node (lf 160531650773029) (lf 10805788698) (lf 160531650773029) (lf 160531650773029)) (node (lf 50033618231379) (lf 127556905664586) (lf 50033618231379) (lf 50033618231379)) (lf 69827377979451) (lf 6641602572536254922782)) (node (node (lf 134153036562613) (lf 1157559257941311558) (lf 134153036562613) (lf 134153036562613)) (lf 67626072694859) (lf 3326221) (lf 7527109346167288709164))) (node (node (node (lf 96217938927759) (lf 1144052852273938504) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564833) (lf 108861181181966) (lf 1564833) (lf 1564833)) (lf 876619) (lf 3162467)) (node (node (lf 6107160603) (lf 17248124940) (lf 6107160603) (lf 6107160603)) (node (lf 42336231399437) (lf 344100) (lf 42336231399437) (lf 42336231399437)) (lf 68727597867061) (lf 8043555114444149587984)) (node (node (lf 1044936280432255112) (lf 141300398063652) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 64327135043605) (lf 137455329034356) (lf 64327135043605) (lf 64327135043605)) (lf 1144052860663316666) (lf 8043699237328807100446)) (node (node (lf 8120639529) (lf 1157562558757945448) (lf 8120639529) (lf 8120639529)) (lf 6241869853) (lf 3473693) (lf 9371873825534146887724)))) (node (node (node (node (lf 40133852274697) (lf 9150666020136072118318) (lf 40133852274697) (lf 40133852274697)) (node (lf 1126004373065261210) (lf 134149546344456) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 106390194915959185433296928) (lf 3359035)) (node (node (lf 7674638256168252850312) (lf 9298276019115222040654) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 178125984563269) (lf 135249863294996) (lf 178125984563269) (lf 178125984563269)) (lf 132507057873069) (lf 3506545)) (node (node (lf 846764701413228684) (lf 1157536164438687758) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1695823) (lf 14093533226) (lf 1695823) (lf 1695823)) (lf 113039213249465437307715638) (lf 8855419023669752184856)) (node (node (lf 1062952877965025420) (lf 141303753916458) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 65426780905495) (lf 8523833463) (lf 981877083783888936))) (node (node (node (lf 1155085) (lf 8855364999165921312826) (lf 1155085) (lf 1155085)) (node (lf 16980091061) (lf 1044912086343516172) (lf 16980091061) (lf 16980091061)) (lf 974951) (lf 3293511)) (node (node (lf 98966516727957) (lf 9372063014101892137072) (lf 98966516727957) (lf 98966516727957)) (node (lf 57729259987013) (lf 15570108438) (lf 57729259987013) (lf 57729259987013)) (lf 8523751471) (lf 3391869)) (node (node (lf 855771900802187406) (lf 2105366) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5436465225) (lf 129755526299716) (lf 5436465225) (lf 5436465225)) (lf 113643749955257345633878072) (lf 7822338307344378200092)) (node (node (lf 11879702697) (lf 1157533969039278148) (lf 11879702697) (lf 11879702697)) (lf 8120901705) (lf 2105593) (lf 6862999537914772619308))) (node (node (node (lf 774704907479523466) (lf 1117005965339246664) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819292319) (lf 9529638926) (lf 12819292319) (lf 12819292319)) (lf 136905372803241) (lf 3424597)) (node (node (lf 828750302635262088) (lf 1107974028146950152) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 120410282221707) (lf 134150754304026) (lf 120410282221707) (lf 120410282221707)) (lf 9445818463007429755056) (lf 7526956208386795044880)) (node (node (lf 1425576) (lf 909815645750247450) (lf 1425576) (lf 1425576)) (node (lf 7718232147) (lf 137452510462026) (lf 7718232147) (lf 7718232147)) (lf 69827243696219) (lf 8043555122140730982430)) (node (node (lf 1098981675520925844) (lf 1044946175029739594) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 104576584825608357357961242) (lf 3326223) (lf 981879282807144492))) (node (node (node (lf 113811198828687) (lf 8855401037858544992332) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548449) (lf 129751902421006) (lf 1548449) (lf 1548449)) (lf 7181262891) (lf 3309923)) (node (node (lf 120407060603019) (lf 1157533965281181708) (lf 120407060603019) (lf 120407060603019)) (node (lf 100344237589254090412032012) (lf 13556596772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104933028021) (lf 8043618164838932889616)) (node (node (lf 1342130966965354539) (lf 141302814277668) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 119311307530437) (lf 9224434997425697816650) (lf 119311307530437) (lf 119311307530437)) (lf 68727732084845) (lf 8855364983772758523934)) (node (node (lf 12416639129) (lf 1157562559563251828) (lf 12416639129) (lf 12416639129)) (lf 6241755165) (lf 3408159) (lf 9298239971626505338924)))) (node (node (node (node (lf 92919001391241) (lf 7822338320538517733428) (lf 92919001391241) (lf 92919001391241)) (node (lf 1548349) (lf 639588115719241740) (lf 1548349) (lf 1548349)) (lf 2105553) (lf 3440961)) (node (node (lf 679957) (lf 9372026969911710318676) (lf 679957) (lf 679957)) (node (lf 14228693186) (lf 10334978070) (lf 14228693186) (lf 14228693186)) (lf 139104396091565) (lf 3252619)) (node (node (lf 34636696870935) (lf 1157559254183215118) (lf 34636696870935) (lf 34636696870935)) (node (lf 5302214671) (lf 16509747242) (lf 5302214671) (lf 5302214671)) (lf 139654621749462) (lf 6346391615862070296604)) (node (node (lf 3288719403) (lf 13557309514) (lf 3288719403) (lf 3288719403)) (lf 135804250415303) (lf 115457138711704186634616894) (lf 8855419032465845207080))) (node (node (node (lf 42334217805837) (lf 8855392020763685584954) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341815) (lf 107761535320076) (lf 4228341815) (lf 4228341815)) (lf 66528037642343) (lf 3490121)) (node (node (lf 2080579607) (lf 141300398063649) (lf 2080579607) (lf 2080579607)) (node (lf 57729259970569) (lf 16778215446) (lf 57729259970569) (lf 57729259970569)) (lf 13503584177088205996078) (lf 3359103)) (node (node (lf 270365) (lf 141302814277654) (lf 270365) (lf 270365)) (node (lf 7583965201) (lf 111063962566726) (lf 7583965201) (lf 7583965201)) (lf 136905641238745) (lf 8855419025868775440412)) (node (node (lf 16174686381) (lf 1157559257807093828) (lf 16174686381) (lf 16174686381)) (lf 16711885015) (lf 3350935) (lf 7822230229749414133804))) (node (node (node (lf 1171471) (lf 1144031961552699464) (lf 1171471) (lf 1171471)) (node (lf 17114325151) (lf 9529753614) (lf 17114325151) (lf 17114325151)) (lf 16644907176) (lf 3318163)) (node (node (lf 1269787) (lf 1157503178955145228) (lf 1269787) (lf 1269787)) (node (lf 8634004080183119200394) (lf 8560181047596826542106) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8255365235) (lf 7526983229984559317008)) (node (node (lf 57727112224777) (lf 1157559254988521498) (lf 57727112224777) (lf 57727112224777)) (node (lf 117661972979906) (lf 135254024044626) (lf 117661972979906) (lf 117661972979906)) (lf 114248139091603013227069530) (lf 8043564129339985739806)) (node (node (lf 135252682408119) (lf 1157560357721391178) (lf 135252682408119) (lf 135252682408119)) (lf 138003407855771) (lf 3408153) (lf 7600977387255553949740))) (node (node (node (lf 1187857) (lf 9150666036628746534988) (lf 1187857) (lf 1187857)) (node (lf 2105529) (lf 9932292116) (lf 2105529) (lf 2105529)) (lf 137454793089226) (lf 3178861)) (node (node (lf 981871590655615114) (lf 1157554856002420748) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 130306155323595) (lf 16375513124) (lf 130306155323595) (lf 130306155323595)) (lf 1135043461982617780) (lf 9372026932528314974224)) (node (node (lf 33538124898341) (lf 141303753916452) (lf 33538124898341) (lf 33538124898341)) (lf 119311307415701) (lf 114852675792889672121417788) (lf 9150566932148176764958)) (node (node (lf 16711622825) (lf 78074452492296) (lf 16711622825) (lf 16711622825)) (lf 8523604059) (lf 3195173) (lf 9297996778346138517550)))) (node (node (node (node (lf 92369178460297) (lf 981886979388538938) (lf 92369178460297) (lf 92369178460297)) (node (lf 8389107765) (lf 9395421196) (lf 8389107765) (lf 8389107765)) (lf 942183) (lf 3178821)) (node (node (lf 1220629) (lf 9298239994716249522262) (lf 1220629) (lf 1220629)) (node (lf 1468220762757857351) (lf 107756703219734) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1135039063399415980) (lf 3424633)) (node (node (lf 52231030431771) (lf 10805739540) (lf 52231030431771) (lf 52231030431771)) (node (lf 114912858267791) (lf 1062960569982205994) (lf 114912858267791) (lf 114912858267791)) (lf 2039929) (lf 9371657643955939688476)) (node (node (lf 12819226767) (lf 15570108449) (lf 12819226767) (lf 12819226767)) (lf 135254427492562) (lf 140754603131070) (lf 9372026945722454507560))) (node (node (node (lf 95117487743115) (lf 9298140900131284402234) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228309023) (lf 127552744914956) (lf 4228309023) (lf 4228309023)) (lf 66528037642313) (lf 3244363)) (node (node (lf 47832447049751) (lf 88519813185544) (lf 47832447049751) (lf 47832447049751)) (node (lf 1663051) (lf 1062934181702877210) (lf 1663051) (lf 1663051)) (lf 7584194665) (lf 981891931754414110)) (node (node (lf 1319069) (lf 141304022384662) (lf 1319069) (lf 1319069)) (node (lf 16174948557) (lf 134153707094086) (lf 16174948557) (lf 16174948557)) (lf 9445854496202495295672) (lf 9150666010240467468316)) (node (node (lf 1482805) (lf 1157536168196784198) (lf 1482805) (lf 1482805)) (lf 16711884953) (lf 3514795) (lf 9150395803058917769260))) (node (node (node (lf 1216014783430656015) (lf 1144034160575987784) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 96718788214909369626001440) (lf 1062927584633061390) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8255283307) (lf 3473761)) (node (node (lf 3959660571) (lf 141296639705100) (lf 3959660571) (lf 3959660571)) (node (lf 44535388921925) (lf 9224317877447106904090) (lf 44535388921925) (lf 44535388921925)) (lf 68727597867123) (lf 6862963493724590800912)) (node (node (lf 15637815465) (lf 1157562553523453978) (lf 15637815465) (lf 15637815465)) (node (lf 64327135158341) (lf 134156257230956) (lf 64327135158341) (lf 64327135158341)) (lf 140204713140443) (lf 9297996769550045495326)) (node (node (lf 3825639465) (lf 1157560358258262098) (lf 3825639465) (lf 3825639465)) (lf 137453652033690) (lf 3522841) (lf 9371864818334892130348))) (node (node (node (lf 82209907356971112272592904) (lf 9372081008709192351820) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9445588753034933305504) (lf 9932455956) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727060930605) (lf 3211631)) (node (node (lf 15944730714125) (lf 141296773808142) (lf 15944730714125) (lf 15944730714125)) (node (lf 130306155323589) (lf 909835981346619428) (lf 130306155323589) (lf 130306155323589)) (lf 69827109511283) (lf 8043492068447412797464)) (node (node (lf 59926403964941) (lf 141300398063658) (lf 59926403964941) (lf 59926403964941)) (lf 1098997070630109332) (lf 139105067180221) (lf 9298239963929923944478)) (node (node (lf 34638576050203) (lf 84671522357256) (lf 34638576050203) (lf 34638576050203)) (lf 6376054815) (lf 3424553) (lf 7600977388355065577518))))) (node (node (node (node (node (lf 1589386) (lf 9298086850338686091310) (lf 1589386) (lf 1589386)) (node (lf 138001528610971) (lf 115457848393736) (lf 138001528610971) (lf 138001528610971)) (lf 761945) (lf 3309867)) (node (node (lf 6493974569610265067656) (lf 9150666037728258162766) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1613893) (lf 127553281785876) (lf 1613893) (lf 1613893)) (lf 13429734148749316948012) (lf 3342703)) (node (node (lf 85837127663781805736230924) (lf 882794047180668942) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1062963875027697804) (lf 13153894442) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 113039213253971786519593046) (lf 9371720692151699734552)) (node (node (lf 103365905588364) (lf 141302814277674) (lf 103365905588364) (lf 103365905588364)) (lf 65426781003799) (lf 1153060609606910140) (lf 9297996775047603634216))) (node (node (node (lf 13624270987) (lf 8855355991966666555450) (lf 13624270987) (lf 13624270987)) (node (lf 12685107373) (lf 882782497342259212) (lf 12685107373) (lf 12685107373)) (lf 860263) (lf 3162439)) (node (node (lf 117108525703317) (lf 9298276025712291807322) (lf 117108525703317) (lf 117108525703317)) (node (lf 13826056386) (lf 13288128534) (lf 13826056386) (lf 13826056386)) (lf 8523751527) (lf 3244411)) (node (node (lf 105014032031887) (lf 17247272982) (lf 105014032031887) (lf 105014032031887)) (node (lf 113813011087502) (lf 111063828348996) (lf 113813011087502) (lf 113813011087502)) (lf 113643749955258445950943320) (lf 8043618171436002656284)) (node (node (lf 3288670225) (lf 17248993398) (lf 3288670225) (lf 3288670225)) (lf 5973385289) (lf 1056881) (lf 9297942734051098345516))) (node (node (node (lf 112710479126669) (lf 9298276008120105762874) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819325087) (lf 8707754992490189996044) (lf 12819325087) (lf 12819325087)) (lf 13282196226605860044840) (lf 3539277)) (node (node (lf 84628054252200188107194376) (lf 1157552656710696968) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1486246157188972619) (lf 115459056353306) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1153054011597586608) (lf 1144046259834699888)) (node (node (lf 160532187643941) (lf 10335821850) (lf 160532187643941) (lf 160532187643941)) (node (lf 6107603027) (lf 129755928952906) (lf 6107603027) (lf 6107603027)) (lf 68727732068443) (lf 6862963501421172195358)) (node (node (lf 1098981675520925844) (lf 1157560357452955718) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 50033349713947) (lf 3211535) (lf 8043618180232095678508))) (node (node (node (lf 113810124972175) (lf 8855365009061525962828) (lf 113810124972175) (lf 113810124972175)) (node (lf 2105535) (lf 111060204470286) (lf 2105535) (lf 2105535)) (lf 876587) (lf 3195235)) (node (node (lf 50031738740763) (lf 882794047046451212) (lf 50031738740763) (lf 50031738740763)) (node (lf 59929625469003) (lf 108856349114404) (lf 59929625469003) (lf 59929625469003)) (lf 13724936103172250681428) (lf 8855211853688846254096)) (node (node (lf 32438747504683) (lf 141300532297764) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762089264516544363790356) (lf 137455463252086) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1135045110511911098) (lf 8855355976573503766558)) (node (node (lf 8120639513) (lf 1157560360003092588) (lf 8120639513) (lf 8120639513)) (lf 6241820749) (lf 3490077) (lf 8855419034664868462636)))) (node (node (node (node (lf 40134926016521) (lf 9298239972726016966702) (lf 40134926016521) (lf 40134926016521)) (node (lf 1126004373065261210) (lf 135249057988616) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1777873) (lf 3506491)) (node (node (lf 7674638256168252833928) (lf 9372062995410194464846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 178126521434181) (lf 137448886583316) (lf 178126521434181) (lf 178126521434181)) (lf 139104127639757) (lf 3539313)) (node (node (lf 846764701413179532) (lf 1157540562485264398) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5302214727) (lf 15570108458) (lf 5302214727) (lf 5302214727)) (lf 140204444672215) (lf 9150666008041444212760)) (node (node (lf 129754989961356) (lf 141304022384682) (lf 129754989961356) (lf 129754989961356)) (lf 103367511432038939215151126) (lf 8523833439) (lf 1144006672785145896))) (node (node (node (lf 24740957921293) (lf 9298086856935755857978) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992669) (lf 9395585036) (lf 12684992669) (lf 12684992669)) (lf 843847) (lf 3342663)) (node (node (lf 116558702772373) (lf 9372081028500401651824) (lf 116558702772373) (lf 116558702772373)) (node (lf 40136939708425) (lf 15838576662) (lf 40136939708425) (lf 40136939708425)) (lf 7583948847) (lf 3416479)) (node (node (lf 104464343359630) (lf 141300398063638) (lf 104464343359630) (lf 104464343359630)) (node (lf 5436448841) (lf 134153572876356) (lf 5436448841) (lf 5436448841)) (lf 136905775554793) (lf 8855355975473992138780)) (node (node (lf 11879702673) (lf 1157536168062566468) (lf 11879702673) (lf 11879702673)) (lf 5973286937) (lf 2105585) (lf 810742495758942252))) (node (node (node (lf 918820095555379338) (lf 1144027563506122824) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 17114325175) (lf 945833992576483342) (lf 17114325175) (lf 17114325175)) (lf 16644964585) (lf 3539287)) (node (node (lf 972878685320454292) (lf 1157560353292206088) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 129206375243915) (lf 135250265948186) (lf 129206375243915) (lf 129206375243915)) (lf 7986913395) (lf 9371630615761105649680)) (node (node (lf 1491112) (lf 1157536165243994138) (lf 1491112) (lf 1491112)) (node (lf 7718264915) (lf 127557442535506) (lf 7718264915) (lf 7718264915)) (lf 69827243696187) (lf 8855211861385427648542)) (node (node (lf 1499191) (lf 1157552661139882058) (lf 1499191) (lf 1499191)) (lf 104576584825608357357895706) (lf 3457297) (lf 1080958476085690412))) (node (node (node (lf 927828394321764490) (lf 8855419052257054507084) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2105533) (lf 134149948997646) (lf 2105533) (lf 2105533)) (lf 16846266603) (lf 3342691)) (node (node (lf 120409073885339) (lf 945844441829752844) (lf 120409073885339) (lf 120409073885339)) (node (lf 100344827939109294114947084) (lf 14093533220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136905641074869) (lf 981863889644355600)) (node (node (lf 1342130966965370923) (lf 141303082745892) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 134704470319301) (lf 68727732019293) (lf 9298086841542593069086)) (node (node (lf 16711622839) (lf 1126035157578367094) (lf 16711622839) (lf 16711622839)) (lf 8389369885) (lf 3440927) (lf 9372026947921477763116)))) (node (node (node (node (lf 10201727113) (lf 8855419039062914973748) (lf 10201727113) (lf 10201727113)) (node (lf 4094124061) (lf 78074720927756) (lf 4094124061) (lf 4094124061)) (lf 1712289) (lf 3506497)) (node (node (lf 221207) (lf 9298276022413756923988) (lf 221207) (lf 221207)) (node (lf 116561924366530) (lf 945840589646282774) (lf 116561924366530) (lf 116561924366530)) (lf 132507057627309) (lf 3277175)) (node (node (lf 52228882915351) (lf 1157560353694859278) (lf 52228882915351) (lf 52228882915351)) (node (lf 5302181903) (lf 16778215466) (lf 5302181903) (lf 5302181903)) (lf 139654621749430) (lf 6862900449926877265948)) (node (node (lf 4228243499) (lf 17248632906) (lf 4228243499) (lf 4228243499)) (lf 135804116164807) (lf 140204578889919) (lf 9150566937645734903848))) (node (node (node (lf 1206988891270283277) (lf 8855401027962940342330) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 4228341807) (lf 108861046964236) (lf 4228341807) (lf 4228341807)) (lf 62129454243913) (lf 3539273)) (node (node (lf 47830836387863) (lf 141300800765985) (lf 47830836387863) (lf 47830836387863)) (node (lf 99135164195684672269221896) (lf 10335059994) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13503521123394619293742) (lf 3383707)) (node (node (lf 270361) (lf 141303082745878) (lf 270361) (lf 270361)) (node (lf 14027448525) (lf 115462009143366) (lf 14027448525) (lf 14027448525)) (lf 9445854497302812360920) (lf 9150566931048665137180)) (node (node (lf 11879653521) (lf 1157560357318737988) (lf 11879653521) (lf 11879653521)) (lf 14564384921) (lf 3416479) (lf 7896017206044386557996))) (node (node (node (lf 25840603766799) (lf 1080983764853276744) (lf 25840603766799) (lf 25840603766799)) (node (lf 516153) (lf 882783596853886990) (lf 516153) (lf 516153)) (lf 136355549880488) (lf 3375457)) (node (node (lf 2080612379) (lf 1157506477490077708) (lf 2080612379) (lf 2080612379)) (node (lf 8634058123378647646346) (lf 9224263834251578359834) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7986896979) (lf 8043492064049366286352)) (node (node (lf 57728185999369) (lf 1157560354500165658) (lf 57728185999369) (lf 57728185999369)) (node (lf 119860996235458) (lf 137453047332946) (lf 119860996235458) (lf 119860996235458)) (lf 114248139091603013227069498) (lf 8043591150937750011934)) (node (node (lf 3825655849) (lf 1157562556744679498) (lf 3825655849) (lf 3825655849)) (lf 138003407790235) (lf 3424537) (lf 8043699245025388494892))) (node (node (node (lf 9346855575561) (lf 9298239989218691383372) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450145) (lf 84672327663636) (lf 1450145) (lf 1450145)) (lf 1941613) (lf 3244397)) (node (node (lf 981886983952629915) (lf 1157559254048997388) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 130305886871749) (lf 16509747236) (lf 130305886871749) (lf 130305886871749)) (lf 136355885252788) (lf 7526974227183351070744)) (node (node (lf 24741897609229) (lf 141304022384676) (lf 24741897609229) (lf 24741897609229)) (lf 134704470204565) (lf 114852675792886373586534460) (lf 9298140884738121613342)) (node (node (lf 16711622809) (lf 81372987424776) (lf 16711622809) (lf 16711622809)) (lf 6376087583) (lf 3227941) (lf 927837185985019950)))) (node (node (node (node (lf 9597722763) (lf 1080966172667084858) (lf 9597722763) (lf 9597722763)) (node (lf 4094009373) (lf 693631311247785996) (lf 4094009373) (lf 4094009373)) (lf 942187) (lf 3195205)) (node (node (lf 29139004497941) (lf 9372026971011221946454) (lf 29139004497941) (lf 29139004497941)) (node (lf 1468229558850879559) (lf 108856349065238) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 1080994218401956012) (lf 3449251)) (node (node (lf 34636696838159) (lf 1157533965818052628) (lf 34636696838159) (lf 34636696838159)) (node (lf 113813078204559) (lf 1126010965704917034) (lf 113813078204559) (lf 113813078204559)) (lf 66528440393833) (lf 8043537106642709839900)) (node (node (lf 104465417232526) (lf 17248878696) (lf 104465417232526) (lf 104465417232526)) (lf 135254427492550) (lf 2105473) (lf 9372080988917983051816))) (node (node (node (lf 112709673787531) (lf 9371927876426256826426) (lf 112709673787531) (lf 112709673787531)) (node (lf 8523341871) (lf 129751768203276) (lf 8523341871) (lf 8523341871)) (lf 66528037642281) (lf 3293515)) (node (node (lf 1253401) (lf 1157532865501102088) (lf 1253401) (lf 1253401)) (node (lf 50033081294923) (lf 1125984577425588250) (lf 50033081294923) (lf 50033081294923)) (lf 7584194609) (lf 878300894926897196)) (node (node (lf 1319065) (lf 88521021145114) (lf 1319065) (lf 1319065)) (node (lf 14027432081) (lf 135253218738246) (lf 14027432081) (lf 14027432081)) (lf 2056315) (lf 9372026939125384740892)) (node (node (lf 64325524299813) (lf 1157540566243360838) (lf 64325524299813) (lf 64325524299813)) (lf 1794139) (lf 3547567) (lf 9297969755648862617644))) (node (node (node (lf 1216014783430770703) (lf 1144046255204073544) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564861) (lf 9529802766) (lf 1564861) (lf 1564861)) (lf 7315742795) (lf 3490145)) (node (node (lf 6107144219) (lf 88520081621004) (lf 6107144219) (lf 6107144219)) (node (lf 59928820162635) (lf 9224434971037418749978) (lf 59928820162635) (lf 59928820162635)) (lf 66528306159669) (lf 774698305577123856)) (node (node (lf 12416524425) (lf 10804871204) (lf 12416524425) (lf 12416524425)) (node (lf 46734814781461) (lf 135255768875116) (lf 46734814781461) (lf 46734814781461)) (lf 139105067163867) (lf 9371783745845017919518)) (node (node (lf 3825639449) (lf 1157562557281550418) (lf 3825639449) (lf 3825639449)) (lf 137453651968154) (lf 3375389) (lf 8043708252224643252268))) (node (node (node (lf 82209907429036952849072140) (lf 8855401038958056620110) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1614019) (lf 107762072190996) (lf 1614019) (lf 1614019)) (lf 62129722466349) (lf 3244399)) (node (node (lf 51129237069845) (lf 725164211931660302) (lf 51129237069845) (lf 51129237069845)) (node (lf 130306155323533) (lf 1062958370958917668) (lf 130306155323533) (lf 130306155323533)) (lf 69827109511271) (lf 9371657641756916432920)) (node (node (lf 59926403915789) (lf 108862456250410) (lf 59926403915789) (lf 59926403915789)) (lf 1098997070629994644) (lf 139104664527037) (lf 9372026940224896368670)) (node (node (lf 67624193450011) (lf 9127149576) (lf 67624193450011) (lf 67624193450011)) (lf 8523604047) (lf 3522857) (lf 8855355985369596788782))))) (node (node (node (node (node (lf 1122313) (lf 9371873826633658515502) (lf 1122313) (lf 1122313)) (node (lf 104466222637210) (lf 127552476479496) (lf 104466222637210) (lf 104466222637210)) (lf 1056861) (lf 3326251)) (node (node (lf 7674566190327676371080) (lf 9298239990318203011150) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 46734412161093) (lf 129752305074196) (lf 46734412161093) (lf 46734412161093)) (lf 13429788191944845393964) (lf 3457393)) (node (node (lf 86322065875085) (lf 1157532865903755278) (lf 86322065875085) (lf 86322065875085)) (node (lf 1062962225558880396) (lf 13288128554) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 113039213253971786519593014) (lf 8043618169236979400728)) (node (node (lf 129754989985965) (lf 141303082745898) (lf 129754989985965) (lf 129754989985965)) (lf 65427317907527) (lf 1153060609204256956) (lf 9371783751342576058408))) (node (node (node (lf 13624369291) (lf 9298077849736501100602) (lf 13624369291) (lf 13624369291)) (node (lf 16980091067) (lf 891789696731217932) (lf 16980091067) (lf 16980091067)) (lf 7986815079) (lf 3211591)) (node (node (lf 117110136316053) (lf 9372063002007264231514) (lf 117110136316053) (lf 117110136316053)) (node (lf 14362927298) (lf 13556596758) (lf 14362927298) (lf 14362927298)) (lf 7584145487) (lf 3277179)) (node (node (lf 855771900802187406) (lf 17247322134) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1712209) (lf 115461874925636) (lf 1712209) (lf 1712209)) (lf 113643749955258445950812216) (lf 9297996768450533867548)) (node (node (lf 7583703057) (lf 16778535034) (lf 7583703057) (lf 7583703057)) (lf 8120901717) (lf 2105599) (lf 9371729710346070769708))) (node (node (node (lf 112711552868493) (lf 9372062984415078187066) (lf 112711552868493) (lf 112711552868493)) (node (lf 17114325179) (lf 8707809035685718540300) (lf 17114325179) (lf 17114325179)) (lf 13282160193960348811304) (lf 3277139)) (node (node (lf 101715094446217) (lf 1157554855733985288) (lf 101715094446217) (lf 101715094446217)) (node (lf 129206509478091) (lf 127553684439066) (lf 129206509478091) (lf 129206509478091)) (lf 1153054011597390000) (lf 1135043458626453624)) (node (node (lf 160532187676709) (lf 17248239642) (lf 160532187676709) (lf 160532187676709)) (node (lf 7718215763) (lf 134153975529546) (lf 7718215763) (lf 7718215763)) (lf 68727732068411) (lf 7527046288075924013086)) (node (node (lf 134152768102548) (lf 1157562556476244038) (lf 134152768102548) (lf 134152768102548)) (lf 67626072694811) (lf 3244303) (lf 8855274919476792344620))) (node (node (node (lf 113811198713999) (lf 9298086866831360507980) (lf 113811198713999) (lf 113811198713999)) (node (lf 1548473) (lf 115458251046926) (lf 1548473) (lf 1548473)) (lf 8255266891) (lf 3228003)) (node (node (lf 6107389979) (lf 882782501436162060) (lf 6107389979) (lf 6107389979)) (node (lf 59928551710733) (lf 13153894436) (lf 59928551710733) (lf 59928551710733)) (lf 13724936103172250681396) (lf 9150359758868735950864)) (node (node (lf 10994736881380318609451) (lf 111061479538724) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 102762974726248130400632852) (lf 9076707920249398837318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144052309766652090) (lf 9298077834343338311710)) (node (node (lf 12416639157) (lf 1157562559026380908) (lf 12416639157) (lf 12416639157)) (lf 6241820701) (lf 3522845) (lf 9298140892434703007788)))) (node (node (node (node (lf 40134926082057) (lf 9372062977818008420398) (lf 40134926082057) (lf 40134926082057)) (node (lf 137451571470490) (lf 137448081276936) (lf 137451571470490) (lf 137451571470490)) (lf 2105561) (lf 3350935)) (node (node (lf 188437) (lf 9372081009808703979598) (lf 188437) (lf 188437)) (node (lf 178126521466949) (lf 9224416953340374351892) (lf 178126521466949) (lf 178126521466949)) (lf 130307900154029) (lf 3277173)) (node (node (lf 1302559) (lf 1157552657113350158) (lf 1302559) (lf 1302559)) (node (lf 43435743043599) (lf 15838576682) (lf 43435743043599) (lf 43435743043599)) (lf 140204444672183) (lf 9372026936926361485336)) (node (node (lf 1062952877965025420) (lf 13154656324) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 119311441748167) (lf 8523800671) (lf 8855364989270316662824))) (node (node (node (lf 42333143965709) (lf 9371873833230728282170) (lf 42333143965709) (lf 42333143965709)) (node (lf 16980091053) (lf 891789696731267084) (lf 16980091053) (lf 16980091053)) (lf 7986798663) (lf 3424585)) (node (node (lf 954862087519273109) (lf 9372081032898448162936) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 57729796874311) (lf 16375513110) (lf 57729796874311) (lf 57729796874311)) (lf 8523472943) (lf 3441021)) (node (node (lf 1318945) (lf 141300532297750) (lf 1318945) (lf 1318945)) (node (lf 7583965257) (lf 135253084520516) (lf 7583965257) (lf 7583965257)) (lf 136905775554777) (lf 9298077833243826683932)) (node (node (lf 16174686383) (lf 1157552660737228868) (lf 16174686383) (lf 16174686383)) (lf 8120901657) (lf 3252619) (lf 7527082324569524437036))) (node (node (node (lf 918828891648401546) (lf 981902372551442504) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226783) (lf 84671925010446) (lf 12819226783) (lf 12819226783)) (lf 136355549880488) (lf 3359067)) (node (node (lf 972878685320454280) (lf 1125988426656464904) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 129207314800843) (lf 137449289236506) (lf 129207314800843) (lf 129207314800843)) (lf 8255348851) (lf 5829873768000938803216)) (node (node (lf 1491118) (lf 1157540563290570778) (lf 1491118) (lf 1491118)) (node (lf 12470512453668972429395) (lf 129756465823826) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 69827243499579) (lf 9297933719155262193694)) (node (node (lf 16577405111) (lf 1157554860163170378) (lf 16577405111) (lf 16577405111)) (lf 138003407855819) (lf 3490065) (lf 1116987273641525292))) (node (node (node (lf 927837190414786698) (lf 9150566957436944203852) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1515697) (lf 135249460641806) (lf 1515697) (lf 1515697)) (lf 15906726091) (lf 3211625)) (node (node (lf 120409073901723) (lf 1157540562351046668) (lf 120409073901723) (lf 120409073901723)) (node (lf 100344827939109294114897932) (lf 15570108452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 138555110105300) (lf 8855364976076177129488)) (node (node (lf 1417261) (lf 134148203511841) (lf 1417261) (lf 1417261)) (lf 117112149942421) (lf 68727732019261) (lf 8043744273325080887326)) (node (node (lf 12416622761) (lf 1157562559697469558) (lf 12416622761) (lf 12416622761)) (lf 6376087639) (lf 3522847) (lf 9298276000423524368428)))) (node (node (node (node (lf 11275468937) (lf 9372026952319524274228) (lf 11275468937) (lf 11275468937)) (node (lf 8389107771) (lf 8707502790911056789516) (lf 8389107771) (lf 8389107771)) (lf 140751985574048) (lf 3522881)) (node (node (lf 679959) (lf 8855419057754612645974) (lf 679959) (lf 679959)) (node (lf 1630279) (lf 1125984577425457174) (lf 1630279) (lf 1630279)) (lf 139104127393965) (lf 3375481)) (node (node (lf 34636696870927) (lf 1157562552718147598) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912858300615) (lf 1062958370958917674) (lf 114912858300615) (lf 114912858300615)) (lf 136356019486902) (lf 7526983236581629083676)) (node (node (lf 3154468879) (lf 14094180434) (lf 3154468879) (lf 3154468879)) (lf 1108004270019068102) (lf 1153061709118619838) (lf 9298140890235679752232))) (node (node (node (lf 1207006484530069517) (lf 8855419042361449857082) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 4228341791) (lf 111060070252556) (lf 4228341791) (lf 4228341791)) (lf 62129454243881) (lf 3162443)) (node (node (lf 3691241495) (lf 141303753916449) (lf 3691241495) (lf 3691241495)) (node (lf 99135754527527676485877768) (lf 10335109146) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13503584173789402480686) (lf 3408255)) (node (node (lf 270353) (lf 141303619682326) (lf 270353) (lf 270353)) (node (lf 16174948559) (lf 127556637229126) (lf 16174948559) (lf 16174948559)) (lf 9445854497302812229816) (lf 9298140883638609985564)) (node (node (lf 16174686377) (lf 1157562556342026308) (lf 16174686377) (lf 16174686377)) (lf 16711885013) (lf 3449251) (lf 8043591158634331406380))) (node (node (node (lf 43432789811215) (lf 1117012562409111624) (lf 43432789811215) (lf 43432789811215)) (node (lf 1056825) (lf 891790796242845710) (lf 1056825) (lf 1056825)) (lf 1925227) (lf 3408225)) (node (node (lf 32437673631771) (lf 141296639590412) (lf 32437673631771) (lf 32437673631771)) (node (lf 8634058124478159274122) (lf 9224281848650087874586) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8255332435) (lf 9371657637358869921808)) (node (node (lf 10920940896786848227336) (lf 1125984577425514522) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 119861130453186) (lf 135255500439656) (lf 119861130453186) (lf 119861130453186)) (lf 114248139087094465260372026) (lf 8043600158137004769310)) (node (node (lf 3825655833) (lf 1157552661676752978) (lf 3825655833) (lf 3825655833)) (lf 137453652033738) (lf 3473689) (lf 9150503889449974857772))) (node (node (node (lf 26939175854093) (lf 9372026965513663807564) (lf 26939175854093) (lf 26939175854093)) (node (lf 2105521) (lf 9224065672569438814228) (lf 2105521) (lf 2105521)) (lf 62129722712141) (lf 3309933)) (node (node (lf 981886983818403978) (lf 1157560353560641548) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 112713566560397) (lf 16778215460) (lf 112713566560397) (lf 112713566560397)) (lf 138554908508340) (lf 8043483061248158040088)) (node (node (lf 59926403964965) (lf 1318954) (lf 59926403964965) (lf 59926403964965)) (lf 1098997070630109380) (lf 139105067245805) (lf 9371927861033094037534)) (node (node (lf 1531963) (lf 9126985736) (lf 1531963) (lf 1531963)) (lf 6376054863) (lf 3309861) (lf 1080959575597318190)))) (node (node (node (node (lf 10403029131) (lf 1135009369000837178) (lf 10403029131) (lf 10403029131)) (node (lf 8389107757) (lf 84671790792716) (lf 8389107757) (lf 8389107757)) (lf 194621209395302) (lf 3227973)) (node (node (lf 46731190542357) (lf 9150666044325327929434) (lf 46731190542357) (lf 46731190542357)) (node (lf 1468229559387750471) (lf 344086) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1135037413930401964) (lf 3506553)) (node (node (lf 52228882882575) (lf 1157536164841340948) (lf 52228882882575) (lf 52228882882575)) (node (lf 114363102478534) (lf 1062964968028782634) (lf 114363102478534) (lf 114363102478534)) (lf 66528440393817) (lf 6641602571436743295004)) (node (node (lf 3288719401) (lf 17248911468) (lf 3288719401) (lf 3288719401)) (lf 1777753) (lf 1056895) (lf 6641611587432091074604))) (node (node (node (lf 95118293049483) (lf 9150666026733141884986) (lf 95118293049483) (lf 95118293049483)) (node (lf 8523341855) (lf 134149814779916) (lf 8523341855) (lf 8523341855)) (lf 62129453998121) (lf 3342667)) (node (node (lf 13745439023113) (lf 1157533965012746248) (lf 13745439023113) (lf 13745439023113)) (node (lf 12175328519692063703115) (lf 107762474844186) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 62129722695729) (lf 927848737299611694)) (node (node (lf 1319057) (lf 141297579278362) (lf 1319057) (lf 1319057)) (node (lf 16174948497) (lf 137452242026566) (lf 16174948497) (lf 16174948497)) (lf 69827377979507) (lf 8043537107742221467678)) (node (node (lf 64324987297813) (lf 1157552660871446598) (lf 64324987297813) (lf 64324987297813)) (lf 67626206978123) (lf 3211529) (lf 9371756731943835041836))) (node (node (node (lf 87420906365067) (lf 1135043453861691464) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564857) (lf 1062927584633110542) (lf 1564857) (lf 1564857)) (lf 7315742763) (lf 3514795)) (node (node (lf 50031738724379) (lf 141296639754252) (lf 50031738724379) (lf 50031738724379)) (node (lf 51132458688581) (lf 9224470999834437779482) (lf 51132458688581) (lf 51132458688581)) (lf 64329148440629) (lf 7527046280379342618640)) (node (node (lf 15637881001) (lf 17247322148) (lf 15637881001) (lf 15637881001)) (node (lf 64327403610181) (lf 137454792163436) (lf 64327403610181) (lf 64327403610181)) (lf 1144052860663447770) (lf 981871586225750046)) (node (node (lf 8120639541) (lf 1157554862176436328) (lf 8120639541) (lf 8120639541)) (lf 6241869901) (lf 3391773) (lf 8855364991469339918380))) (node (node (node (lf 82209907429036952849072136) (lf 8855419053356566134862) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1630403) (lf 108861583835156) (lf 1630403) (lf 1630403)) (lf 68726792233005) (lf 3260783)) (node (node (lf 51129237069837) (lf 1157509776159227918) (lf 51129237069837) (lf 51129237069837)) (node (lf 130305886822541) (lf 1098987168514752548) (lf 130305886822541) (lf 130305886822541)) (lf 69827109511255) (lf 6641602569237720039448)) (node (node (lf 90673421238059478307651596) (lf 141300532297770) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1761367) (lf 1153060609606975724) (lf 6641602578033813061672)) (node (node (lf 67623924883483) (lf 107761266884616) (lf 67623924883483) (lf 67623924883483)) (lf 6375989279) (lf 3162411) (lf 9371864819434403758126))))) (node (node (node (node (node (lf 22541666230281) (lf 8855419035764380090414) (lf 22541666230281) (lf 22541666230281)) (node (lf 137451705696443) (lf 129751499767816) (lf 137451705696443) (lf 137451705696443)) (lf 1056857) (lf 3506477)) (node (node (lf 7674638256168252850316) (lf 9372026966613175435342) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1459212463857270853) (lf 134150351650836) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 139104396091627) (lf 3482023)) (node (node (lf 846764701413228692) (lf 1157533965415399438) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1062963875027648652) (lf 13556596778) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 113038991888536552793096246) (lf 7822338305145354944536)) (node (node (lf 129754184654988) (lf 141303619682346) (lf 129754184654988) (lf 129754184654988)) (lf 65427317907479) (lf 2089087) (lf 927833887450136616))) (node (node (node (lf 909811796654784651) (lf 8043708259921224646714) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12685058221) (lf 945832893064970252) (lf 12685058221) (lf 12685058221)) (lf 7047274567) (lf 3227975)) (node (node (lf 117110136348821) (lf 9298276037806919712880) (lf 117110136348821) (lf 117110136348821)) (node (lf 48933166964805) (lf 14093533206) (lf 48933166964805) (lf 48933166964805)) (lf 8523751503) (lf 3375485)) (node (node (lf 104464343359642) (lf 1318934) (lf 104464343359642) (lf 104464343359642)) (node (lf 5436465229) (lf 127556503011396) (lf 5436465229) (lf 5436465229)) (lf 113643749955258445145505848) (lf 9371783744745506291740)) (node (node (lf 11879702701) (lf 17249026170) (lf 11879702701) (lf 11879702701)) (lf 5973385241) (lf 2105597) (lf 6715425585324827770924))) (node (node (node (lf 112711552966797) (lf 1080977167783411784) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819292335) (lf 81373390077966) (lf 12819292335) (lf 12819292335)) (lf 13282196222757367775272) (lf 3293523)) (node (node (lf 119307280490633) (lf 1157559253780561928) (lf 119307280490633) (lf 119307280490633)) (node (lf 113813212455051) (lf 129752707727386) (lf 113813212455051) (lf 113813212455051)) (lf 1153054011328954544) (lf 1144052856904466556)) (node (node (lf 12282355881) (lf 1157532866709061658) (lf 12282355881) (lf 12282355881)) (node (lf 6107619411) (lf 135253487173706) (lf 6107619411) (lf 6107619411)) (lf 68727731871803) (lf 7600833264370896437278)) (node (node (lf 134153036538004) (lf 1157540566511796298) (lf 134153036538004) (lf 134153036538004)) (lf 67626072629275) (lf 3293455) (lf 963864884029227052))) (node (node (node (lf 113811198697611) (lf 9371873843126332932172) (lf 113811198697611) (lf 113811198697611)) (node (lf 1548465) (lf 127552879132686) (lf 1548465) (lf 1548465)) (lf 8255266859) (lf 3260771)) (node (node (lf 102814874558603) (lf 1157532865769537548) (lf 102814874558603) (lf 102814874558603)) (node (lf 59928551661581) (lf 13288128548) (lf 59928551661581) (lf 59928551661581)) (lf 139104933028053) (lf 9371720687753653223440)) (node (node (lf 1342130966160048171) (lf 141300800765988) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 102762974726248130400518164) (lf 9224317903835385970762) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2072701) (lf 8043708244528061857822)) (node (node (lf 12416639145) (lf 1157560360539963508) (lf 12416639145) (lf 12416639145)) (lf 8389369933) (lf 3359007) (lf 9150666019036560490540)))) (node (node (node (node (lf 1188989886728896521) (lf 8043618184630142189620) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 137451705688218) (lf 639588115316588556) (lf 137451705688218) (lf 137451705688218)) (lf 1777825) (lf 3375425)) (node (node (lf 221205) (lf 9298239993616737894484) (lf 221205) (lf 221205)) (node (lf 13691822274) (lf 84665214124054) (lf 13691822274) (lf 13691822274)) (lf 139104396091597) (lf 3211639)) (node (node (lf 17044242358287) (lf 1157554856136638478) (lf 17044242358287) (lf 17044242358287)) (node (lf 52232104534031) (lf 16375513130) (lf 52232104534031) (lf 52232104534031)) (lf 136905775308983) (lf 9372080980121890029592)) (node (node (lf 1433647) (lf 17248600134) (lf 1433647) (lf 1433647)) (lf 135804250415315) (lf 8523800639) (lf 9150512894450206359592))) (node (node (node (lf 42334217707533) (lf 8043735281518988918842) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091037) (lf 945832893065019404) (lf 16980091037) (lf 16980091037)) (lf 1908841) (lf 3457353)) (node (node (lf 116560313417877) (lf 88520082333708) (lf 116560313417877) (lf 116560313417877)) (node (lf 57729259986953) (lf 16509747222) (lf 57729259986953) (lf 57729259986953)) (lf 13503584177088205996110) (lf 3506557)) (node (node (lf 270367) (lf 111061479538710) (lf 270367) (lf 270367)) (node (lf 5436416017) (lf 137452107808836) (lf 5436416017) (lf 5436416017)) (lf 136905775456473) (lf 8855401011470265925660)) (node (node (lf 11879686313) (lf 1157554859760517188) (lf 11879686313) (lf 11879686313)) (lf 14564384981) (lf 3318163) (lf 7600869300864496861228))) (node (node (node (lf 918828892453732493) (lf 1135024762163740744) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 17114325167) (lf 78068144439310) (lf 17114325167) (lf 17114325167)) (lf 16108036264) (lf 3391835)) (node (node (lf 7969822190145161560200) (lf 1157562552315494408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 129207314768011) (lf 7748524308352129875994) (lf 129207314768011) (lf 129207314768011)) (lf 7852679251) (lf 6346391609265000529936)) (node (node (lf 1384489) (lf 1157554856941944858) (lf 1384489) (lf 1384489)) (node (lf 120410953392339) (lf 134154512400466) (lf 120410953392339) (lf 120410953392339)) (lf 67627683373115) (lf 9371720695450234617886)) (node (node (lf 16577454263) (lf 1157559258209747018) (lf 16577454263) (lf 16577454263)) (lf 120410684874907) (lf 3522833) (lf 1144008871808401452))) (node (node (node (lf 927837191354310794) (lf 9298140910026889052236) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1515681) (lf 137448483930126) (lf 1515681) (lf 1515681)) (lf 16846250187) (lf 3309929)) (node (node (lf 837756402579759242) (lf 1157552656979132428) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 114912724082885) (lf 15838576676) (lf 114912724082885) (lf 114912724082885)) (lf 138555110105268) (lf 9298239956233342550032)) (node (node (lf 59926672416811) (lf 134149076582436) (lf 59926672416811) (lf 59926672416811)) (lf 134704470319253) (lf 114852675792889672658288700) (lf 8855419026968287068190)) (node (node (lf 16711622837) (lf 76974940848136) (lf 16711622837) (lf 16711622837)) (lf 6376087631) (lf 3178789) (lf 9372080991117006307372)))) (node (node (node (node (lf 11275534473) (lf 8043618185729653817398) (lf 11275534473) (lf 11275534473)) (node (lf 4094074909) (lf 81373255860236) (lf 4094074909) (lf 4094074909)) (lf 876647) (lf 3547567)) (node (node (lf 679963) (lf 9150666042126304673878) (lf 679963) (lf 679963)) (node (lf 47834058006599) (lf 294934) (lf 47834058006599) (lf 47834058006599)) (lf 1135039063399416012) (lf 3408249)) (node (node (lf 52228882915343) (lf 693635715132768276) (lf 52228882915343) (lf 52228882915343)) (node (lf 114912858300559) (lf 945866977925742634) (lf 114912858300559) (lf 114912858300559)) (lf 139654554370230) (lf 8043492070646436053020)) (node (node (lf 11879702671) (lf 17248698450) (lf 11879702671) (lf 11879702671)) (lf 118761685926086) (lf 140754603163838) (lf 9371927866530652176424))) (node (node (node (lf 1207006484530167821) (lf 9150566947541339553850) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8523341883) (lf 115458116829196) (lf 8523341883) (lf 8523341883)) (lf 66527500755017) (lf 3195211)) (node (node (lf 5838725143) (lf 1157502079175065608) (lf 5838725143) (lf 5838725143)) (node (lf 99135754527527676485861384) (lf 891797393312661530) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1974385) (lf 3506559)) (node (node (lf 1319071) (lf 141303753916438) (lf 1319071) (lf 1319071)) (node (lf 14027448465) (lf 129755660517446) (lf 14027448465) (lf 14027448465)) (lf 9445854497302006923448) (lf 9371927859933582409756)) (node (node (lf 16174686353) (lf 909835987185123398) (lf 16174686353) (lf 16174686353)) (lf 14564368537) (lf 3482023) (lf 8855247897879028072492))) (node (node (node (lf 1215997190170869775) (lf 1135026961187029064) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1056817) (lf 1044913185855143950) (lf 1056817) (lf 1056817)) (lf 893035) (lf 3440993)) (node (node (lf 50029859676187) (lf 1157509776025010188) (lf 50029859676187) (lf 50029859676187)) (node (lf 1679437) (lf 9076743924857162055706) (lf 1679437) (lf 1679437)) (lf 2007157) (lf 6641602564839673528336)) (node (node (lf 11879653513) (lf 1125984577896005658) (lf 11879653513) (lf 11879653513)) (node (lf 1744981) (lf 137454523727976) (lf 1744981) (lf 1744981)) (lf 140204713140459) (lf 8043618172535514284062)) (node (node (lf 8120639543) (lf 1157554860700041298) (lf 8120639543) (lf 8120639543)) (lf 120410617757850) (lf 3490073) (lf 9298077842039919706156))) (node (node (node (lf 44531361882121) (lf 9298276018015710412876) (lf 44531361882121) (lf 44531361882121)) (node (lf 2105505) (lf 9932406804) (lf 2105505) (lf 2105505)) (lf 68727060930637) (lf 3342701)) (node (node (lf 981886983952621706) (lf 1157562552583929868) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 130305886871693) (lf 891820483057057828) (lf 130305886871693) (lf 130305886871693)) (lf 2023543) (lf 9371648634557661675544)) (node (node (lf 59927477723179) (lf 2105386) (lf 59927477723179) (lf 59927477723179)) (lf 972894631594852500) (lf 139105067245757) (lf 9150666011339979096094)) (node (node (lf 33539064422427) (lf 693629112224530440) (lf 33539064422427) (lf 33539064422427)) (lf 8523604055) (lf 3326245) (lf 1144009971320029230)))) (node (node (node (node (lf 13624254603) (lf 1144016568389795898) (lf 13624254603) (lf 13624254603)) (node (lf 8389107741) (lf 8707556834106585333772) (lf 8389107741) (lf 8389107741)) (lf 1925315) (lf 3293509)) (node (node (lf 46732801187861) (lf 9298239996915272777818) (lf 46732801187861) (lf 46732801187861)) (node (lf 1468229559387799623) (lf 137447141097494) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 1135039063399170220) (lf 3187075)) (node (node (lf 86441664369572614550798358) (lf 1157560354097512468) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 114363102478478) (lf 1126015363751493674) (lf 114363102478478) (lf 114363102478478)) (lf 66528440295481) (lf 7527046286976412385308)) (node (node (lf 7583703087) (lf 16375881844) (lf 7583703087) (lf 7583703087)) (lf 5973401673) (lf 1056893) (lf 7600842279266732589100))) (node (node (node (lf 112710479093899) (lf 9298239979323086733370) (lf 112710479093899) (lf 112710479093899)) (node (lf 12819325111) (lf 135249326424076) (lf 12819325111) (lf 12819325111)) (lf 66527500509225) (lf 3457357)) (node (node (lf 84628054252200188107210772) (lf 909815644542287880) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1486246156383649867) (lf 108861986488346) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 111225898279994892218925104) (lf 981891933633462330)) (node (node (lf 29140078370853) (lf 10335035418) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728595) (lf 115462277578826) (lf 1728595) (lf 1728595)) (lf 69827377979483) (lf 6420241643651337650206)) (node (node (lf 103366442524820) (lf 1157554859894734918) (lf 103366442524820) (lf 103366442524820)) (lf 52232909905995) (lf 3293453) (lf 837764093523214380))) (node (node (node (lf 96216999387275) (lf 1144050653250650184) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564849) (lf 107761669537806) (lf 1564849) (lf 1564849)) (lf 1007723) (lf 3539297)) (node (node (lf 3959676955) (lf 10805673996) (lf 3959676955) (lf 3959676955)) (node (lf 59928551710789) (lf 9224480007033692536858) (lf 59928551710789) (lf 59928551710789)) (lf 68727597867093) (lf 7895981161854204739600)) (node (node (lf 15637749897) (lf 107762944606244) (lf 15637749897) (lf 15637749897)) (node (lf 64327672045637) (lf 135256305746036) (lf 64327672045637) (lf 64327672045637)) (lf 1144052860663447738) (lf 1144001175227007006)) (node (node (lf 3825541145) (lf 1157560359734657128) (lf 3825541145) (lf 3825541145)) (lf 8389369947) (lf 3440925) (lf 9298086849239174463532))) (node (node (node (lf 82209907429036952849055752) (lf 9298140911126400680014) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1663171) (lf 111060607123476) (lf 1663171) (lf 1663171)) (lf 13429788193594314408012) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 88520215789582) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1062963875027697860) (lf 1062964968028782628) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 69827109511223) (lf 7527046284777389129752)) (node (node (lf 130304007577741) (lf 141300800765994) (lf 130304007577741) (lf 130304007577741)) (lf 65426781003847) (lf 9445872513900345131196) (lf 8855211866882985787432)) (node (node (lf 11585104751533025091610) (lf 108860778528776) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8523603999) (lf 3195179) (lf 8855364992568851546158))))))
set_option maxRecDepth 524288 in
private def p20344 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfac60f859b082209ac131802100460c0c23984990ae211ac1ed820b181917462d285ab0262307c2d488a9082209dc13a85d10d2e30d440a89350e1a0eb40f180c1017e001404c808b0de2001c3cc859b04ea09c413581c902c2135c2178528926b16942d58c35102a16a42d3840d04ee09c406582c9014a13b449a4c358b4a16a42d588a90ba230d43868c070b4e16942d588ab0b5222a427081b9183e1b0c49a84f108a604a61b98129000530d60ee8131075a026c05f4ba98b52169c5d445d38d36174a387c27700361c3a60fc5ab0b4a1b0c0018945803a2512606c8410a8e2282443c891014e2052164c5a70b4a16ac45585a91152137c2708891014a2052163c3d90a7615ba094c5ab0b4a104413b827504d60c041648023004a0b1c4508087021204a444386f10e761dec02a80d711f922f623983068baf19742eb48bb833e12fa43cc023000521d64de830b13951ff610f81028433138410c46c790f222f44d482af1359172e2e9869b0cad16de2db85ca8bcf1acc2f3429384f60a4a347c6a10d1d114e61887d90b56169c2d2836f08a6107c36186c7092e11dc601478b8b521694289470f803a04a2229c7d9188e114c387836f18661fbc601470f8b56169c24f8c37014a30ec61a801288a71f642d585a90b4e169413a827108a62eec43a887910b6217c387849708d611b40b08b9d0f160f5421d8c0d10b11c3e3fe8bbb04ea09c40b0870e90f322f4158887890eb114c5dd85ab0b52169413a8271117626a44d682af10b6217c21d81610f151ff62d585a70b4a218423b885a88a72eec22947ef8b56169c2d287fd0fde22aa3cdc1b909dd114e3ec8c4b183e114a387c5ab0b52169462289dd1152216c21f879888a709d413881610b52169c2d28453188a11dc45688610e1e1e6c21c8874989709f42d585a7082209d4135849f092e11b40c182a316fa0c7a622c5a90b4a27744d788c50562311442f4c4993660b7c4e84c4588761e2a461c5a90b4e028c05084f08fdf11ec3f747fd8b5616943fe4879855626f2229c5ab0b52114c2d288a90e1a1e6442d843f10eb003446147fd88ee11f43f547d98b56169c2d2887510f21ff4622847918661f62623c373186131163fe899c98871ff42d285a710f216ac43a827504d606343ec8479133931062dd85ce987f2ddc20e4b9f883a2e7c15f47fd8ffa30ea61ec07317f6244261dc5a70b56304624f827504d6060a433c289182205023fec5a70b56169443a841104ea098c24b846d16fe066c18f87fd0956219a61cc5dd0d561742342c5b70d0922f645e88bb0552230a317c6870c5d30de2d485a709dd30d601c8002986709d413581848bf716ec2fd4c318b52169c2764c2f803e000a616c005185709d41388160985300940014c278082000a612c29d18470a2c610cb870c45307e2068271019930761e389c69837069419884be843308642b94c19843e0fac2948573182f1a5c60ac6ab0d51304e14686210bee0512608c5f50c3f194430f4c0f8b761762606c9e113960f044ea4c0b89ae070a30cc41d0c32302634f866092d72614478817312d5301e206827704e2032a602c30b1389300e4eb80951265300600e800297ff0b840b980730db92ff62d385a50aba0f444a24bfb8042000a5fcc0e902112fde224853897eb0f841f6896097e7096429386990c2125864b081028253098c0944bf188121644358865291cf04e420a48e391c6239c13c44c98b5613225f7c4b9084612ca148c27b05212fb613e800297d711c42104be9803a01225f3c3a112c12f962dd865e8d3316d434c49618812177435586548cb716e432d84088c83197432046b18d661ac24afc96112be09e25f1c46b09392f86235849a97bf06bc113818297bb04ec066840d04f12f6e11381af04f1032609d80c8824b04dc0924bd988d610825ebc5e304b216e4309497792ee25d413c4bd5847e0812054c0a917aa02ba5e5c27b17952f561db80cc972b0afc5ca8168819b04ec06645c38b861a8431b4bd380b6189c2e2c6910b891826359860897a30aec17442a184fa0a825e7c6ab0bb92f362cf85a309012f2e1b6835297931a443514bc7881219343598652978b17f4338c69f0ce122365ca82c08c5316ac2d385a5111a12a444246058ca218a22d8c5b10c092f0e2348bc185862e540b54bbf97220a6a5dec6a10b852ede1868bb6977716ac2d4844a97730aa414789b2976f116c5cdcb9b083918e634886388bef16c42fb4bb582ea05145d9cba70bf9191e32886469763107433386458cfe19125d7c30b13852eb6154829a928b25145d5c09312512ea61b584ec974f1a7c2f74ba58b52169c138826b09de2e740df4ba388b62e862d782c0973f2db431c4b9d8b52169c1b784ec973719a45c1c63b05851e8e2d585a717061e8a5ccc26b04c608125cbcb8905112e56301863b8ca218ea2d7c63b083a16bc3344b93853e2e463128636971f0b7c5c6c2c117170a345c4c635170f1a7c30c4b858b5216941c9851080db006c040806c970716ac2d3847b08fa202a3d1c7a308ee1e825c0c17b05ca03e401b4b7f883e2df600d800296f70b7c1464b79883a0a7c5bbc6630c4b1a843124b6f883a2dbc0b546018d2218022d6c5ad0ccb199420e4b75872e14425b9c47b08fa227a5b8c41d16df18045b6c6910cc92dae4cb84cf1341) (ReplayFast.packedGroup 6 0x16ac2d48853113a10fc3c848419082221c4e14841908221fa400c88b100212a4441488793760e0c4964881975e274243fc9d9070224da432c605053d20b639d85ab0b4a20a4254882c8ccf199c20e480584ea098c138826b12ed1e3e23485a70b4a201440185410a7e2f023c6c30b131d1e1e3c6878f08721e1a430c58909691fce2d585a910021ffc21c87f28cf31a8433c485b93ce27645d489b28cd719ac20e46638cc61072422c4d1134521061bf89968a8f15342a384de8a8b152c2a284de90772054440854110fd20ae16b8ba0904f0c2c4df482185ae0b0240ac5a70b4a209c416853f10551fbe2d387d9104a14fc41047eb85be251a3e8c46917291e863d084a70f3d1e662d287e10b561f74254879e8f0b06540b3477b832a05aa3bac2a905111da6446816a8eb723dc17289e48e7712b425580768e6f0b94376472790de21ac23c87d28e1f10745bb829a8ddb1f642d585a710c6129c3e8847910c900e638785ab0b4e1ffc3b4888500a61bb401d803910c611f43ee45d98fe6212c25488468b77030c15a85bb0bb11c6623084b3057e18ec340470d827604aa378c5a703de13a429a4571843e15c2361c1e90ba10bb6142832b05d91aa6098821301ba03fa2f6c135005a0fa408145e3837a29f22eec28106de0d4a2e5c1e3075a10242e580be8ba30ecc06544df9776169c2d285a9115a01dc26f899a8b9f060c180849e8b9b0eb419881a5026a10e4004807f056e173c2ddc6170c6516e632e85cc8b670694198807a8ae700ec00144f187ba2f4226fc43910c1114e0ba8968870f09f414743658d5e0b2632e85e28217042c39b872701c61c62085c10b0eb6035c41d42c784fa0c6c15142778b4e16941ed846b0abd07262dd85ec825301dc2d485a5108a10ec3c2410b81ba03543ba40a783fa05a203bc5ab0b4a104413b827504d61b0c60f80770e76042c08480a7058e230c0018021010e004a053c2c70392307c2d285ab00ee1cec13582770216169c36185a9014e04a427840a78b4a16ac03b873b04d6307c13b810b014e30c2163c2c7134107261358c1f04ee16942d580770e76042c22982c711e6104413a81c8858f09ac60f82770b4a16ac03b873b0216169c45585a91152137c27088868393022c378826b00ee1cec08486c3187a231a03bcc1f0b4e16942d588ab0b5222a4208827704ea09c413582630ba20b240458bdd0de21c3403b87d9005a22dc05e800711a61e6422988f309c220545ef849f0fde23c203bc5a50b5216ac454827504c609ac13882c917ba1c340f183ad082209dc60f808b0de2169c455821f07d601dc16384e1102a177442d80090b6a02640e442c780ee104460f82c7060611cc2d285a90b5622a413a826304d609c41648bdd0e1a078c1d6827701161bc42d388ab0b36231c60c8007085e30ac3cc40778822307c1638301060611cc2d285a90b5622a413a826304d609c42e882c917ba1c340f183ad04ee022c37885a71156087c1f581310b36103426b8ba90ae61aa42d986550d2e149427b839911360e0c1c388ed118201dc20442c9858e17442d385a50b5622ac10f83eb183e1b0c2d488a90b361044206800506ca2244164870d075a078c3bd84d70b72310c181830108e60dac2b986a90b661a5c29284f70732226c1c18389054a26ea2dcc1310b4e16942d588ab07d6087c2ee85b90202307c13a826b00621fac0c48c1f05ae30ea3bdc5a70b4a16ac45583eb043e00142ee82c90e1a16a445483ad03c616d404c809b102a09c413581c28b7316942d5800505921c342d388ab07d6087c2ee85a911520eb40f185b50136205404c827104d6302c2f185b90d5e16942d585a711560fac10f8c1f0b3615cc4708c1f058e10442398303186a1f62356c94b05ca235a2dac13110810b262ee82c70b4e16942d588ab043e0fac0988c1f0b361044206827704ea09c413580cb0592026407f85e30b721abc2b9847318190d9616385a70b4a16ac455821f07d616a4454859b081a09dc138826309be0e9449180d1024e1dec06b88a107b60f5c29d833f0ade1ab42da8649186e0d92491c5a50b5216ac45483a50b4e22ac26f82c7043e0fac0988c1f0b361044206827704e222f438680cb013203fc2ef85e30b6a16e432486af06ce15cc14183010fb2114c17388f2917b0e9409881e3013a21060618c3901fd0b1e2d285ab058e009436180028ffb09ac1318206858f16ac2d385a504ee098c093877b058e228406b87fd12b211bc2ae47fd8b4e16942d588ab04d6098c29d854704122102163c5a70b4a16ac455821f07d604c460f859b0822103413b82710bba1ff438680cb01320b2407f89510bc6114c2dc86af0ae60b1c45e47fd8ba216942d5826304ee049c058877a8bbb024c2e842c7843e0fac2cd84d717520b1a2e8c5a50b56307c13a826b0ba2060c3f545d18b4e16942d588ab07d604c42e885b30bba09c42cd85a911521aa4491847304322054135821f0ae6135c0e480990ffa304460f86c3082209dc13a816d00561bc449a80869247307c46a89330b4a16ac60f826b04ea06343f5817b1245304660f85ab0b4a09d413587d9182206343f587ef006223c2608c5a70b56307c6084c3781320274065870c986b307c2d585a504ea09ac01881890fd530360c483030fde1f6249ac0030b4e16942d588ab043e)) (q (ReplayFast.packedGroup 6 0xdac0a94a29854a0a8c62b834f06a60da41b58c5d145205645804a2994ae2ddc51446838b621a0a1a1c96106862baa633c30b05860eec1aa837d186d31960a789ba98c7302c1614c61848e066a258c1750961317e2af824b0b3131760f5853498b70b0c1dd83528d370c3434d4c5985ae0a4a627c2df189d315e1a9829307760b5c3614c558582314e1dd8c4e98a30df414e4c4f86a60d5c1464c4d86d60a42625cc0b1845311e1e88352988b0db41494c438c0630f631d86a098570df41aa4c1f83e214d254cc36b06a10e0e1dd835486870e0c214841d183e187c332863906850e0e1c189611531307e4b08383185525be1858b9e8707258460f842912de25841c18c1f88520a8c1848c1e9603112c19a84c492df10743028c3715cd25b633286390d41054e2148b0112da25bc0a94c3987620e624b0c175085219845d38141029e10a40ba86650c0225840b34c1189721112473c0951541195e0ac81488c5f239c07845878b8e180a258c66518221982220cbdd0d850f9e04a8aa285b712e4331841d0cca19e431d86010cbe12c4160816b08fe161c1dd81f50ace15820a9c6630cca196433c86010cbe054a10ac5b102cd064e0f1861482ef0ccc1474153885212e410a819302de05dc1718152832710a40c9858f0961085625c842902d2059c2408483046606441f3821502a70b6c30a86570a3e18bc220844302a60aca60fcc1f083930de185829e89570afc2558482986b0df41524c2b85be2a6604a8a9898470b7c5cf4c1f8c761a6a5c4cb89057d0d0e14683430581307616f86a097270c345c982be84030804101827895370b94039803487070dfc1c18a9a8d431a841514c1b82a2050260cc37d06120a82608c601174e2f42606c5bf0c0530260a6814b031e053c6044c0b86120a8a604c16717672ecc0a04bf98bea180c5e84bf785be2fd65cb82be97cb187432f848497bb18d431e8ba717b716c45e8c141172b059c5c8c14f12c3063c0a448bd803a22ee13d800290a309ec21046b38a36141e331868f0a0d12f625e816f09051aae0bc82e509091a8618482be8d370afc348c2d7051d1a3600e810501e91a1e17282be8d0b0c3414f467f820a02ba339c6850cad16ee1d585ba8cdb04c44b0465d82622fd2328c42b10a1172e09985ca87c70f9445e42ed87c60bb22b8c59f0ae108662d082188c63168c45d46178b522fda0f6c1ed17b514a62d085288a4f168429345238b42148a080c131020103fe09880fe820704c408145918b3a164203cc13500f114962d0852480ff04d403f407b826a01ea25fc5a3097d030e09980c2817f04cc05f40c1826603022b7c59f0add179630b85e48c1b197431845c18c1a17022dfc6510b7d18fe343863e8c931a6c324462d8d3618b2327c6ab0c9d1936359864c8cd319fc346465f8d2219ca32cc6a10cd916f635085bc883b19a420e44098cbe102232bc6590811195632b84088ca7195420446138ca6102212cc61304b12de62c4845f085212d25bbc27b16f9047e097811e824304bc090407d826a01f23c8c46f0f21174609d85d08b6704d42d946a987c21aa25bac5a318352db609c8bf88c531cec314408b827a022a042c13d0109020e09e8082811304f404441078272041a043c13d010d042609c810885a309fc168412b826e04aa093c137024d131e2d584c6898b16ac26244c38b56130a1a8c28106a11b0e23482c0854b09f415242a384fa0a8a1a9c28106a50b5613f82d4819f04ec06740cb8276032a169c27f05a516162d385848a7316a429c45998b4a166229bc5a90a6d14d62d485348a6716a429945978b4a165a2cac5a50b29160e2d385828b03169c2c0457f8b4e15fa2bec5a70af90a3e13d828e8c2304ec36145f982aa0964308869b0bf1185612c840917ca1852307c1750bdd182612c81ff0c12183a4ecc095152d013600d8081009926ee040801492a311942338459163125364a68b6309aa2d424a6c4d309a22d4a33dc41d16da19ea4a3c41105fe2424487890505be1bb249ac93506a924de16f89a8925327441bf89c68bdf17bc0a046618cc21072491c997012a24a22d7c5af05860eec491835585020d5249ac3bb1735212e2d485a500ee222c21c884a90a710ac4294933911a0c2c484492386fa2de2479cb9105852386206839691af13544cb48c385522306611829a916f3084144483b8b4e16942af4815902a151c41d482980ee16ac2d388289077169c2d2883a915b12e44ce48299052150444248ab8b1201da3c8c5a70b4a1e42454c5a90b4a10345ba48a586b20a2a450c10d00b5172630685c88b8f19442e3485587120a7a424c97d13060aa44bc47878b52169c42e853f10a910f62d58787087a10fc21d8846887b16ac2d48883087a2122349c67f0d251a9633f86a48f0f16ac2d487868f2722844c4479187a615723c4c5a90f221e4c21c8788900716ac2d387ff08f2200a450c98106fe25f244dc29f112318942ff488d86220c4c4dc4887828a17be20e8c090bdd0f161e28c1d12990f161e283c112951e5e2d485a500ee229421d879690ff16ac2d38077113e150441a4851853e12cc3518626909f12e425945d98b5616942ec484d8b4e1694428884d0a7e213a351c6910cf51a7e34f85ef0281155622f84d10b1215522d6c619051915562aa85ad0d45214e22f8b788f23) (q (ReplayFast.packedGroup 6 0xe6230cc5470b4e169430c481d8b4e169440c88590a82215a30cc81f0a7e20722a2c8810a8a16a42d28619109a31dc4c4484d8a8a220430c84cd0fea16a42d288210f2731dc4e8461985061fd429d840d0c3224a441089cf17520f541ca8793109924a626884d510b52206212842713852086233841d0cd618ec2d888208f2724a44dc46198a7610344c38ba907aa0e543c9884c8a8b1fd463c854509a210942ec897f12f2261c23285a90b4e186427645d988ce1fd415b818f0cc210743358b870c7616c441089ab139e17642d585a7093e30c416b8357050d208623382b7031e16ac2d3816702d605b42a38821093d15163fa82b7031e27444e1898908ca109c440895f0a8a150c5e048818fea220263cc7f5099a31e44e889c3131211942138baf12bd31e62d485a518ef146c2c4885e8f2309ac131883b0f22081263ac97d084e260a4b9c97116f225ca639c4231335277e211842913bd31c6302829a98db07440a54c6b899e0d641a64c69970a0742633cb7f122930ee300863902d630b639d82c297672ecc0b4460d8c1a059a60acb8507a918360b6860c977f09f4208827518cd2e0e60a8652944726044f0c0951249272e22589828c330d5c30c828a92472e0c30142b784c609c415b84f7101307440a642b793460adc5c28922900320242d585a90b4a20024afc41d0c7619ac2d885ab0b4e2e7c16182d70a8e288c24f490d8d26199a467c46108be274a445c987032a2442414c98b0b122622250c4a1094610723f9c469173d1e960108126856f2eec15b47a1977e0afa3c7c5ab0b4a1e822ecc16d02cd0ade3d2827b08420adc3fa897f08220c74135826308d61e3c24685d90fc2058c103882c8bb31fd415b846b13a625fc23189cb0846104418e85ab0b4e17643f98809087201dc486880a8f1f30ec3d282fd051d183616b849e856f1fd4208831d0bb211843fa8411063a257c18582b70fe6260c3c7880d13c10ade4af830b0f4a0a0c20887f5063a233c0a482b712c620a215bc4730b52169419684a90c62222c34483a90c1a30b415b482993c209ac1318828919f10443fa831d0c52257c185846118d61e94157884b0952258c46789ad8a7a14fc5cd48cf8b5609d4135898b119e065448a806d11ee060c4b981730fb9258e13d8bd892bf31ac3d2827b08221fd418e89bd12be1fcc42584a917b209ac13189c51053081c414495f92fa11842d585a70e76202421c8077101620344e2890d8a7a15045b7480d8b56169c235849709320b5c0b68c6d02cd202639d85ab0b52169440484a710191e9620887f5063a17643d28907939626e415489aa8f4b31ac2d585a70f4a0b5c483830b121a26b44b189e108d6125a486c4110fea0c742ec86c70fe6257c486490788221fd418e85d90d8e26f44d48c690fe60b8418887f700da241a635c42b084626f23d2c4110fea0c742ec884908c61b1c2d385a50f4a26d42358c6b00da24346368c6f82d607d42af4c6d8b4e1694301863b0d860eec2ae490d881a10443fa831d0bb221240ca8c6912060aa44864c6b88221fd42d585a70602125a4dac9c5136a0aa44f047a588221fd418e85d910921b1c2d587a512c631a43c78311120e01b418087d90ff7129c3fd4c6988221fd418e85d910921b1c0ca895f120d258e20887f5063a176442486c706160aa43c78195121a257e03685ce8f4b17644248463135226b418587f310960afc31486390a9314f433245438a86152426f45cf8b56169c208827504d6173a3d0c7e10f421e92474c27504e209ac131896912be0aa44b147f784ea09c4135826311de23a415488e28fc31cec2d585a50fba12a43f047f588da16ac2d3827504d6126424b82f7030517662d585a50bb21cec3fa84a70fed17be0b985ee916f0aa445b829a8e1f109c3874c679802021a482c1ad09891cb63b280d50e59240e48189050829048e18582be80df048c0cc806e98af170431e46a18d4618e43008311032a1a840b34c5586fa313e1ab8350978f0f441aa4b0185be315257bc281180123b61408bfa834f089c0d3827891d723b4475827889cb146c2724a5785ca0b7c5184a55876e032a34dc6650c721a6a529ca5f055627c2222c2b1088928a65e383c8944705b40b44961866a0a8a257cb77063d12ae5bb8302868705e401a4215842a18f20a9c4ab0852107430f86650c72054c1a18961095e0afc361830b0776313c57b44af895610a420e86050cca18e40a9834312c20b7c6338af6895710a433286a30c7218040a989610956059c0bc84af0d430afc23d84b2895f0c2c18886a0895710a4332865f0c72054c4b08195095e0afc255830b02f21a82257c2e5032a10a420e86050cca18e40a9834312c212ba350ca5516ee2892257c4af16ee319c51244af98ce29520a9c4af02a60d0c4b084290cca18e435084290cca18040b381790d460a0416f847b144612cc1888a28895f063c0a681cb0852199433186390d1e12bc0ca815306860a044b082e505be288c514cb7d14a5054e21486650c721a8421486650c02054c0b386a308f6302c25941538852198c34786650c72063c0a681cb02a612be15f8309095a0a841be850882a713dc1a184290cca18e40c78149029a053c0ca86630cb21a8c141829512c211cc1728a29085e12e460884430752146c1518309058612bc1dd858d06a6) (ReplayFast.packedGroup 6 0x259a2a2c66b083a16c431d8c2d02cd12364bf82df12f10af622d845d12fd0ade21b8ba1086e10e413b8411057a0bfc14882b706ae16a42d284d70a3613844e8851106fa10f44e38bb1069910f62d5827104d60d3c1b681c310250af621b8439085e16ac2d485a710d6199c1478645120e26ac152837d01da271c5c2834f09da15144e840ed8b52169c1a68c6b06ae1c2a050c5a90b4e14ec15e8077091a116421e85410a7e14f42b5856d0ad2028407684370d821b145d0870b89da273a362c5ab082209dc17f8661170e21ac03b85a90b4a0d5c3c1851110d213f414689b28d830a4436286c10cce19141ab828317520dcc385837d069a2e844e3470b80ee16ac2d485a5112a13f4288885b0122247a362c53b07aa2ea4360cba1139d03b603b82770b5616a4208889d107a21c41ea83db01d603b418182ff01a21ce43bb8029052208f41ff810106da1e0c2ed8c07112e179c38580b3023d028621e82bd00ee150429d85ab0b5202843fe883c814310f415e80770a7e14ec1358263014203441ed820b10fd028615e82d7087a123414784370ad2116403b85a90b4e02841fd86c505be1b043cd89ce8d8b01dc4d689aa8d83123415e843d08fa01dc21b853d08b20b7c44389668143123416b843d051e1b1439783a9065615ac2cd865301422f3c360472f91620b7c45946c58fd6252a360c53b057a123403b843d0a7e15ac2b686c10ad210bc2d485a70d8a0b7c48389cf09da1e0c15246c580ee16ac2d485a70b4a26ac4d882e509da04043c185110e5e13f462446c185ae16ac398828f02020b9c17289aa8143123421e856b0752166c195865b05ae15a415e80770a7e14ec2d5840d01421b041ea828f189213f41cc88948d830a0436080e700051b0616b848d087a15a415e80770a7e150429d85ab0b52169c43f828f189213f4419878309da20c414289b081431a7429d827709ee14940f181dd01420f542ecc28117d502862d5827104d61c2440980a1037d10f62d385ab057a1b0421e448d857a14ec13b85ab0b4e12343608bea891b09dc4e682bd00ee14ec29f85d9091a26122ecc2770b5616a42138425086e26fc4f18c151139123629e853f0a82119461d8664857b0af4219848d09721762306c27705520a3c4d745d984ee119429d841108e2173c413831d135a212a2e7c27d0841140e5c28c0289c71624281448d887216a42d386c5087b14ec13b8bea857b10e429d842f04ee16a42d3841104d6098c15e890713560bfc152843d10ee0a1444987831146151c1038842887b09dc4e685a908f211dc61987d4857b09dc4e682bd087a09dc4e68459087210cc333866905220d5c27182b7939e2ea41b982b7138d10f626a84cd0b9d0af62b489cf1752271c1488373056f024448e42778fea264c15b8277054610443fa831f00ce2fb213bc2b7031e09dc4be8469057a20344e242bd977609dc4de842312fa20845dd89bd099a13444e085d9138509de18582b7031e16ac2d3876904ee126424b816d05ae085213bc76908d20adc13a8263057a066c5dd8277031e09ac20f846b087a05b42468167051e180c4da863b05860eec40a8bfb041510f6235876908d20af415b818f0b56169c24f82d7042a0afc31b863d0cf216c40b587870c1a05cc21e4787856e09d41318b7f033518365dd88ef11ee109c425854b0c1910f62358bbb056e063c2d485a512d225cc3c5843c8ed30af45dd8277056e063c2d585a90b4e09d41358849130631d414782fd05ae212c2308719030610e424c8889173e11ac29e898a857b1fd4208831c84ef2eec4cd8769057a09ac1318277040e17642d385a50aba10bc3fa827504e209ac131899312ee08141e88b6b18e61e1a13bc769057a0adc2d485a51076269c13b878b828e144a13bc83b0fea04a41ea82810fea04a413b82b704ea098c5fd819a8ed30af43fa82b70b52169413a826b04c611ac289819b028e081c4d3812907aa23b413b45d98fea0adc2d485a70b4a09ac131878b0a2213b43b4846b028e081c2ec8783869e0f523b4c5a70f161fd415b818f0b562e9424b82d71446051c3c183bb07aa20ec0fa899308d21da23c1c5a70b4a09ac131855d040e176609489a6857b17643c182bd13c211a415b818f1019085623482148c1b0adc0c785ab0b4e11a43358b9f0b62183215ec2bd13160af43c189ed084a176415b87f5119e27b4269833f031e16ac2d3840d0cd616c40b3816d093e0b5c1cc8b9f054a30123c1c2bd134e1e0c4cb478788d60adc0c785a70b4a11a4332860118dd1e0e2358bfc8bb31fd44c94215842a0afa2e7c9c71752273a2a2c51b139d04a62a281290a8e1e5a2a2c5ab0b52169c2a285470a7e20fc421843b0f0515162d3887f0a8a10ec3ca85410f0115162d485a71146150441b42bd8a7610bc2d485a50bb213344ef82bd10422624414851b10bd0af62a282bd0bb209f429d87f50b5216944e8851b10be1e1c1ed8c010b9d0af63fa85d90a8a0a941518309057a119c266842f0b5216944ef895f0f250af6266853b0b52169c2d2897f13121194212851b0cca217442f86390f0e14fc15e861987aa0d3c62c45d98fea17644e789e709a2109441089868bb314ec13582630bb2081c30c45d9885e151440f89df054a16a42d384ed069e2ea429d85a510b2215c29e85d91051207e2a282a5081a)))) (q (q (ReplayFast.packedGroup 6 0x19c3fe881c869b0a4c332841d06ae18e432382c318320d32036c411063a2eec2b6839704ee01b44ee8983132616ac2d3827504d606143ef87dd08ee1f8410a456d80da21d21cbc06d072e260a1cac277072915ae13b89e302f223d22a2c42d10a91496268841c8a3f16ac2d38077101614fc40345039072035439a44e3878e07f45e144d9929e2bdc4eb44bd888621c2255c5ab0b4e1c9a246c27504e209ac131848d05ca238c16f848d84ee26bc17088f0856f104413a8263063e0ada23fcc010415114e3308ba70285110e2d485a710ee11e43ea443d85c22e7a21bc6990ca9107e5bc84d10cf50f7e268890d09c50e5e13b845313b90e564f1817512e10b8e154870e85b7197c24142bd80ee11dc26f42b783361e3a156c47b08f2209211dc2d708b60afc31a8671055a108c25c823b09050ab6208827504c6066c18f85ab0b520ab4401819513950ab6208827704ea098c0cd831f04d606143c7423b84ea098c0cd845b00ce05240a7823b05ae0afc31b8659182108ee13a82630336104418f880302da1bb423e8628843b09dc208827504d60624181879910061cdc0ca88dc82df0c343d0406d80da0702050c8d5011a234a036c067132616ac208831d09721e34423406780ce09d4131806d08220c74400819b04ee10bc050890709560872050c78d04ee16ac2d488ad1105019e05089a700ce265c03681c102de0b8c4d1416f8846115c26984b91816199433186a30cb2213c5c8844280cf019c0b7814c80cf09f403382a2838309dc4ce416f84e2098c634416b8cf212ca033c067000502be4b580af12ba05e446c40af82ea05ec46e406d80da0a8c05785a704fa10841dd82770b4a1044135826300060c7c0108471040a1582076c26b0036008408440678822019c18f406d8b52169420680ed0a2201b45d2839680db169407685a90a2210341cb84370b521694076816b0a2614442d380af0776157422a816f00da07041a9406d882205ac2d285a7015e0eec076855d063a16a4288837d08aa10e413b89cf13820aa4157830b1362231c328828f031e222c0368302838316940b584110b4e02bc1dd855d063a115421b8439047625f44dc892d055a0adc0e0828f126d0ade2d585a705761cec43984d905b50ab6208827705fe0db4046891a847710440b585a50b4e02bc1dd855d063a115421b8439085e09dc2d5827504c608ec4bf821d06062dfc484819b126606543ff423b84ee16ac2d3827504d608ec15682bb110a11f40c287dc855b16ac185886284770b5c18581c18b56169c44284d9173d05ae076842f086e028413b85a90b4a10444f289d3136a271415e827b051e0b5c18184210a220df45c98c6681db028421780ed136a27b4148851b13d22ea41b989db01222482076c5a7015e0eec2d2855d131e10e403b841f01da13f428d8411063a115421785ab081a05ac424897f130e0c2c5d4839510f505ae15682a9087201dc27c84fd0a3e104418e85a7015e0eec2d2856103ea10dc1d4842f081a19ac3318661083a16c431286710c760704306821d0d0a05a40b5828f02f2063c363890300da1fda10ec28f120d070603b83f104ee166c16b8123139a22cc23f84bd0906163c1ef821d0c2903b6208831d087201dc05783f1086e0ea405085ab0b4e166c45a89d113862ebc1568bb9110a0b5c1ef87190cb608ec35b8590815f10e403b843704ee104407684f9091a02bc4e8898913860aa415789b3119609ec5dc82d706060c745d78719031e06540368912815f1234076841b085e10e421b80a104ee16a42d284110a220df421e80af136a271414782d706062e4c5bb8914815f10bc21c80ed0a060a042d285a90a22144c246843700ee13e415b85ab0b4e09ac2928611173a0704001856b069e0f4414880af1092042401e85448ad7104418e85ab0b4e169413582630ac2227c43e820509b2223447689108a4b1044246842f087210fc0768503063a16942d485110a2610dc03b84f9056e0ea405085ab0b4e15ac3c4889f0e1221f40a384d903c60fec403852504761a5435885908ad709dc2d585a90b4e09d4135834f052213b442481850a8b23a40ba87e909b226820e0c27104d60702281c5a50b52144424688e0887b16942d48511120e0a4445485ab0b4e2ea41a7843d139e138444f448d932620140768439086e01dc27c82b7014212344f6850308360a8c18482c30c7a16c42d385a504e2098c2a2856103ea05ac0c788088a8b1034152834f0731140e03b84f904ee16ac2d485a708220a4427682ff1892279c26c8872891b02844d382e38b4a16a45c2851304fa169c208826b00060a8c18f802107ae2f542b042b7883609dc2d485a513c6144c288850302df0df413b89cd082210344df82a9055e18344d788c505ae0c0c1488b93121e0204009861106da0e5a076c27701da273421b8277130a11a40b7841d0c76318a0b7c43704ee26fc4c2860d08d220aa076c43900ee10dc1d4842f0b56169c2cd8411081a09d4138826b04c60af415b86670cc2107432286710c7611fc24082d706560a3c397848d02de05e407682df05c6238c161830907f6102462082a30d8e26a40028bb700fe240c04086ee81db10bc16b828f0b56169c44f890713560a1444782a506fa0d3c07689c6856f0af421b843f056e0b5c23e828f091a151433585f70282) (ReplayFast.packedGroup 6 0xc0c282cb015d01164d382770b52169c2d2826b04c6150c26688450a22267446b89a109da2eec1a78207133612e443f403d85ea0a3a01cc03d00ce24e401e81c11326040c01c80450236038c47c4039807a07044c9827504c60b9416f88d51256006c5dd80e911f2066c4988311097200e2022c03d020624944c9841104ea098c022801b11f20c7c0cd8311032a1fe2022c1c10252098c0818045024e09dc2d585a904ea09ac0c48109014212f2022c03d124a0704036899304ee104413a826b04c60074010830311aa06240958bbf11f20b9402a403d820600f408385a90b4e09d41358277038201142d588a708f61fb40c4801b01cd041e0e08045007a01b413e82770b5616a413a826b08ee11f43f3818908422dfc07340ed87fe08f45f840e7807a104413a8263063e039a071c3110475011601e8045082209dc07182ff00da0a8c074c411095d039e0cd880081c700f40e082770b5616a413a826b10e206142214045838209dc2d585a9082209d41358303031a12f201ec03d0205010e1e880f0807b010c08e803d128a0114050802104ea09ac13b818903821044131831f0336038c46882b702f22402071c1c113260c4410e40a184ea09ac13b818908220c0c0e089930b4e16945cc856107760f5c07180e7091a028414940e78b56169c07380e9055a208a074c5ab0b4e1cb423c876301aa1caa073c7c10e3e03543a240e380da2e140e0899312a61ab427d84f9174502860e0899305ca12341b680a0808b0af403388f704ee264c3ad83db12b2104418181c104ea09ac13181891316082c0578179007e038c3e0403f8e221d2406e8742807b047402181c100da09dc208827504d6098c022810301da039c5b680e9007e00f41eb831f03360d34150834f05261e3c0838387128d041e39d87a30789039e076811d0086264c0e085a70b4a09d413582630ac2039c0838109007e00f4057819b069a0f0c1cb82bb078b16ac39d87fa872f104418f81c1072e043c1c38746872f104418f827712162f2c4a343878b4e043c01c84790ed50d3613a82630336104418f81c1132623f449e8311032a200c3c74045808a0d34135810900ce256408e81c10b4e0e1c1cb8103003600fc48a810f0e9a11ec3b24397870e0d34135810900ce256408e81c108ee11e4081801b007e24540878744870f0d34135810900ce256408e81c10b56169c081801b007e245408787790ec611f43a5434d823a040c15ec1c100ce264c13b841104ea09ac00e80211316062418180870eb623dc48a805582f21d1436e805500a60852138c08100250476131812b024e0084081411b84ee10441818b7705fd040e5f6806c814b023407f404584ee30ca021c263008a010c0938277082207040948387060501162088277038204a417f8303005201dc26f847900ce01b413e85a5081a09c406580990522028c0528045043e0fac08182c90d5e15bc2708c270f7901166138720808709dc20881c102520c0c014807709be11e403385a50b362eac02182bd0df61bdc381812f043e0fac08080450bc20b245e786cb0b6e1abc0d283310b6615bc08d811d04b2148432942bd84ee10440e0812906060bfc03b84df08f21694058828300521d3c02286d50b9a1d7a143c101027f16cc2db85e08087104413b81c102520bfc1418303005201dc26f84790b4a011c02187030dce17343e740679776019a094c2bd0fb102be2d585a7015e1f4c3f284770fc502be0b685ab0b4e2dcc255406784ee019c057898480cf01b40948b85069a108c13b8067067e264c23285ab0b52169c208813f072e216c4f3828305be13b417f87d906ae0a1c30f84b910e614f420e4397869a12e4455413f815e01b40948b85069a108c033899308ca13342b489890a36198c33386590cd2111c27282770b52169c13a826b030a257409f87ec825304a41a6c0af130504a603381290a760f54057899313020f0423f881c825314ec1ea899308ca09dc208830302520e5c26a83c513ba108c4c9827708220c0c036834d17410f1626a827708220c0c4c984650b560f1447782e505821f64435863b09410f1621184d504ee1044181899308ca01b41e2834d869a12321e2c46517410e5e23282770b5616a42d3827504e209ac13189d513ae23ac1728430825309dc2088303132616ac2d3827504e209ac13183c113aa275c47582e50fb214fc25c8872815f14ec4c9827704d6098c1cb83bb0782151c0578207078a04a44eb43c5872e02bc1e2838780da09f46004129932609dc208827504e209ac131830311d60b943f740af933602bc212839700da09dc2d3841104ea09ac5c2838702520c0c0c4856b0fb214fc3eb412993260e5c1e3899b015e10940368b8515ee254a057c99b13260e5c1e083bb0a86151c1e3806708ca14ec33286630c0219640b480af08fe04a40a78c1104ee1362057c277015d11fe036827d04d6098c23f43979336264c29d839707b60f542a4856d15ee12322b6c3970a7601b44c9846513360f541ed8b850a9215b41c384d10cca18e416183090c320a821c3c2d700da09dc4f18387189115b64c98277084a278c1728c49117a23d22a4c27700da2e1419f8067132611941608635170e19c44228ba1084a278c144885b136615a445e86ab11e910c616087d910da21ac4378639086215221cbc99b0a76)) (q (ReplayFast.packedGroup 6 0x3f409b847a800f03f40ef80d5026e04f436984430216068400c825300ce11cc0fd8007089a01dc2b882170d5d001e07e81df0886035408581a1003212ac08a83ad026e04e4119875104621d540fc813d0da6084c0338473025a104c0ea81190662001c01f84950ec200b41f4817d0d1216e4320865b00f60bac187805105720c7c3b3417d827a04dc3698331097e10ec10d4007866200ac0be86070b7201fc003821b828e1cf20eac137027a1b4c09c848f09221d84027802d11b5068609e813701fa077c06a86d300ce04e42d1859f02321dcc24784910ec2013c01688ae821704f409b80fd03be035436981a50232019c09c81a1007e122435c8420803304dc07e81df01aa110c00c83ab0eb9006609b80fd03be0354221806708e604e410d81d503c6076c3aa81150ea61234085823900ee11342b0841f0ae21abc35386b1047a0fdc3b6850f0032128c08c423d827a04dc07e81df01aa1b4c096865b0662164408c84f7003108e6033826909d20f0c2c0421b827a04dc07e81df01aa1b4c1098443025a096410bc47d0eb9077e07e813701a61d5a0c9c3310ce62dd208cc13702721cc406a876e803304dc09c80fd04c21654085840f04de14dc221813d0276112400c81930232001c00686ea832704dc09c871b01aa1cf208cc8cd0b12232208ac0fd022a20da03bc0fd026e04e403b4117846e164208ac137027211da089c173110d04461d68192821f10a42c4850881fb04dc09c80f3128103ee1b5835280cf04dc09c80f300ce250207cc0090f7d03b6295844a81b30c440ca8214817f078c1d68bf280cf02fc0728066817f019c09b8139017e036c38940bf81c2019e06c841304e6129409d80d90e0a019c41b83ad03c612cc09c8723027a1ba409b8757025a09a413980ed0a06160c07c80bf043606143e140f98d7e04dc3ab8139047a11fc08540bf81f20cc40d2861504b203ec07e85b90bae16cc08780be81f3069407c40ed834a0eb40f1821f01da03e608c8117022609642dc85d708f103b610f83eb066206941d681e30c2a102408a8111188216cc07c85ca80cf12cc06c813b0e0a04e4391813d0dd204dc3ab8067081e09bc0968269042e08e40ef81d503b61e0440b880f0862123441a810b06620ffc13b85850a6a140c27b881907d60eac076427782761c1409c8723026e1d5c09684d709d613a4417850307ca0e9c13b44b381b2104c13985a3094b131441a423981b208e410b84b302761c1409c8723027a1ba4096825908fa206211cc1370eae04e411e82390216123440b42178272036439181370eae09a410b821f101e1294281447d8bae16e41d5847c896704f437481a3034a1e042188834895f142c2cc44ab826e04e411882370eaa123408544a589d21612251c13702720354246810b027a1b4c1988213081e04b43788c5d089a1dcc2b084d713d615bc357858d0cb51236130850d0b3111f6004832f018603e403f40d981b211f223fc557084111f609b813908f7037c38b406784c214ec2cb806688f316cc07c80be88ef1ccc06a8770889b03541f58772888704dc09c813b0df2035437a44378b42078c1d684370a4d10c6209827308921322033c1370272042c134853b0b06107c03381370eae04e40698722883f04dc09c854d0a8201da033c137027214fc0338758882b05cc0a04411832a118c259440d873e0fd420443c5844e06fa1e1c46b0ac90e5e169833305a90e5623585750ac5097638683b304ba032a1c3c46308390d361998355038e0d4a1a1c42308ae198218dc13d026e01aa181c52b09dd0bfe4bd82ab11710bd610f856e859714ac22841e982b600640f4814a856f0cdc15b418b8562146c14582cb088d061e0c3826703150b3e21183131759048e23081228597187c33742bd857a0b16188831316610af6530830b14c50ade0d58065010d093e1278598855b12e4241427985c20a2213bcb830add09d61708b89051909ae1e6835484c7057c0a4424386220b0a11dc2490255087618882c30b86016a107c2430255083610380ee840310b414e41ed86da0a420e3c3af01cd07161e682d283830b7c15f41a7804611bc169418d8a1e31720c4c3b10a6d059622e816682530ee4065411d82f20d0c606816682370f341a9410982ba07340a540398072069a083c0390c5d040e01c820081d300e40f640e780721052071c03904f1035e106825b041d01160e38265038900e601c804508de1e42057c8910535028616b830905a101de281877280cf035c39240558852107a022c277133a00e413f8421134e01542a383bb08b2011401c826b04c6019c29f8077025211e41628805040e20b440a8165094a2dc2033c9a700aa151c2d585a704d6098c26f80a109be019c073882880cf02bc4d380550a8e0eec01c85ab0b4e103413a826301c6039c033851f1132066c163839a81cf269c02a85470b5616a42d385a504d6098c28982070fe220fc0a384b9089a266a071c0af134e01542a383bb0b5216941be851100ce0df41aa85a50b52144407182a11081019e4d384df0b12116402284a3072a019a071c5a50b520df428889a7007209d4131851f03360c6c1aa8840815f269c26f80550a8e16ac2d3826b04c602862548207107d01b6214855480ab00e413f842100aa0b3c001406796e2059202ac03904fe108413b827504d6) (q (ReplayFast.packedGroup 6 0x4dc09c802f0e2a00ac368402f827a04dc09c8031005e1b32104c13d026e04e43a28711005a1b3a0e1c2e10d8501260468926800f09a41308207131a26944ba84670386041c00383bb027204ec07880491322237c05582e106ae2e320e1c98d0412267c134840f04de070c1bd891906c21b1408380f10092264417088de8413082449381390276023448c836f015503c609b8139004a0f4c07846c78c7a045a362c13902762044394809b0e0d0bde17b89408d0f116c34343d3879e0f4c1044049803a010609e813900920104025420d84d209841e68007040a08341348261004a0812360c13902760db405546b385e60a3a139c4250d6508261048137027209a41308273040e009407746bf832a015235cc311032a2182357c46902cd1ab64a48093125d124e046891885fb265404a892684e709a4130820707aa001a106c137027209a4130804304190616231878480d70bf413982690306061409e81390096000400e8bd900d50c6e491816680d70f6c03542fd841609cc1348183030a0bf44c642ff86260a7a17bc0971329082e13482730082060a083c92701262502035c007081e04dc134841304c2041a020c04100d60b5c1348273030a0bdc24986ac80d70a0c0b682d708260ae4180804117da082c35c813d026e104c18e806a84172fb435782b9082609cc130831d0636066c0a4814f0282219c2fa85f305fe18ec30084690d8605a41dd81f5000d041e083820a8d73256c06c88fe8d5b05b435686af827a04ec00946ad92ca2fb445f89b70556219c0a78151089e27221b8c37101cd09360d4814d049a038a0d4c14b03520532355c46b18bd1a9e0ab819702911a861d983b706a11a560d9808a8d1707f455943dd851e0dda1e5c27f18510aee15d83dd0ca6193c1e5447b848e11ea1a0c341079114a660b85288907120c0b3467b866a2412339c49b092e19a61168580872f0ebc1cb42c197be113a0f5c2e1058107960f281eb09dd0a76213829c8cbf2584225418b884a062a10bc429042d064e21388b6826b04d40c9411d88ba0472303c4610c0d0c5615c8314823311bc08c40a788ce029a2ddc45d0b750b4e01282d285ab009416a410d80b60eec0fa810d01ed173e23585ce8447088c102455d8aea1572120c42304811966152815f187211422b8c27f0ae119460af814a856f0a8c0af82b68c8f09fc43c46458aea2f8a089c46302250b4e23782d285ab11bc16a464188522d92317c1cf03320532314c46d0841186629584ec8c2f117c57a46118aea125a2a8c5890aa10ade0a482b70029183612f85988b4f10a412045858852117c2d343958aea16141ca44f58aea13d2303c463163117362e68b1708ca2c7a2e6c46708d22d9a2e5c45f1635170e230845f16d116ee233846916d10c56230845f15a9086e18a80e6841309841348209043516e656f84d30add09b613681408b67116c31e8c1c8b57092c288443b837210ea2d4c6710901169e333869301f913ce29584f28b4b14ac288459f96221344589459b94de133453545858aba09142cc418989ea13b40f781888ae311bc210456f95ae134456c456d95e6134457a456b96a2132c5a74565959615862688acc8aab116c5c7451388ba144a2a4cbbd00b5120e5e284828a8f115c5f7454385f6039a29ec4690a7a12922a0ca37099305cc1708c3d0bea180c264453f85be116c61e453d85be30f218cc31901cd148661e85f48a3f1184188842317351456230842308390b4e1e982d280ab117c02a451382ea2f42286c42315a1142e16d828c8a07020402544fb831e0c2402d44f997ae17b2125c5150496165a278c391054906de26181b7036a0052275c2e51702315c16044e9861a23cc34244e58c7a048a259c4270965137e0bc84bc89b306f45ac44b389661982264cb95082912fe0aa85fb0d1512f622e816888fb0d5c23e44b3970e1dd216ac3d305a910ee2b3843a895701c400a44a582ea2fe20f3c45708c62c320b0c149029a079c0b044a389a62cb224ac2ab053509b6136848289231354537448d899e2bc216dc2db0c39122622b8463163911f615588c088f706ac071447987020a7a23bc2d70b5911361138184809304e409e80488887109c461443b828a1214136c65f0be50906231866a82b3097c136815918d908061558200847f08fc12044378b32157a218c45705be25ba1cbc39701cd0906120814c883f007407a440d88160dea1efc45708390c3e1878a6a87870e3415243a78c420a321b9ca49012629321a6c18102fe038a187c1bd148d0bd61be893485d70aac145427784ee08e45254277812a2992129c469058504661e68119069a0b52124c45b160108f604b8a4c84730254524421b87b2001a088c1330221085e22f83de8427105c5ee41938b46064a05fc133017d07ee22d8c22820f007408341f1826616ea0efc133086d0756194840c838b116c350415388b6054a0e0c5a10b95039621680e48343116c0e0418d885630da0bec32709e101ee0f8807a80330eb400c412d87d60bd2094c3730521046623781c4822f11a415f41158492049a087c3b10319042e0f9812881fb134408740e587120a7206dc3a90872149a03dc3b50c2d01de177828e8033078c293400781fa001c072800701fa036c07e8019000d019e2a68116803304dc09c80e10e25001e09c80070e46) (ReplayFast.packedGroup 6 0xee43d9809b07ee019620485e50215006611682290f5604bc3db832d024208bc38e82250f520844133825b085e006423985790b2e038c3de844b076a0e7409883b107721ecc04d83f70cb6102433681350d12179401486d70c6203fc04384a701aa00fa00cc22d04521eac09787b7065a0484117871d026208943d4821104b600643dc80650f7a038c1ce83b107720ed43d9809b07ee10242f280ff094e12a406a811f00a5019612d85990a5e038a00cc42f045a08a43d5812f0f6e0cb4090822f0e3a04c411287a90422096c1d480630f7a03b42cb85990f6a155c27b80dd01c621440328307005204042ef8bcf0d32194c00c83ed0dfa0ecc3d940658f521ed406e825b0b2e14ec2cc83a90262084413387ad00fa1ebc032809d034e13c418e40658f6a0fb41f987b30e820e4409581a70639018e071822d045207243d882250f5208dc3d583a9025e1edc1968121045e1c74098821104ce096c0f087b307661bf404d808b07f60ffc3d7874100c61e9c27f80bf003206940cf86970dae1e745e7806500a603fa045c1e302621954088866d0ba6069401480c30dae001404541e187ee13f432d86b70d3a1644291853b03bf135c2be41c9845a08a43d5812f0f6e0cb409d80e30f660edc1fb84fd03be1bf208ac22d04521eac09787b7065a08bc38e82250422099c12d813b0f660edc00686fc81db15642ca80ed0af9018e11d811500c6034436b800907c504be133822d04521aec21084870989049629880e2824308a411686bb04b6168c2ce85a10f6e1ef43dc80e3024214bc23f85948243099c263405381a2014a085c10b01fd047e3a0879d00d21eba085c0d101aa049c3a040c18b2e1ef2059c22d0452029411287a9046a08bc38e80d50d76099c20183e507d21ec43d6813b01c61ecc1db86fd0f5602cc0f1811f0bd6174c060800500121b5c2b9808a814b08b4114822f0e3a096c05283e907c21eb43da833906661edc3d784a70f7a02e62ac8596814b0c94116822504521ea4117871d01aa16840988265042202942f485e7179e184c07f83a1075a026405c87b2814b0c942d08131014a2f3c32980c987521eaa052c7a9046a035408f8211014900463d480d50b4204c410887b1074a194c2048bcf039203fc04c8011013502e62e886fc813f1edc24784c480eb139c29a405381aa04943a040118f5208d406a812f04ca0844133811f0242014406580c902161744205839d0f721ecc3d585a101721e9c02986d70022021c3be802903c210fc08085df05921a6412c8527033a13dc27e879d049e1ef2029c5a10f5208d406a812f0422014c197879d0ca62f3c08080750c2a07840a3877c813b0cac3298bcf020200a401680870dad026e04d86fd013a1ec204dc09f01361c02025c1f30772033200dc01b009a08ac02542bb85ee0aec58a817b14590bde57d8a2502f22b8a15dc17502e6290a060c0b301810abe26a83c1173509b6230817b05ca12e41364275812e2b02137c36901c509564f98091140508664fe82a913fd07c615782b1164107761b280fe83b70d645a941c183ba086427085288267136454240f982e628ea05dca4103fa2872044c08902f605cc55c4089943e05d450d407d87de0c9c15d403f807e018c032873e807f1d1c030879e801b0e74205813306fa003404d809d0f6a1ea43d887ab0f6e0fb406e83b50b46102432a87b90bca303c34c862d03c610e408080db005207040608389056900361ce840b03e200fc002800d0fc60bdc2d18089011600a433683f907ea1d2403187da801b00141ce840b02660fb4006865d081200a42f2808b0d5203e436c400d800a102c05d85a30f8a1f9c3e580dd076a003400480ad0efe1b8c48b841f0d2900fe1ce8133007e0fb403e84090b4609543e280dd0b6901f62f28c0f0d52030c0ed87a8807f0e7409987c30f6a1f243f181db0b4616d406180d101aa1754607803f0b6e075409287db00a2018c37081a500f907c61ce81330b42078c13780c30bae174c34e865507da1f243f1843901b60e140f8426f8b4214641be839d081600140e080290cda19741fc83f50e920bdc3ed8063011107060998005011609bc13a82f707c20fb417e85a10ca62f3c0e0809b0f56002436b41c1838202cc07f80d1024e00fa17ec7cd00121b9217bc7c900121b8213ac2750f960cc436d427580120cb4371426f8f8e002436f426986d209860bb80e282b7055c0ad80b0849b28240de89f284370a045ec420d8b7213542b7420b8b7625442e1845b1635082621583de800f001c23d41c7800e0dc209ec007072d04ee00381c68273001c1264137800e150a08cc0070435041e00383188207001c08c40f1800e0d3201cc007007103a6003810281cf001c07440e3800e039a058c00701c501ae20d827480930e4c152400780920bf400386c11231010622b8606806330fc23c402f85e611b424b402b8c76048a003c00701e2041a003c0070926249a003c02b0826001c180898d0082006c09d813901560d5c09e820b17d20b5c493828d0c3a024c31c88fb12760c4408b402b8272104c0038301131a04f41058be90d59001e4c6800700560834003802b05a60bda015c02b027a04e4035804f11bd00ae493806b005e00c4058802a80630b844c8402f805e0822015c13902761bcc09e813b0dfe00ac364402f827a))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c1b382e908e611d426b84cf077e15f43da82c30ab218ec25087bc80cf08a4116825b07f60fd41f783fd0f7a1ecc3da87410ab212bc11d85950f721e9c27b81d701b50196108822f045a08a438e80090f620f94112800d00c2096c3d4806300a603fc2f0863f0bbe19240278011066a0ce43d787ad07f60fbc01682850f7a1ed417683670ab211cc0ef406384b608441178229045a08943d4800d00120184027871d00a2018c01f87ae80c70ccc19a87ad0f6e00b409f85ec809f1c7400887b107ca0c94098804f0f6e168c032404f80e21c743d883e5064a0ce43d587ad009e0a14016866d05262392030c2650e3a102c00cc0990196026a008c7b107461eaa004c00d045e08b4114871d026208943d48265042200443db833d06721eac36b87ad0012101c1d4839f07561ee43d986fd09ce043c03d8a550f4e1df404c82310346074c27c4009845e08b4114871d001a00443db83390f5a0fa419a87af067a1b5c19281310422096c00480990bda17842f285b70032102401fc3fb07de018c3de4019845e08b4114871d001a00443db83390f5a0cf436b802d0f560c942d082570f7201fc273807b00161df2004c22f045a08a438e800d00221edc19c87ad07d20cf436b802d066a1ebc3d5840b064a08943d482650422096c00480190c8600fc3198283056605f414b87b50f660d3c1ee403f84b60844114822d044a1ea4117871d001a0c9400887b7067a1b5c19c87ad005a0fa4132840b0f56002400c83350f5e04c4206837709ce1ee42d0840903aa0fbc3d9834f0f6900662f28c41020201e40288052802300342058325045e08b4114871d026208943d482650b4600443da83e100320cec19986d70f561ebc1f7803f0f6607541cf82970bca1954354862d0132002415982b5050610e420684e70f7100260028009019e1bf201fc22d045200443da800d00320ccc3d783ef0f5608943d4822f0e3a03741f085a308160c94098825b00ce1aa404c80610f720ea4309864d094e1ef42cb853b0aee00fc1e44061845a08a4006801906661ebc12d84af00c1019e116822900221ed4006801906661ebc1f787ab045e1c741f085a308160c9409882250f52099412d85db179e1ac432983a90f7201d425784f700ce1ef200cc22d044a08a43d4822f0e3a00443da80dd07c20034192821104b61eb400c83ef07e61ebc3a083370dae1eac01681a502020a1c2f080510b6e1c3403f80090df9006611682290f5a08943d4822f0e3a00443da80dd07c2168c00683250262084412d80690f7202943a0808b00321b5c016809d02022f9c3d9401984b608a411682250f5208bc38e800d0b4600443da80190f7a037409883370f561ebc1d4807d0a76165a04ec5a3026200b40808287179e0144329825d075a1bf2045c3e102621aec04c86a9179e194c1d686fd0e1a1e940014069845a08a43d680190f7a08943d4822f0e3a00443da83e10b460034192813104b6139c25787b300d202643548bcf0ca60e7c3d5406988160d541bc4019845a089411487a9045e1c7400887b501ba0f84006840b04ca08dc2a683f100321ee4273807509ee164435a8bcf0c9e1aa41e48099007f0cfc1bc4019845a089411487a9045e1c742d1800d04ca096c1f8854d046e022c2c884f709fe07443d34011801a102c117822d04521c7400887b9003215e42bb85590f7a01a43d683e9007e1ecc1a7828f06e9022e1f4832502621adc064865a80d30ccc0454019845a08a4006801906661ebc12d859700c3129c3de4019845a08a4008822f0e3a096c3d683e9003201841a783d50b2e1ef4116822900d20b34045c4a70f5d01a611682290d761082030c57b045a08a43dc825b0f66030401fc3a10b460034192822f045a08a438e8131044a1ea411b81e108721eaa00cc22d045200443dc84b7001a099c12d857d003216543de849b08da0f541a787b307ee02943a084a709521ebc3ce80690335006625b867308da165c1ea834f0a21004625b800d081608a411686bb04ca096c27380750a7200442be8019093611b42cb83d50f7a0d3c28b84a90f3a051c227401989161082008c22d04521aec2ad8420801b08a4116822f0e3a00341f287b100221ee41da80e2802308b4112822900221ef4117871d001a0f943d8813b07d21eb420284010422099c12d80b30e82038c1db86fd013e1eac3d984fd0f5208dc21c80bf034a067c36b879d00c2066a008c22d045208bc38e800d07c21ed412d80b8801b038c116822900221ef43d5812f0f6e0cb4117871d044a0844133825b00320ec41dc87b30dfa02e40064019845a08a401f87b1073a00443de80190f5604bc3db832d024208bc38e813104b61ee421c808b0c26193404e87b30b2e08bc11682290e3a08943d4853b0ab21ed406e8340813b08bc11682290e3a0ecc04d80ad1505022e116822900221ef4117822504b6165c2cc85590f6a0fb41f783f30f661ebc3a08391063a0c84093802301e9018e05c87b4807f08b411480110f7a096c05c8114802308b4114812f0f6e1eac0718011076a1ee421c81c88023038c1ce8019045a08a43d5812f0f6e0cb4090822f0e3a08943d4821104b6022c3dc843900c615e400883f70f660ecc04d80ad0b162a32008c4730262099c12d865b002204d434486d70c62129c3ce803f0335022e1ce81310762) (ReplayFast.packedGroup 6 0x6e40b680b10af613bc224849e8603197c07142f785ee2acc5618abd1582086c55a8ac7157e0b7c17ec30b022e0bee31d816885f314fc56342f795662af42e78ac105e32ad429e8ac685df072c0b242ed88560ba618585ae853b0db414e8bca85b7189c1ab863918b50b36025826f84de0a42164c5b109790b0e1858030858307b415aca730567023454842af95920a2e2668acc83af0d1414541a982ea06a2098c2df0262187c31d8b7b05120684361835d06be0ca41f78a2883530b7c22d81a906ae075c609856703720c0a156c28108420dbc2ee855b0c31047e227844b023e307a14ec351052f0eec1be80ca850f06c4547428588ca116c56d42738cc618940d88a9284d3132c2688adc849f093c1524265949a2df450e413188b604c2130c1490296063c0e5805518320592054c2650151097e0a58421029e115422941d58856075212ec4db088d093e12782a284b309fc3144069884e0aa403442578776147a128c30b0879093e1c6810684972ad4124c093153909165658093155d03e60ba80f884870e0454e423781262a9211ac095152108ce236849c846311b40178669093508be18b80e2845b1acc261422b960a2afc0fe8b3c84530e3407a4227844e29140b98afe844f05e41028a26844b102c1bc829081eb03d4147411988da009408c82d084470dac00041c98c7a072210fc42b04120c4c638421d882212dc5f04219941a1164503421181262a9a101c2e7040508160bd8175145d080e16d828883e72a9c0498ac283e3280c077c09513e903b60778a1101da293a0f7cb25012e2af20f1c1730bee2f6a00dc0810035027e0b982e1006a027a0d4c4f30876186201ac6030bfa16fc30f8ba7006a0a240058140830711a40c1866b039602d42e481a90299078626884650cd5062e0a8818a83bf28640498a1c83bb1334233866083af116c5bd82df17c90756189889b02dd040e012810283a70aac45241d19722027a0e7c2e10a4210520e4c6210491071e26885a6837f09fc61741bb862206545e141b382f206320d8c30b0a890026004857e80b3161c02c41ab899e13545b041a989f60a8a0d3c1750215068e188810a833f14ac12585a4817702ec51540c1832e04d4060417782ee0a8a0cec1510285063622e84828307132c13940cb88c2032a0bec1f1043102ae10f80aa825f117c097416f88c61dea0b4c45d094905962688584828f14ac276822909e504fe0938240826305d42fa8603028205140b4816503b206740dd82330c1104b60498aaa824b024c52440ef826205cc0ba8a1481db05cc0bd8a5c802f005c009408788c20c6a042c39101c5005e07183b3010e02140d9801681d72ce42f18ae681cf023c54440ab825a0fac0ee404b85f20a3a023c2f101c500065ec84f5027e089c2ba84ed04fe0a0400080470096097c111404b83de02c412283d701d9011e23583d70ac500e60d884c6800315d427684f503de04fc113846b024a125c01c80ab04f609fc025800104be09141288183008e03ba055c27b04fe11ac2ba855f0406012e0788300807315d423584ed09ea07bc09f8227024a125c19d82fb0072157c07680eb17be0f140558015009500e6235849705f6102c0f7814701ce00e40a4414783de164c1608536824b11ac2ba81b101d202c42af8593024a102c2608536824b0494263413f8c8a11ac2ba8499067213b409f80e30a5a0e5209fc46b0c8a15d424c833909da13d40f781470abe08840df816f024a04fa0b7c0eb01c60ee4055413f867204fa0a3c46b0c8a15d424c833909da038c298852d0c1a131a09fc4c704be081209ec31310a504ee22b82ac826b073c0e680b08263283c0bc8a58825f13442a841278b620612090c10517d1047e22583b5052104562ba84988223025450c410f942e023450c410b832a06143418546820305ec54d40ff82ea1aba07ac2ef01c503b6235855c81cb10b429240dd8552039206dc0230205035620c8c24819f0824215831310c9032e18588f3031903261cc82a4809f0f3c02740c388ca0aba060c62f035202c2034c45b00d100660af8018817f118412140b988c20872059c33301c502be152805f85220a8c1d7826080770e4c15082690521007e00f81028033052413d828f002a0cec001805f00760062056c4cb02a501fe03f82a2814b0d441c780e2814310ac0c28313015d027e0b986ae813b0c4423082e1057d026e0d9808281330b84185819281170b845fa407f851e0a4419981c680fb0b9c2d6407b879a2f2a03cc35506a20eec1ab855480eb0c342d7406985be05ba033c2d705a50196302861f053602841444063832a2dba030c36d188d014e15480530ee901761b78c4680a7308414e404f86aa04f41a9403f897e2dd2016c25b04ce066a00cc1ab010d004620d8419172500361b78350801308b4114822f04ca1c74006840b001200641168229001a00b436b87ab00121ec419d87ad050a0cf43db85a3066e096c10882250f5208bc38e801107ca0c94098803f081219542f2864901fe1aa41b180d101aa014c3da833f0e8201741eb83d90ab60b4201fc22d0452003401686d7066e1ebc12d803e805b08a411687ab04b608441178229045a08943d4800d00120184027871d00221ec41f2832500c6014c07f85df0bc21a64324863f00ca1edc03387af06661eb4016828505da)) (q (ReplayFast.packedGroup 6 0x97c53940ad815a03f212bcaa101262af211ac093159903f602482b900a2024c0928ab1155e119426883c701f904be556808d150d02b62308049025e0d8c1af84d1042e08cc6268235011a02b45564235989a02b45434233866229ea10bc42512da0b840accaf7021d04be03f8049025e020c2ee83bb02b22cb42688b2e82b309f46008461042e13445798159147d085e13e8c0108c22bd4520815983d618f40f1859e825f01240978a5f165a2cbc0568159165504be13e8c0108c201240978a3f03130b84211896c825f109413e8c01009225b433282e1179229040568a3d001a0dbc0c485dd0ace0eec09741a585c225b20acc2570bb904c61788b2c8203173c53440ad8a3630d410b4083810613342658b6281072d7c2688b6080872d742668b58801f10cc21a800e807710bc02a80430076020c54b403b80762a82041c043010614f454e40438106012410d8131057200ec046809300a204040218af314ee2b84056805d15e104065818b2d14f602b402e8b2a808714f40e48a7914b627ec2e08043020228aa041c049043604c401d81a515560ae4046809300a22c340ac8b29140e2a140218083060902d61e1805d01c602d432f41a584362bba07fc1750bea180c0a08b9101fd00fe0d2803e841b10ac106423185e608c205ac0b50a65072e04782b282cb025c11a409f85e608ca02ac09f00a903f607e8aae80ab296c58982a500920c440b2814d031e0154588416586fa072c0b28b1081fb10a41888b9a80db0f1c0fe806c816b14d462e815d0295027e04f8a51152e2bd40248af3062206545bc86810cfa171c349805b016a02dc07e409f8572027c02881250622065404984e31561027e0248469013e2bdc1a68a3916aa2d5c533817308521ae43418184813f0a0404f834f00fe0d921a7c311032a0d3c02a8aaf00fe0d821a7cab100fe0d7204fc3671802027c52f8b2d069e2cba04fc469013e29bc50980e514d90da60f185a6813f0c440ca809f1482015451f436793e228341a78a0a86cb29240468a4686c72abc1b0c08d15110d7e558835d811a2a2a1a7c3110d7d0d360ac865118c2098a0e7c1cf18860742182c2b9060a061c51d8bff14d1045e5cb8116868f23b402843418ae20cf6476833b8126014219ccb7d14310cd65be8a3283af186c0eb866286670f9c5994331811a2a82197ca7d011a2a8a0e7c469039d0cb616b83008657239c592432980420414281432785162c22192c2a106432a040468aa6863b198c5cd8625068e0a7a18dc1ed04bd0c661088050862f025c028420f96fa28d2021c105003a0f44021820f0d190c5653c808d153904562358645022a0b5c25b8718860f02545544303811a29fa180cb8b022d08760b682d70d46087217cc4b708210bde5da80fe85eb2cfc148c09515490a3e1be8c4f05d502ee155830b08c202ea08fc63b017d00ee01d829106d60da408f80e306720a3a178c4cb165501e65c9837d00f10b7617083a685b7189c300818485b3134c2678b5e8587116c62542c181262a5a15ac45d0cd50a86048809514e10a5e13f80028517025454e406585560192143c09313e90a1604b821084e70d5c1a9426988ae19aa132c45d0c1d097e047809314e103d61e6835506a60ebc07a425d81262a8a106c461058507fe23482e883c32a6414b80fa8383177414b800c83730aac05d4051846a2b0c1608050835310ac1c3419d8c7a07aa0cbc1970cad04c60af8263054619ec22740e583c6071a028c2351586014455e40dd899a039205dc8c105b60a6a029c42b0861014605d805300a20a2c56482b507b61772028cac101ba0c545668051149a0396186842b05ea04f2028c051050210ac185843d04c902ee0298abd0176037410d8ac515822b1c16f819306162b0206ec049157d02ee5598ac105022f6429d8ac7156a06a44a1893f02622b22029cac315962af405d8053033a15840728ac1062a107430280dd15890676560805301762b14212824f0ac20c54331867903722ad2029c0531595058e0a885f50cde09740ce4053843602ec5608ab3157a0bc456382df158a2a4455f838900a5037655f80dd15210396216850c81772b0417b80bb01ca2b5c1068ad908ca2b3c216827281cb2af405d82f715662b2c560831502c62b340728abf085a07842fb85b10a262b1a0b8c5f70b62144a072c4d1156e10b407286630c0a19e40ff4163958205c4239831504be134421784290b12071c33186670bee1a3c3528269031e05340a481cb029e0594282814302820e840b1806d0aa60ef40e0426980aa0c2c55f425f956e0394302828683ff10b41858b79092a063c13189f682e30c54569842d152a0e240d886250196023433183bb14ea177413440bb958602ec565410782be114205dcabd05ee02ec5608561050a10a417c841c81772acc17b8ac1020e02ec18a82690852107461e82dd186a05c205dc31504d210a43358ab503c6198c33c827d039605340c78b6f01762df40dc417184d20c5421481650cc61074335850715ba25544ab8abb0d1e16c428e8509187a163c2c682d90cb6184c305864d07922e6c2568b6f0d5e05c40ff4107958205642b083150852198c33c8ab5020e06e62148acd0d722932083c41d187a0b5c1e181b90396097c08382a084bf0df42838519060106e613e814b029a097c604815d0332) (q (ReplayFast.packedGroup 6 0x3a459240b18c5e11ac0cb8109016203c42bc849c82430f9c090813788c2032c09541218c8e0a42074c2fb0341032e1a4834b0195031e0298b2c813f11ac355855f029a06642cc40398aea11ac0cb8039029a052c0cc815d01d210da01cc57503ca03a4355402f813e00e401740c5812a07aa054c463160502060ba82c90569008601080810c8e0c62040c02102c901be0318a36804300845f681cf064a008445d82170b9a02a43538b0916662cfc5928aeb04520204194812105ae09c406380c5026e19fc1ab828d0602187c184816900de03c45a64229964a28dc0e8822185c21392054c1cf042e1734192802111762ccc59f8a03164a2bac15580a9043b2c9451b81d10c4209e210bc021052d07a612c8b4c839f00845f68325004222ec0f4800304fe073c040812102da0ca416b827f13b2025410b4137826e113210bc0a3153a2ac455283c10881073e47389d9033b02545588a19154a073c10883c10339084654e81e3143107a619281e9180209fc054c3d5015107a61f3809d03d210ac082866b02230a2c0f18110840f10ac128410588be118c58940a9820a1a3411f8207044202a2060c0c10291080631781970212051c05841eb93ea2864554842303d506f60de811282d710ac0b5866283d705442f741e989aa077604a8ab083a328dc0f18b08839f117c2318a9e83772d4c2668b4e8367057c16541a5969612cc592418b811a2a020c1c3b50a2105be302849482b70dfc09e412b861603fe215831c81ef00341be8200813b2b8407f80f706160ae4231842b02020a040958a51032a2b9454b809300a2300451082e1013a2e4c31b80b70a91038607080df037503fe08088ed01fd02ee21580ba81ef2ba4080815b01fe10ac01283cf14a20c4c0ca835506fa075414f81f50c4e03dc2e288a082b7008c08082810005019e033828882af0aac10f413f987e1252095c12b02020a740c1412b82562ba209cc6010c7202fa095c6b315c22bbc0c1812b085605e40948139091a07b4575413988c619ac2d881850c8e2942098c1dd0ad216a2095c03d144104361e780fa820f0c4c208410193b22baa07fc2c11565011e2368023045e011c16840e582b603fa05fc0bf06220654086816e815712dc227403782e6078c0b482e70c4219dc2df8485006e0a341ad80aa8037006c00982f481c7041c09c40c381222a2a00dc0af01ca01440c5801a80c70b8423481ce803704c413e80e500a2300400d8063020e239c06180e302562944248853d020104ae4ec80f385c20742071c469099206cc2118aec818709f45108a13034a0c4429e80c314762f645204063827203cc095813f0366134c0718062827f03cc2348a21142628fc51c83110a7a134c0618157027e1fcc332821d148104ae234801315ca28c40958176834b108c51c415788c2069451d41318516006e0098b2501ca004c561827d0036300451b401b80262bac17081e914ca055c5a5842308c225b4584801b026107a6170801315d62c240e8c17301b1005e0098017054903266008050802f0324205801683670b8460587f2834705cc09f4107854a19442878106831700845f641778cd617bc2d881d0802f0ecc00b415b8c761a1a0acc4b90365038e009827d17b22532031c06315e5006e27880130d4e14f43178b4d01c6150409b801a82af057c4dd82b68263004c098894c8273004c32c413180262bac00985cf169a14f4584412d85b215aa095c4a3164903ce214842316a9039604b80130421038e09a815b029502e60478050816b11a42338b4881670eec0f54013849e004a051c461004d018e29e8b5a8093132c587403b89a22d22013c4630b95004e0098063004e00ec57440278026018c013803b00922d1a013c013004e018e11482a480bf132c5a240278172004c01d80271692117c2688429007622f4130814f160e17bc51a40278026017c5e3401f980228d2009c01f0026009c57a8a510c2e01241e58af315c21344214868b00c5009e02483cb037e009c5588a9d00bb117c55780e51431009e11a845f004e024c2b28acb06d22872013c0931569007e079801300762ba4024803b146a2d245a38b0708be0392009c57104fa000c1528049003e00ec0138aa500760c0c62383570076017400980b515d22c8c5008b41168e062c5a24013871a038c151833703d2004c00a80b302ae028a00fc01f01e72bdc05cc051007608da051cc4707a203a405180f2816704ac11d825b027102b658784cd162501560ca80b8807700ec02a80ad039603f405682a5071a0ae405982570b9e04b402885b3012617dc2d88a970a260922059cc4501660a8a096c12d158d02b613e8049015a04c41b1831502ee132c0ac823312c6313445e8b5914d6043c0bc81a282b3311c1ab815900d6085c04683111491085e1888a46830729dc0468a9682ef0c5423482a5071a060c119817701c50626542808d1555060e024821706c504c6623835704fa01240308c0100ba060c09882b3099629b40c48a3e856729ac51e8189862201aa0c1c05d00c209f402480ad054a0df40c48aa114be2cb45958b03084a060a0c4c27d1802012405682b3162228fc2348188856709f460084250586097c23081a484bf173c51d40ad9552299c046809315062b140308c4718022c9c1ab8b0b14720b84188830080ab00ec056805481fb) (ReplayFast.packedGroup 6 0x7e231827d0a7603c45a18b23012e09d401b801e81730b9c063406381b20ae4059801304fa039c05c8b2500c628dc07bcaa718020cea073c0d90166039c078c27d012a05945508c010a7a018c12f40e781b202e615c80b881b3004c06c8b3f154e024c561802517d903960d1830681b315c414840d7965205d40c240d188d60c440ca811502da061406c85ff05ae19e417c8610818f06540ac40c18026040205dc173006a061205cc01300fe0a8c112831e81672c14052c013064d027e009827681072d045a18b23140212e40a8844480d705940f9405f88d2027a011c0210046036c05c805f00420d04011405f8042017c011809d05020ce4185802901ca01ac4b18aaa80bf008401180db067a2a92023ca3508da28ea011c0470042008c1408b7d1455008e011805f008e008418a846116262c0c0e08207099a2c3a011c04700420a04011800280bf011c010804983da0c52011c023160d011e04e8049008e008414080a516fa020c02f88ed03bd027e04f81e306ae18f4059835280bf11a4215830b0382053402f8b2a814b00841408b7d014902360468233017627ca05ecaa1017627d2052c10f08d20c2c0a68232810711a418580f680d711a4550806b143101260238021053a0084023809d16ee0124036c42b03c202341af8a8700bf13340ff40499562286421581ed14e2017c0f08aac808f020c11b809d004200ac05280930c5e011c06880d7020a0a045588aab154207f40ba8169085612c4024861f099a099c0368aad06ae080455484c309720aa440d40a5804622ea041c0210c8e0d1a036c28d05ce0ce202fc4cd037901266048bb3039a053c0604047808e165c205838f03060292015c02b0042004c59d8b0515ce01b402f808309962ce405e804900262c840b881c8817b017c010801300562c142348ae700da0ae45bb8a3306d603ec11181ed188e0eec59b8a7d09d60142041c05f0042004c0158b05167601b40a9804984362cda015c02105022df40418a2b00be00ac5888049189a2c0c1708ae108360ae44768051024618f4049821081070084041802b00da017c15c809d11da014420d828116fa02f406380e7043628ea073c41b017a0a045be80c70616086c0a68b28818f295c0ba80050616048c3e882150c6a07e40fb818f03222e9c33882630282051409d8bcd03b226642fc40bd91da313412284cb03da04ba041c0bd13f6008402f808301762c0a05ec05f004201b404e80bd018e086c04c40c780420a0402f8b7d018e27bc05d8a30817b027402f802b00da0ae401080bd099603c4028829d01cd02f65bb80bd018e078410d8b58818f0b9417e40bd83c228f2015c05f004200ac15c80b991da0924028408380be008414e83148057017c015808302a6031a041c021050200ac02f806d16fa020a04cca0701762ca2041c469043628ec1038b288057008400980bd00be11a4036809d16ee020c0a9841d005628fa041c1e1043628ec089829d026501b6010801300da020c59e84d11675020e036805f0106008414080b916fa313409a84d116aa2cb404c8a3e826b2d5c5208099165d0486041812109a2282c05d81e1165904860f08120817301b42b6859f00be0ae40518021050202e45be8019061603dc2688a3f029a2cb207bca41029a2cba05cc02100da020c05c805f057211c407b812109a2282c05d8b2c8243283405d8b2e80db017c010801302422c1459e8b3b002601b44768abe8243017c01082b90146004c05e82e8822f118417640f78172004c54c836b07360ec4149848b09d902e6140842080bf017c05c821b004103c64768020817300843238ae9160e2d245a381c70b6202e451a8173014e23b456040b985022df202fc0210172191c26b8013022e04d45a3805f160e2d0c22b86650c020084140817516fa28d40b38b910bdd02f6214842b167502e605c8b450042004c59c802101b6020c00980bd08562d845ac8b5f161e09940a78aad02960e2417740bd813a2bf205cc0bd01e204845a18b47028602e45918b07083600840098b31050203dc5a082a902ea12e4101820e81ef05d4010828101ee28045be826302be28d40c782e7015702ac0c640f780262cc406a805102d2023c30280f714fd03561558bc7188e0df41ab80d4828702f40788b4300420a040098b3108562c1c22e82b516fa078c51a40b9804207b41b58a7f188e02e209ac42b0c81048605e80f10042004c08bc09d15f103c606d8020807700ec5a340bd8c8e1764010404d8a7a2cfa010c021058e09f40268aa701262fec02840b1817a061c37e404d80420b1c13e8bfb062d00e60ba8484804304843238021020200e45848b33167e03c4230842b0616258c592814d146e04d40ae817f169e045c16b80b1009a2d2c501817d02de058a08bc30b02460c0408b863509ba0aac5d3814318ca280a0bfc0010c8a0d5c196415d861610ac1c387f30c0a0b5c24a804d140505360f182e10d8d04d60b6817f030204d4604409f83c60b72035c1e3044100ae172802a807304840808647004205345848b33167e1184185815d025a00042ba8357032e2c940358301146e0b5c322816d0302066401c8c0917aa027a0ccc00106ae0c2c2218b4a832f258c010415d967e10ac2308b51083a18140d88aa6829b0484080864701e32c245998b3f169a0c2c0728a3716ee)))) (q (q (ReplayFast.packedGroup 6 0x18c026c1c1046501264fe806905be014c502801106fa2f1c0cf81208017010c23080490132018c0058b02809327f45048a0705be014c00884cd06fa2f1c506404388c20c3404d8043011e2d32021c30d00c600ee0478b24802f0024001800d052a005c0248043009a019420c806d16460b1401d82ab00ee2304337835700fe020a036c3cf06aa0df417f86230c4e2e1c3008033010d0196057804d9402281c1e7842b06260d544fd837d02ea0b6c14f40438086019408180d51645012600b800900060214024806d00de0c4c026409f967e13545a4404d8556106424a8625009a106420d81d680df2cbc26a8b2480db0c4c04f8049852a281c024806d0412087c21583130c0a05f40378a04810b010c042800280cb010c14a8037013d010e2b88a00802f0024006800300ca005c0528043015f0c4c04fc42b013d02965048a01140e28341e784cd1856033a00bc017006306ac0dd4017814a005c59281571699005e18980a5002e10ac20e80310c0a12545504017882e1154105802508be2cbc00b8b5c814b280c10c806d08560c4c01889f480cb01940818a0116462d0c15580d5043d019614a803700ca0134215809f099e2d640058b0e813f079c20e86650c0a180424a808781ae2c0a032c9fd1412280c5008a0706b2133c169842b08ae11da004c00300ca00240f0800300ca00240438aa70252062a04dca03011f032c048406580123134032825905e90196004800302520192036ca0309aa2832032c255054201365a6800b161101264a68a03141a056c505403786120b541624009806e07b400180370012012402680ad06be13340368aac809b00240018117006d01260048037001a000c10d8bc706fa018408b84190d0a189c18a81c50311002600680370006013400486b3168a2d242668b07052a0b1409e81a9032a171c02d80b715490026006803700060134004804d0092010e021800b01590126026804910a211c41e7806506a900265048a01141a07b401e86b3008a09340c389ef140e05ec004404d82062804583821b00162d0a01bc037009a023c5a984650376000c215869a809b09ec5ec804c8123118407f404d811e280c5a6804d1611023e0018037010f032c230830d01fd00de01b86b305e900de01b8003010e023c0058b4d16ba010c048408f811e2c22048c13d07022aaa047c0370356000c58982430279021e5048a03140e133c067838113e900de0018037010b02140058571168502162b88b06806f28245018a01140e133c00f89fb0b6200dc0c2407f8a5613b40a3858280ef0aac302861f051e0a62039c42b01a100e622e803880df14ac14f837d0b5501961be842b062621940d44057885630fc00d404f88da013a019c3cf04e60baa004c0090ad21eea00fc42b04d10036001824b001a29344fc805100160964563400d824a007c1258003050a024c18d89f5011e10ac189805906fa00341a8847d14f5007e092801f0006015c019828480c70c341558bf680bb2d1459f81d31645015e00f824b00060a14047805906fa0d441aa836d077629fc0708054809b002c001401f824a000c1258285009a0a1c02b827f00b20df4135862908562ca4021801e80b30654189842b03aa0a7c06f8bd280af000c125800b050d013618d8284801705d40c280a1006a17f4005869e806f05d43598a06806b0c4c0ca8059030900ce04980bd1549007e15583130036230431283570cc6046c082401b88560c4c24a401780ca0822007c6a10199000e007800315cd003e00981010007003c00d80c7001e2c1451981730066006c53080031662005c079801e8007003c00d8281000600940314033801e0cba00fc3bb17962c8200dc00f0665005e59882c5032a021a007c09f002609f4007801b01ee003c00b801b801e0294009801f003606740378b3e8037003c052801f0026006c592807f0641006e00d80b5012a024455084d500fe0a8c53f8a1706120f040b981770426094a00dc077165d003e00780a50026007c071801b140606fc009819516a6041451b80af02e601cc0b38b2503a217fc3018035038e2ef42df82d705ce2d4402b8033169a13c406981191585006e052801f001e038c0ee801b037e03bc04a805d09e228640b280bb05ae0b9c08c8aaa803702bc473400f802609f400781bf01ee003c0df801784fa0212007c0a5009a119c009801f001e0a0c00b801b033a2d2c59f821d0562280a00bc01f014a01340078013002e2d2c51b80b903d1005e052804d09aa119c00b8a390222090200bc4d501c9003e2338013002e006c01b8b4b167e28dc501815102e601cc20a8bb3001e17d42a7811e806f025450c846709aa02cc04a801b00e62aa4007c17302a2306c2f785f10be616f4300800f02ce063c0a48161013606d40d786e2802f004c00b8b4b146e2c940d180371299005e23384d5002e2c9c0d18a30802f005c06240b3803603ba042c0970191005e01b8016809b007c026407780fe030a026c01303ba2d4a01bc077010a0a9200fc01f01822b9a00fc01f016629840268b21006e2cc41f38b3301e628cc063caf700c500de00f80371666040c031c25d157d013600f8a61016615c40268b3704360cca026cb3102ea0f9c59981ed058a065404382f7077603ec075403787ce007e03185cf09ae004c05980af0ae2007c5a6804d1649) (ReplayFast.packedGroup 6 0x36c0004011802e000c00080db020900361b782ad00fd002630f863b0011002e0098b0480130b8462981c2800f008c000400580560002001c0210003000c04e800b0002001452f801114c6296c02f8026800b09dc000c00d000600040048005000e0f2c10d8295057a006c0518af7050211cc2158421002a0aa45a08a3900be2c2a00ac29b118218ac1ab835106a60df41dd84e9008e078c583400d8006002c0048005000e0f2c10d80251645001e00280090002000c003800d00a2086c00a801b82be19441318247033606b42274015802e024c14a82bd085600545858b4116ae06542714015855223041ab835106a60df41dd802e801b096400440078016095a002c00908e6000c0058001000a0a5400d8033057a0c8c006803500622cfc00f8b09003a30040ca86bd005a00dc01d8627059e2d2c0af86510212001c00a403b8b8a04e201bc94d00e604b2006c003052a00cc15e800b0002003401b8b3f08c20b8c5a5815f04c6063c22784b702d500de14a82bd012a0244552400d80060a5415e800d164900d659180cb164900ce1e5801b8066002423980030016000400281bf03de007c04b8ab50036287200fcb09146e006e0b9801e8013002c00080030012006c5948b0d006a2d0c0798a3b15ee014402c80e106fa0e0c02a4035961a00140df80f9003f10ac0c28035014217fc2fe82a90cf22e9c08381450282076401f401b807601040058009067e00040028003052a0af401b803d0086002400d8af70076007a00dc00300020024005803b00820a5415e8037007a0cfc0028043003500f658382df085601e201bcb0302ea00da01dc00b0012000c00081bf067e00140f3803b003600f4021c17508320c4c0ca81a7030a02842ff85fd054e18945de8679174e0a7c02d8107096a05140a080b707f212ec28081d9071605542fd864a807b06fc515831305ce064c5858571015a06cc2cf401b807a05d400d403d945610ac0678c5500f900ee5818175062600de0d38035164e01c40af8014803f000c0288093008210ac03a8aa48037049c00f400980160004001801b001200dc5928b4d16122cfc18680e8806f000c000800b00360024018c419083602541a58349005f13a45524009805e2c945a68b0902ea06fc51b82e70012057c131818f015500be26a80950ae22ac200dc00b0002000c017801b164a2d345848b3f02ea0c340fd82130341006e0178041012a006a017c02f164a2d342448b09037e28dc17381a502be098c0c784ab023900be13f8c2902c9006e0958aa4801b0244591400b84f60034005801b005e29946268bd90b3500be5ec849080370004006823914ca006c534801914ce000c14a81b7057a0c8c25c837315ee03b40c387dc80370034008c3cb06e5002e00680010032006c53280110096000c14a800b14c6299c21382bd08c2145431d812500a22bdc6268a1314b6044c15f830f05ae311200dc00d04710046006801114ca29a400180010032299c21382950412007c22b84b9068618ec2d886710036298c15e8687004f284c57b837280370f2c5268a5b02ea0204053848103ea29bc2b3846f079a158a008c00d000600441e58a63041a2922008c23d001b0034008804b04de09ec00d8bd90061006e09483248023006c00680010032000c14a83cb057a009c017827b17d62f1c1be86910021009e13d8c010796006400480cb005d006e00d86b300a20a140f68026803700dc00d800300a2024c013829d154900de00d8033850a014200dc003001a006c626802706da01ec1a882af015a0df402c4027839603f200dc003000200640df816500132d2c5a68b0900120c4c085400d8036000400686b3000600642158017117a1a6c5a08b07034628d2006c0010032000c013800d00820a5421582bd00ea00ba006c019052a0af4006802f96822d0c0d38b06804f0f2c00dc06b00360c6c028401b80d6000400c80030036012c005401b8856079c3328601037e006c04481851569006e12480f90309005e2308463160d0036186842b08c2199418e8b4d038a2c22005c0f5189a00bc2c0823104ce08b2004c205044e2c72000c00b0572000c00089f1052a0af42158461001200340dc8a5e801b0034004800b0002000c00b81e10b36045a00bc06106c9002e0008a63001a000c00089f1085600241e7800b14a6297c019861b0c4a31441aa400b820604340f6803d14d6166c5238a13037a296a004c2770003000c000830d0016002400b801b004e118421581b8804f086c012c04d165e11842158b2b099a01d200dc003001a00240058001002e0c3400d82ab08c2022c215846105560c3424a88c1027e189c1a285c50c0218e451b801d017e2c2200dc30d0075005e2308137140627d404681c10436282406e8a0c80030034000800b0012000c14a8025006e0aac00b82c50856006c46086270c0a0d5c3518c47004e2d2420e8351160e0df40ca81d50a9612d201bc017164500960068a01002f0094027400180160024006800303e200dc19582ab002e000412c809f00ad00062158000802f005c0188056802f10ac00b40378006105c22a80a90556010c000802704fe1082000c295000200dc1ab88c080870aac20b8017082e0c4c22f88c103b62d8200bc2ab052a00dc24a8623170e019c02e400b80060034004801708c2010c00580990092)) (q (ReplayFast.packedGroup 3 0x3c4ff804501d629f415d80b08013004c0038b050046001c0098b370026001c0048b350026313459c84b90846008c5738001004a0aec5198011167a036c59882e504da2e440ac4009800e004c140800900520cd40004009800e002400f80270046004c59b8b21146602e459a4009804e001c0118013166e2c845198b3502f20b9c00b813b06ae19d433b8353001216c459884df01b60f3c1154027800e002a012cb770001008e000828116fa001c0098b0515ce0b34590802104b22cc2010c01300be28ca006c00d065d007e0098a60803b2a9c0098aa280230044098401b8022078a00bc011097205e4173850a802b) (q (ReplayFast.packedGroup 1 0x4c011800c8003004c59c828115ce00045be802300262cdc519802100360b9c5988677007200542b48b3c801f0cfc00e80230026313400c81ed004a) (ReplayFast.packedGroup 0 0xc00380050012002c0068013000204240078b20801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20344 : (runProg 6 (evenMask 217) (s20344,get4 s20344 0) p20344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h67 h75 h82 h83 h85 h89 h100 h110 h111 h114 h115 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s20344 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z5563,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1502,(R (R Z6831 u25 25) u89 89),Z1502,Z1502⟩,(R u48 Z2456 48),Z3521⟩,⟨⟨Z380,Z5831,Z380,Z380⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7241 u25 25) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2756 u50 50),Z3824⟩,⟨⟨Z695,(R Z6124 u85 85),Z695,Z695⟩,⟨(R Z1972 u110 110),(R Z7554 u82 82),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3011,Z4959⟩,⟨⟨Z1141,(R Z6468 u85 85),Z1141,Z1141⟩,Z2204,(R Z3207 u110 110),Z5368⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5720,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1546 96),(R (R (R Z6948 u25 25) u82 82) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),Z3641⟩,⟨⟨Z497,Z5865,Z497,Z497⟩,⟨(R (R Z1812 u100 100) u115 115),(R (R (R Z7343 u25 25) u75 75) u89 89),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,(R u55 Z2789 55),Z3868⟩,⟨⟨Z748,Z6232,Z748,Z748⟩,⟨(R (R Z2028 u111 111) u119 119),(R (R Z7688 u25 25) u89 89),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,Z3068,Z5101⟩,⟨⟨(R u32 Z1215 32),(R (R Z6524 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2248 48),(R u48 (R u32 Z3283 32) 48),Z5427⟩⟩,⟨⟨⟨Z283,Z5749,Z283,Z283⟩,⟨(R u96 Z1600 96),(R (R Z6991 u25 25) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2649 u50 50),Z3677⟩,⟨⟨Z590,Z6004,Z590,Z590⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7436 u25 25) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2878,Z4716⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6306 u25 25) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2084,(R (R Z7706 u25 25) u89 89),Z2084,Z2084⟩,Z3109,Z5209⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6592,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2312,Z3380,Z5455⟩⟩,⟨⟨⟨Z334,(R Z5788 u100 100),Z334,Z334⟩,⟨(R u96 Z1646 96),(R (R Z7119 u25 25) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u55 (R u49 Z2693 49) 55),Z3765⟩,⟨⟨(R u9 Z631 9),(R (R Z6060 u25 25) u89 89),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1931,(R (R (R (R Z7501 u25 25) u82 82) u85 85) u89 89),Z1931,Z1931⟩,Z2959,Z4808⟩,⟨⟨(R Z1041 u82 82),(R Z6364 u82 82),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2156,(R (R Z7731 u25 25) u89 89),Z2156,Z2156⟩,(R Z3154 u121 121),Z5280⟩,⟨⟨(R u32 Z1431 32),Z6672,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2352 48),Z3455,Z5487⟩⟩⟩,⟨⟨⟨⟨Z159,Z5581,Z159,Z159⟩,⟨(R Z1515 u89 89),(R (R Z6836 u25 25) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2471 48),Z3589⟩,⟨⟨Z404,Z5835,Z404,Z404⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7246 u25 25) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2764,Z3831⟩,⟨⟨(R Z721 u110 110),Z6140,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1977,(R (R (R Z7636 u25 25) u85 85) u89 89),Z1977,Z1977⟩,Z3025,Z5047⟩,⟨⟨(R Z1145 u85 85),(R Z6488 u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2209,(R u55 Z3222 55),(R Z5377 u100 100)⟩⟩,⟨⟨⟨Z247,Z5728,Z247,Z247⟩,⟨(R u96 Z1558 96),(R Z6953 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u55 (R u49 Z2586 49) 55),Z3649⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5870,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1821,(R (R (R Z7347 u25 25) u75 75) u89 89),Z1821,Z1821⟩,(R u55 Z2796 55),Z3874⟩,⟨⟨(R Z774 u111 111),(R (R (R Z6252 u25 25) u75 75) u89 89),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u48 Z2035 48),(R (R Z7692 u25 25) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3078,Z5158⟩,⟨⟨(R u96 Z1232 96),Z6536,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2259 48),(R u112 (R u96 Z3309 96) 112),Z5432⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z5765 u100 100),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1604 96),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2672,Z3710⟩,⟨⟨(R Z612 u75 75),Z6022,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1906,(R (R Z7441 u25 25) u89 89),Z1906,Z1906⟩,Z2892,Z4742⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z6318,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u9 Z2099 9),(R (R Z7711 u25 25) u89 89),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3117,Z5217⟩,⟨⟨(R Z1359 u82 82),Z6606,(R Z1359 u82 82),(R Z1359 u82 82)⟩,Z2318,Z3390,(R Z5468 u100 100)⟩⟩,⟨⟨⟨Z346,Z5803,Z346,Z346⟩,⟨(R u96 Z1650 96),(R (R Z7123 u25 25) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u49 Z2700 49),Z3773⟩,⟨⟨Z653,Z6068,Z653,Z653⟩,⟨Z1946,(R (R (R Z7514 u25 25) u82 82) u89 89),Z1946,Z1946⟩,Z2985,Z4854⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6380 u82 82),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2164,Z7811,Z2164,Z2164⟩,Z3163,Z5288⟩,⟨⟨(R u96 Z1445 96),Z6708,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2363 48),Z3462,Z5504⟩⟩⟩,⟨⟨⟨⟨Z184,Z5618,Z184,Z184⟩,⟨Z1519,(R Z6889 u85 85),Z1519,Z1519⟩,(R u112 Z2484 112),Z3616⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5849,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z7296 u25 25) u75 75) u89 89),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,Z2775,Z3854⟩,⟨⟨Z736,Z6160,Z736,Z736⟩,⟨(R u55 Z1993 55),(R (R (R Z7641 u25 25) u85 85) u89 89),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R (R Z3046 u115 115) u121 121),Z5058⟩,⟨⟨(R u55 Z1152 55),(R (R Z6502 u25 25) u89 89),(R u55 Z1152 55),(R u55 Z1152 55)⟩,Z2223,Z3234,Z5408⟩⟩,⟨⟨⟨Z267,Z5734,Z267,Z267⟩,⟨(R u32 Z1573 32),(R (R Z6982 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2633,Z3658⟩,⟨⟨(R u9 Z513 9),Z5914,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1834,(R (R (R Z7352 u25 25) u75 75) u89 89),Z1834,Z1834⟩,(R u55 Z2809 55),Z3880⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6272 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2050 48),(R (R Z7697 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3092,Z5183⟩,⟨⟨(R u96 Z1242 96),Z6560,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2274 112),Z3328,Z5436⟩⟩,⟨⟨⟨Z300,(R Z5778 u100 100),Z300,Z300⟩,⟨(R u96 Z1608 96),(R (R (R Z7084 u25 25) u82 82) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R (R Z2678 u100 100) u114 114) u115 115),Z3756⟩,⟨⟨Z618,Z6032,Z618,Z618⟩,⟨Z1920,Z7455,Z1920,Z1920⟩,(R u49 Z2904 49),Z4775⟩,⟨⟨Z1005,Z6340,Z1005,Z1005⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z7716 u25 25) u89 89),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3126,Z5230⟩,⟨⟨(R (R Z1409 u75 75) u89 89),Z6624,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,Z2340,Z3433,Z5473⟩⟩,⟨⟨⟨Z353,Z5811,Z353,Z353⟩,⟨(R u96 Z1654 96),(R (R (R Z7177 u25 25) u75 75) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2731 u85 85) u119 119),Z3810⟩,⟨⟨(R Z666 u73 73),Z6084,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1953,(R (R (R Z7519 u25 25) u82 82) u89 89),Z1953,Z1953⟩,(R Z2995 u121 121),Z4900⟩,⟨⟨Z1100,(R Z6396 u82 82),Z1100,Z1100⟩,Z2177,Z3182,Z5304⟩,⟨⟨(R u96 Z1457 96),(R (R Z6737 u25 25) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2404 48),Z3489,Z5540⟩⟩⟩,⟨⟨⟨⟨(R (R Z193 u66 66) u100 100),(R Z5712 u100 100),(R (R Z193 u66 66) u100 100),(R (R Z193 u66 66) u100 100)⟩,⟨(R u32 Z1532 32),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u49 Z2496 49),Z3632⟩,⟨⟨Z459,Z5858,Z459,Z459⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7310 u75 75) u82 82),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R Z2782 u114 114),Z3860⟩,⟨⟨Z740,(R (R Z6190 u25 25) u89 89),Z740,Z740⟩,⟨Z2010,(R Z7662 u85 85),Z2010,Z2010⟩,Z3052,Z5072⟩,⟨⟨(R u83 Z1191 83),(R (R Z6509 u25 25) u89 89),(R u83 Z1191 83),(R u83 Z1191 83)⟩,(R (R Z2238 u75 75) u111 111),(R (R Z3262 u111 111) u119 119),Z5414⟩⟩,⟨⟨⟨Z276,Z5745,Z276,Z276⟩,⟨(R u32 Z1578 32),(R (R Z6986 u25 25) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2645,Z3665⟩,⟨⟨Z531,(R Z5982 u85 85),Z531,Z531⟩,⟨Z1871,(R Z7429 u85 85),Z1871,Z1871⟩,(R u55 Z2841 55),Z4236⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6292 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2070 112),(R (R Z7702 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3104,Z5187⟩,⟨⟨Z1307,Z6572,Z1307,Z1307⟩,(R u112 Z2287 112),Z3337,Z5440⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z5782 u100 100),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1642 32),(R Z7090 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u49 Z2686 49),Z3761⟩,⟨⟨(R u9 Z624 9),(R Z6048 u82 82),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1925,Z7473,Z1925,Z1925⟩,Z2947,Z4802⟩,⟨⟨(R u83 Z1022 83),Z6348,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z2144,(R (R Z7724 u25 25) u89 89),Z2144,Z2144⟩,Z3134,Z5266⟩,⟨⟨(R u32 Z1424 32),Z6648,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R (R Z2344 u110 110) u111 111),Z3439,Z5480⟩⟩,⟨⟨⟨Z375,Z5816,Z375,Z375⟩,⟨(R u96 Z1658 96),(R (R (R Z7227 u25 25) u85 85) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2749,Z3820⟩,⟨⟨Z676,(R Z6108 u75 75),Z676,Z676⟩,⟨Z1962,(R Z7531 u82 82),Z1962,Z1962⟩,Z3000,Z4932⟩,⟨⟨Z1105,(R Z6456 u85 85),Z1105,Z1105⟩,(R Z2185 u110 110),Z3193,Z5308⟩,⟨⟨Z1480,(R (R Z6782 u25 25) u89 89),Z1480,Z1480⟩,(R u48 Z2408 48),Z3510,Z5551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5564,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1508,(R (R Z6832 u25 25) u89 89),Z1508,Z1508⟩,(R u48 Z2461 48),Z3524⟩,⟨⟨Z400,Z5832,Z400,Z400⟩,⟨Z1712,(R (R Z7242 u25 25) u89 89),Z1712,Z1712⟩,(R Z2757 u50 50),Z3825⟩,⟨⟨Z697,Z6130,Z697,Z697⟩,⟨(R Z1974 u110 110),(R (R (R Z7633 u25 25) u85 85) u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3020,Z4965⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6472 u85 85),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2205,(R Z3208 u110 110),Z5371⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5721,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1547 96),(R Z6949 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u55 (R u49 Z2576 49) 55),Z3642⟩,⟨⟨Z498,Z5866,Z498,Z498⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z7344 u25 25) u75 75) u89 89),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,(R u55 Z2792 55),Z3869⟩,⟨⟨Z764,(R (R Z6240 u75 75) u82 82),Z764,Z764⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R Z7689 u25 25) u89 89),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3073,Z5143⟩,⟨⟨(R u32 Z1218 32),(R (R Z6528 u25 25) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2253 48),(R u48 (R u32 Z3284 32) 48),Z5429⟩⟩,⟨⟨⟨Z288,Z5750,Z288,Z288⟩,⟨(R u96 Z1601 96),Z7004,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2650 u50 50),Z3679⟩,⟨⟨Z591,Z6008,Z591,Z591⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7437 u25 25) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R Z2888 u119 119),Z4720⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6307 u25 25) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u9 Z2090 9),(R (R Z7707 u25 25) u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3111,Z5211⟩,⟨⟨(R Z1356 u89 89),Z6596,(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2313,Z3384,Z5459⟩⟩,⟨⟨⟨Z335,Z5792,Z335,Z335⟩,⟨(R u96 Z1647 96),(R (R Z7120 u25 25) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u55 (R u49 Z2694 49) 55),Z3767⟩,⟨⟨Z634,Z6062,Z634,Z634⟩,⟨Z1932,(R (R Z7503 u82 82) u85 85),Z1932,Z1932⟩,(R Z2967 u50 50),Z4809⟩,⟨⟨Z1044,(R Z6368 u82 82),Z1044,Z1044⟩,⟨Z2158,(R (R Z7732 u25 25) u89 89),Z2158,Z2158⟩,(R Z3156 u121 121),Z5281⟩,⟨⟨(R u32 Z1432 32),Z6684,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2359 48),Z3456,Z5499⟩⟩⟩,⟨⟨⟨⟨Z160,Z5582,Z160,Z160⟩,⟨(R Z1516 u85 85),(R (R Z6837 u25 25) u89 89),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2481 112),Z3595⟩,⟨⟨Z405,Z5836,Z405,Z405⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7247 u25 25) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2768,Z3832⟩,⟨⟨(R Z723 u110 110),Z6144,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u55 Z1989 55),(R (R (R Z7637 u25 25) u85 85) u89 89),(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z3031,Z5051⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z6492 u85 85),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,Z2212,(R u55 Z3225 55),(R Z5381 u100 100)⟩⟩,⟨⟨⟨Z261,Z5730,Z261,Z261⟩,⟨(R u96 Z1559 96),(R (R (R Z6971 u25 25) u85 85) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u55 (R u49 Z2587 49) 55),Z3651⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5871,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1822,(R (R (R Z7348 u25 25) u75 75) u89 89),Z1822,Z1822⟩,(R u55 Z2797 55),Z3875⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R Z6256 u75 75),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R u48 Z2041 48),(R (R Z7694 u25 25) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3080,Z5161⟩,⟨⟨(R u96 Z1235 96),Z6540,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2260 48),(R u112 (R u96 Z3310 96) 112),(R Z5433 u100 100)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z5767 u100 100),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1605 96),(R Z7061 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R (R Z2675 u100 100) u114 114) u115 115),Z3724⟩,⟨⟨(R Z614 u75 75),Z6024,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1907,(R (R Z7442 u25 25) u89 89),Z1907,Z1907⟩,(R u49 Z2895 49),Z4750⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z6320,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u9 Z2102 9),(R (R Z7712 u25 25) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3118,Z5218⟩,⟨⟨Z1360,Z6608,Z1360,Z1360⟩,Z2319,Z3395,(R Z5469 u100 100)⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5807,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1651 96),(R (R Z7125 u25 25) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2712 113),Z3774⟩,⟨⟨Z654,Z6074,Z654,Z654⟩,⟨Z1948,(R (R (R Z7515 u25 25) u82 82) u89 89),Z1948,Z1948⟩,Z2988,(R Z4863 u100 100)⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6384 u82 82),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z2170,Z3166,Z5290⟩,⟨⟨(R u96 Z1446 96),Z6710,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2364 48),Z3463,Z5505⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z5643,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1522 32),(R (R Z6890 u25 25) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2485 112),Z3618⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5850,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7300 u75 75),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z2776,Z3855⟩,⟨⟨Z737,Z6164,Z737,Z737⟩,⟨(R u55 Z1996 55),(R (R (R Z7642 u25 25) u85 85) u89 89),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R (R Z3047 u115 115) u121 121),Z5062⟩,⟨⟨(R u55 Z1163 55),(R (R Z6504 u25 25) u89 89),(R u55 Z1163 55),(R u55 Z1163 55)⟩,Z2229,Z3250,Z5409⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5739,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1574 32),(R (R Z6983 u25 25) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2634,Z3660⟩,⟨⟨Z519,Z5922,Z519,Z519⟩,⟨Z1840,(R (R (R Z7400 u25 25) u82 82) u89 89),Z1840,Z1840⟩,(R u55 Z2810 55),Z3881⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6276 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u112 Z2058 112),(R (R Z7698 u25 25) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3099,Z5184⟩,⟨⟨(R u96 Z1244 96),Z6564,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2275 112),Z3331,Z5437⟩⟩,⟨⟨⟨Z308,(R Z5779 u100 100),Z308,Z308⟩,⟨(R u32 Z1628 32),(R Z7085 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z2680 u100 100) u114 114),Z3758⟩,⟨⟨(R u9 Z619 9),Z6036,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1922,Z7460,Z1922,Z1922⟩,(R u49 Z2907 49),Z4779⟩,⟨⟨Z1009,Z6344,Z1009,Z1009⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z7717 u25 25) u89 89),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3127,Z5242⟩,⟨⟨(R u32 Z1418 32),Z6628,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2341,Z3434,Z5476⟩⟩,⟨⟨⟨Z354,Z5812,Z354,Z354⟩,⟨(R u96 Z1655 96),(R (R Z7191 u25 25) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2734,Z3813⟩,⟨⟨(R Z667 u73 73),Z6092,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1956,(R (R (R Z7520 u25 25) u82 82) u89 89),Z1956,Z1956⟩,(R (R Z2996 u114 114) u121 121),Z4912⟩,⟨⟨Z1101,(R Z6400 u82 82),Z1101,Z1101⟩,Z2182,Z3184,Z5305⟩,⟨⟨(R u96 Z1458 96),(R (R Z6753 u25 25) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2405 48),Z3491,(R Z5543 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),(R Z5713 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1533 32),(R Z6934 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u49 Z2499 49),Z3633⟩,⟨⟨Z471,Z5859,Z471,Z471⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R Z7311 u75 75) u82 82),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,(R Z2783 u114 114),Z3861⟩,⟨⟨Z741,Z6200,Z741,Z741⟩,⟨Z2016,(R Z7666 u85 85),Z2016,Z2016⟩,Z3054,Z5083⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6512 u25 25) u89 89),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R (R Z2240 u75 75) u111 111),Z3264,Z5417⟩⟩,⟨⟨⟨Z277,Z5746,Z277,Z277⟩,⟨(R u32 Z1581 32),(R (R Z6987 u25 25) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2646,Z3668⟩,⟨⟨Z565,Z5992,Z565,Z565⟩,⟨Z1873,(R Z7433 u85 85),Z1873,Z1873⟩,(R u55 Z2844 55),Z4320⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6302 u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2071 112),(R (R Z7703 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105,Z5189⟩,⟨⟨Z1325,Z6576,Z1325,Z1325⟩,Z2295,Z3339,Z5441⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z5785 u100 100),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1643 96),(R (R (R Z7107 u25 25) u85 85) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u49 Z2687 49),Z3762⟩,⟨⟨(R u9 Z625 9),(R Z6054 u85 85),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1927,Z7482,Z1927,Z1927⟩,Z2950,(R Z4803 u100 100)⟩,⟨⟨(R u83 Z1023 83),(R (R Z6354 u82 82) u85 85),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z2145,(R (R Z7725 u25 25) u89 89),Z2145,Z2145⟩,Z3139,Z5267⟩,⟨⟨(R u32 Z1425 32),Z6652,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R Z2345 u110 110) u111 111),Z3451,Z5483⟩⟩,⟨⟨⟨Z377,Z5824,Z377,Z377⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7238 u25 25) u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2750,Z3821⟩,⟨⟨Z678,Z6110,Z678,Z678⟩,⟨Z1966,(R Z7534 u82 82),Z1966,Z1966⟩,Z3004,Z4936⟩,⟨⟨Z1114,(R Z6458 u85 85),Z1114,Z1114⟩,(R Z2188 u110 110),Z3202,Z5309⟩,⟨⟨Z1482,(R (R (R Z6818 u25 25) u85 85) u89 89),Z1482,Z1482⟩,(R u48 Z2409 48),Z3515,Z5555⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5565,Z141,Z141⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6833 u25 25) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2463 48),Z3525⟩,⟨⟨Z401,Z5833,Z401,Z401⟩,⟨Z1723,(R (R Z7243 u25 25) u89 89),Z1723,Z1723⟩,(R Z2759 u50 50),Z3829⟩,⟨⟨Z702,Z6132,Z702,Z702⟩,⟨(R Z1975 u110 110),(R (R (R Z7634 u25 25) u85 85) u89 89),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3021,Z5007⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6476 u85 85),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2206,(R Z3210 u110 110),Z5372⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5723,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1549 96),(R Z6950 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u49 Z2577 49),Z3644⟩,⟨⟨Z501,Z5867,Z501,Z501⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z7345 u25 25) u75 75) u89 89),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,(R u55 Z2793 55),Z3870⟩,⟨⟨(R Z771 u75 75),(R (R Z6248 u75 75) u85 85),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z2030,(R (R Z7690 u25 25) u89 89),Z2030,Z2030⟩,Z3075,Z5146⟩,⟨⟨(R u32 Z1221 32),(R (R Z6530 u25 25) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2254 48),(R u112 (R u96 Z3300 96) 112),Z5430⟩⟩,⟨⟨⟨Z289,Z5751,Z289,Z289⟩,⟨(R u96 Z1602 96),Z7017,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2651 u50 50),Z3703⟩,⟨⟨Z605,Z6012,Z605,Z605⟩,⟨Z1900,(R (R Z7438 u25 25) u89 89),Z1900,Z1900⟩,(R Z2890 u119 119),Z4724⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6308 u25 25) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u9 Z2093 9),(R (R Z7709 u25 25) u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3112,Z5213⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z6600,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,Z2314,Z3385,Z5460⟩⟩,⟨⟨⟨Z336,Z5794,Z336,Z336⟩,⟨(R u96 Z1648 96),(R (R Z7121 u25 25) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u49 Z2698 49),Z3769⟩,⟨⟨(R u9 Z637 9),Z6063,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1934,(R (R (R Z7512 u25 25) u82 82) u89 89),Z1934,Z1934⟩,(R Z2968 u50 50),Z4810⟩,⟨⟨(R Z1064 u17 17),(R Z6370 u82 82),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z2159,Z7774,Z2159,Z2159⟩,(R Z3157 u121 121),Z5283⟩,⟨⟨(R u96 Z1440 96),Z6688,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2361 48),Z3458,Z5501⟩⟩⟩,⟨⟨⟨⟨Z161,Z5585,Z161,Z161⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6838 u25 25) u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2482 112),Z3613⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5837,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7282,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2770,Z3847⟩,⟨⟨Z724,Z6148,Z724,Z724⟩,⟨Z1990,(R (R (R Z7638 u25 25) u85 85) u89 89),Z1990,Z1990⟩,Z3032,Z5053⟩,⟨⟨(R Z1147 u82 82),(R (R Z6494 u25 25) u89 89),(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z2217,(R u55 Z3228 55),Z5393⟩⟩,⟨⟨⟨Z262,Z5731,Z262,Z262⟩,⟨(R u96 Z1560 96),(R Z6973 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u49 Z2589 49),Z3654⟩,⟨⟨(R Z508 u73 73),Z5872,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1824,(R (R (R Z7350 u25 25) u75 75) u89 89),Z1824,Z1824⟩,(R u55 Z2807 55),Z3876⟩,⟨⟨Z777,(R Z6260 u75 75),Z777,Z777⟩,⟨(R u48 Z2047 48),(R (R Z7695 u25 25) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3081,Z5163⟩,⟨⟨(R u96 Z1236 96),Z6548,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2261 48),Z3322,Z5434⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z5774 u100 100),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1606 96),(R (R Z7071 u25 25) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2676 u114 114) u115 115),Z3733⟩,⟨⟨(R Z616 u75 75),Z6026,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1911,(R (R Z7443 u25 25) u89 89),Z1911,Z1911⟩,(R u49 Z2898 49),Z4751⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z6324,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z2104 u33 33),(R (R Z7713 u25 25) u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3121,Z5220⟩,⟨⟨(R u83 Z1395 83),Z6612,(R u83 Z1395 83),(R u83 Z1395 83)⟩,Z2338,Z3397,(R Z5470 u100 100)⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5808,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1652 96),(R (R Z7126 u25 25) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2713 113),Z3794⟩,⟨⟨Z660,Z6076,Z660,Z660⟩,⟨Z1950,(R (R (R Z7516 u25 25) u82 82) u89 89),Z1950,Z1950⟩,(R (R Z2993 u114 114) u121 121),Z4879⟩,⟨⟨Z1095,(R Z6389 u82 82),Z1095,Z1095⟩,Z2171,Z3167,Z5298⟩,⟨⟨(R u96 Z1450 96),Z6712,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2402 48),Z3467,Z5506⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z5649,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1523 32),Z6896,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 (R (R Z2487 u110 110) u111 111) 112),Z3619⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5853,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1765,(R Z7306 u75 75),Z1765,Z1765⟩,Z2780,Z3858⟩,⟨⟨Z738,Z6168,Z738,Z738⟩,⟨Z2004,(R Z7655 u85 85),Z2004,Z2004⟩,(R (R Z3049 u115 115) u121 121),Z5064⟩,⟨⟨(R u55 Z1164 55),(R (R Z6506 u25 25) u89 89),(R u55 Z1164 55),(R u55 Z1164 55)⟩,(R Z2236 u111 111),(R Z3259 u119 119),Z5410⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5743,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1575 32),(R (R Z6984 u25 25) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2635,Z3661⟩,⟨⟨(R u9 Z524 9),Z5946,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1843,(R (R (R Z7423 u25 25) u85 85) u89 89),Z1843,Z1843⟩,(R u55 Z2813 55),Z3882⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6284 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u112 Z2064 112),(R (R Z7699 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3101,Z5185⟩,⟨⟨(R u96 Z1245 96),Z6568,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2280 112),Z3333,Z5438⟩⟩,⟨⟨⟨Z309,(R Z5780 u100 100),Z309,Z309⟩,⟨(R u32 Z1638 32),(R Z7086 u82 82),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2681,Z3759⟩,⟨⟨Z621,(R Z6040 u75 75),Z621,Z621⟩,⟨Z1923,Z7467,Z1923,Z1923⟩,(R u49 Z2910 49),Z4783⟩,⟨⟨(R Z1014 u19 19),Z6345,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z7721 u25 25) u89 89),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3131,Z5253⟩,⟨⟨(R u32 Z1419 32),Z6632,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R Z2342 u110 110) u111 111),Z3436,Z5478⟩⟩,⟨⟨⟨Z356,Z5813,Z356,Z356⟩,⟨(R u96 Z1656 96),Z7201,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2737,Z3816⟩,⟨⟨(R Z669 u73 73),Z6096,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1957,(R (R (R Z7521 u25 25) u82 82) u89 89),Z1957,Z1957⟩,(R (R Z2997 u114 114) u121 121),Z4916⟩,⟨⟨Z1102,(R (R (R Z6450 u25 25) u85 85) u89 89),Z1102,Z1102⟩,(R Z2183 u110 110),Z3189,Z5306⟩,⟨⟨Z1466,(R (R (R Z6768 u25 25) u75 75) u89 89),Z1466,Z1466⟩,(R u48 Z2406 48),Z3495,(R Z5547 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),(R Z5715 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1534 32),(R (R Z6935 u25 25) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3635⟩,⟨⟨Z472,Z5863,Z472,Z472⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,(R Z2785 u114 114),Z3863⟩,⟨⟨Z742,Z6204,Z742,Z742⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z7668 u85 85),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,Z3055,Z5089⟩,⟨⟨(R u32 Z1206 32),(R (R Z6516 u25 25) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2242,(R u48 (R u32 Z3274 32) 48),Z5418⟩⟩,⟨⟨⟨Z281,Z5747,Z281,Z281⟩,⟨(R u32 Z1582 32),(R (R Z6989 u25 25) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2647,Z3670⟩,⟨⟨Z567,Z5996,Z567,Z567⟩,⟨(R Z1892 u33 33),(R (R Z7434 u25 25) u89 89),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2853,Z4392⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6304 u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2076 112),(R (R Z7704 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3106,Z5203⟩,⟨⟨Z1327,Z6580,Z1327,Z1327⟩,Z2303,Z3352,Z5442⟩⟩,⟨⟨⟨Z328,(R Z5786 u100 100),Z328,Z328⟩,⟨(R u96 Z1644 96),(R Z7113 u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u49 Z2688 49),Z3763⟩,⟨⟨Z628,(R Z6056 u85 85),Z628,Z628⟩,⟨Z1929,Z7487,Z1929,Z1929⟩,Z2956,Z4804⟩,⟨⟨(R u83 Z1024 83),(R (R Z6356 u82 82) u85 85),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z2150,(R (R Z7726 u25 25) u89 89),Z2150,Z2150⟩,(R Z3152 u121 121),(R Z5272 u100 100)⟩,⟨⟨(R u32 Z1426 32),Z6656,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2350 48),Z3452,Z5484⟩⟩,⟨⟨⟨Z378,Z5828,Z378,Z378⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7239 u25 25) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2754,Z3822⟩,⟨⟨Z680,Z6112,Z680,Z680⟩,⟨Z1969,(R Z7536 u82 82),Z1969,Z1969⟩,Z3005,Z4953⟩,⟨⟨Z1119,(R Z6460 u85 85),Z1119,Z1119⟩,Z2189,(R Z3205 u110 110),Z5314⟩,⟨⟨Z1486,(R (R Z6829 u25 25) u89 89),Z1486,Z1486⟩,(R u48 Z2410 48),Z3517,Z5558⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5577,Z158,Z158⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6834 u25 25) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2466 48),Z3533⟩,⟨⟨Z403,Z5834,Z403,Z403⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7245 u25 25) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2762,Z3830⟩,⟨⟨(R Z720 u110 110),Z6136,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1976 u110 110),(R (R (R Z7635 u25 25) u85 85) u89 89),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3023,Z5022⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z6484 u85 85),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,Z2208,Z3211,(R Z5374 u100 100)⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5727,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1556 96),(R Z6952 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u49 Z2578 49),Z3645⟩,⟨⟨Z504,Z5869,Z504,Z504⟩,⟨Z1820,(R (R (R Z7346 u25 25) u75 75) u89 89),Z1820,Z1820⟩,(R u55 Z2795 55),Z3873⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R (R (R Z6250 u25 25) u75 75) u89 89),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R u48 Z2032 48),(R (R Z7691 u25 25) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3077,Z5147⟩,⟨⟨(R u96 Z1229 96),(R (R Z6532 u25 25) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2255 48),(R u112 (R u96 Z3306 96) 112),Z5431⟩⟩,⟨⟨⟨Z293,(R Z5764 u100 100),Z293,Z293⟩,⟨(R u96 Z1603 96),(R (R Z7042 u25 25) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2652 u50 50),Z3704⟩,⟨⟨Z606,Z6020,Z606,Z606⟩,⟨Z1901,(R (R Z7439 u25 25) u89 89),Z1901,Z1901⟩,(R Z2891 u119 119),Z4732⟩,⟨⟨(R u83 Z967 83),Z6312,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u9 Z2096 9),(R (R Z7710 u25 25) u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3115,Z5214⟩,⟨⟨(R (R Z1358 u82 82) u89 89),Z6604,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,Z2315,Z3388,(R Z5467 u100 100)⟩⟩,⟨⟨⟨Z342,Z5795,Z342,Z342⟩,⟨(R u96 Z1649 96),(R (R Z7122 u25 25) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u49 Z2699 49),Z3771⟩,⟨⟨Z652,Z6064,Z652,Z652⟩,⟨Z1943,(R (R (R Z7513 u25 25) u82 82) u89 89),Z1943,Z1943⟩,Z2984,Z4812⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6372 u82 82),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2162,Z7802,Z2162,Z2162⟩,Z3158,Z5287⟩,⟨⟨(R u96 Z1444 96),Z6704,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2362 48),Z3460,Z5503⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5603,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6887 u82 82),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2483 112),Z3614⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5848,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R Z7295 u75 75) u85 85),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,Z2774,Z3852⟩,⟨⟨Z735,Z6152,Z735,Z735⟩,⟨Z1992,(R (R (R Z7640 u25 25) u85 85) u89 89),Z1992,Z1992⟩,Z3035,Z5056⟩,⟨⟨Z1148,(R (R Z6500 u25 25) u89 89),Z1148,Z1148⟩,Z2218,(R u55 Z3229 55),Z5394⟩⟩,⟨⟨⟨Z263,Z5733,Z263,Z263⟩,⟨(R u96 Z1561 96),(R Z6975 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2628,Z3656⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5879,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1828,(R (R (R Z7351 u25 25) u75 75) u89 89),Z1828,Z1828⟩,(R u55 Z2808 55),Z3878⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6262 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2048 48),(R (R Z7696 u25 25) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3086,Z5179⟩,⟨⟨(R u96 Z1238 96),Z6552,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2269 112),Z3326,Z5435⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z5777 u100 100),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1607 96),(R (R Z7083 u82 82) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R Z2677 u100 100) u114 114) u115 115),Z3735⟩,⟨⟨Z617,Z6028,Z617,Z617⟩,⟨Z1917,Z7454,Z1917,Z1917⟩,(R u49 Z2901 49),Z4769⟩,⟨⟨Z989,Z6332,Z989,Z989⟩,⟨Z2110,(R (R Z7715 u25 25) u89 89),Z2110,Z2110⟩,Z3124,Z5221⟩,⟨⟨(R u83 Z1404 83),Z6620,(R u83 Z1404 83),(R u83 Z1404 83)⟩,Z2339,Z3399,(R Z5472 u100 100)⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5809,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1653 96),(R (R Z7127 u25 25) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2724 113),Z3799⟩,⟨⟨(R Z665 u73 73),Z6080,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1951,(R (R (R Z7517 u25 25) u82 82) u89 89),Z1951,Z1951⟩,(R (R Z2994 u114 114) u121 121),Z4899⟩,⟨⟨Z1099,(R Z6391 u82 82),Z1099,Z1099⟩,Z2172,Z3181,Z5303⟩,⟨⟨(R u96 Z1452 96),(R (R Z6720 u25 25) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2403 48),Z3488,Z5508⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z5658,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1531 32),(R (R Z6906 u25 25) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u49 Z2495 49),Z3620⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5857,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1770,(R (R (R (R Z7309 u25 25) u75 75) u82 82) u89 89),Z1770,Z1770⟩,(R Z2781 u114 114),Z3859⟩,⟨⟨Z739,Z6175,Z739,Z739⟩,⟨Z2007,(R Z7660 u85 85),Z2007,Z2007⟩,(R (R Z3051 u115 115) u121 121),Z5068⟩,⟨⟨(R u83 Z1180 83),(R (R Z6508 u25 25) u89 89),(R u83 Z1180 83),(R u83 Z1180 83)⟩,(R (R Z2237 u75 75) u111 111),(R (R Z3261 u111 111) u119 119),Z5411⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5744,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1576 32),(R (R Z6985 u25 25) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2636,Z3663⟩,⟨⟨(R u9 Z525 9),Z5956,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1844,(R Z7425 u85 85),Z1844,Z1844⟩,Z2840,Z3885⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6288 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2065 112),(R (R Z7700 u25 25) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3103,Z5186⟩,⟨⟨(R u96 Z1247 96),Z6570,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2281 112),Z3335,Z5439⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z5781 u100 100),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1640 32),(R Z7089 u82 82),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u55 (R u49 Z2682 49) 55),Z3760⟩,⟨⟨Z622,Z6044,Z622,Z622⟩,⟨Z1924,Z7472,Z1924,Z1924⟩,Z2946,Z4800⟩,⟨⟨(R u83 Z1021 83),Z6347,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z2136,(R (R Z7722 u25 25) u89 89),Z2136,Z2136⟩,Z3133,Z5263⟩,⟨⟨(R u32 Z1420 32),Z6636,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R Z2343 u110 110) u111 111),Z3437,Z5479⟩⟩,⟨⟨⟨Z366,Z5814,Z366,Z366⟩,⟨(R u96 Z1657 96),(R (R (R Z7204 u25 25) u82 82) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2748,Z3817⟩,⟨⟨(R Z670 u73 73),Z6100,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1960,(R Z7522 u82 82),Z1960,Z1960⟩,Z2999,Z4920⟩,⟨⟨Z1104,(R (R (R Z6452 u25 25) u85 85) u89 89),Z1104,Z1104⟩,(R Z2184 u110 110),Z3191,Z5307⟩,⟨⟨Z1474,(R Z6781 u85 85),Z1474,Z1474⟩,(R u48 Z2407 48),Z3496,(R Z5550 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),(R Z5716 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1535 32),Z6941,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2516 113),Z3639⟩,⟨⟨Z478,Z5864,Z478,Z478⟩,⟨(R (R Z1791 u3 3) u33 33),(R (R Z7342 u75 75) u85 85),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,(R Z2786 u114 114),Z3866⟩,⟨⟨Z747,Z6228,Z747,Z747⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z7672 u85 85),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,Z3061,Z5093⟩,⟨⟨(R u32 Z1210 32),(R (R Z6522 u25 25) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2247 48),(R u48 (R u32 Z3280 32) 48),Z5423⟩⟩,⟨⟨⟨Z282,Z5748,Z282,Z282⟩,⟨(R u96 Z1599 96),(R (R Z6990 u25 25) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2648,Z3675⟩,⟨⟨Z588,Z5998,Z588,Z588⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7435 u25 25) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2866,Z4536⟩,⟨⟨Z894,(R (R Z6305 u25 25) u89 89),Z894,Z894⟩,⟨Z2083,(R (R Z7705 u25 25) u89 89),Z2083,Z2083⟩,Z3108,Z5208⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z6584,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2306,Z3378,(R Z5454 u100 100)⟩⟩,⟨⟨⟨Z329,(R Z5787 u100 100),Z329,Z329⟩,⟨(R u96 Z1645 96),(R (R Z7118 u25 25) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u55 (R u49 Z2692 49) 55),Z3764⟩,⟨⟨(R u9 Z630 9),(R (R Z6058 u25 25) u89 89),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1930,Z7488,Z1930,Z1930⟩,Z2958,Z4807⟩,⟨⟨(R u83 Z1025 83),(R Z6362 u82 82),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z2153,(R (R Z7730 u25 25) u89 89),Z2153,Z2153⟩,(R Z3153 u121 121),(R Z5276 u100 100)⟩,⟨⟨(R u32 Z1430 32),Z6668,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2351 48),Z3454,Z5486⟩⟩,⟨⟨⟨Z379,Z5830,Z379,Z379⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7240 u25 25) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2755 u50 50),Z3823⟩,⟨⟨Z694,(R Z6114 u82 82),Z694,Z694⟩,⟨(R Z1971 u110 110),(R Z7547 u82 82),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3006,Z4957⟩,⟨⟨Z1137,(R Z6464 u85 85),Z1137,Z1137⟩,Z2203,Z3206,Z5323⟩,⟨⟨(R Z1489 u25 25),(R (R Z6830 u25 25) u89 89),(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u48 Z2411 48),Z3519,Z5562⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20344 ok20344)
