import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35532 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 3408225) (lf 8560090973405255712790) (lf 1597579)) (node (lf 64325255864371) (lf 7896161310237346398232) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071971074416623758) (lf 9372080998813587701818) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507191861423) (lf 1157560357452955718) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252850312) (lf 954870333990141982) (lf 9224254840246463135794) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 8855220868584682405918) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254343) (lf 9372026973210245202010) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 7748380183268449107976) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10551960966121102950414) (lf 9371657637358869921808) (lf 9076861061328427384936) (lf 10551960966121102950414)) (node (lf 9371806279240076607646) (lf 9371729710346070769708) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16846151899) (lf 135250735710220) (lf 16846151899) (lf 16846151899)) (node (lf 140204578660539) (lf 1125982378402168844) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1417261) (lf 7600815246673852039192) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 7896125296833490157620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810593) (lf 1044926381672955942) (lf 1810593) (lf 1810593)) (node (lf 3416479) (lf 9224047654872394416142) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 8781596017478249103382) (lf 92919001391241)) (node (lf 1548469) (lf 6346391615862070296604) (lf 1548469) (lf 1548469)) (node (lf 14027448465) (lf 9298239987019668127816) (lf 14027448465) (lf 14027448465)) (node (lf 62129722499121) (lf 1157555961956515948) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29688827412503) (lf 963882483530252364) (lf 8707755023276515573828) (lf 29688827412503)) (node (lf 16845873339) (lf 9372062969021915398174) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415255) (lf 725157614459142152) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775308983) (lf 7748515291257270468616) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270365) (lf 7527172381168909221904) (lf 270365) (lf 270365)) (node (lf 1548449) (lf 9372080991117006307372) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 891801246435426318) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 1071954575231434764) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7449600047) (lf 7600842268271616311320) (lf 7449600047) (lf 7449600047)) (node (lf 7969930299079227113608) (lf 9150422830154240180278) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 65978214719560) (lf 882803388063301665) (lf 65978214719560) (lf 65978214719560)) (node (lf 3440925) (lf 8781451897892126474254) (lf 3440925) (lf 3440925)))) (node (node (node (lf 342297762815148045) (lf 878288798419763216) (lf 8560172046994641551398) (lf 342297762815148045)) (node (lf 65424633159703) (lf 8855211860285916020764) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361361107) (lf 9298276018015710412876) (lf 133605361361107) (lf 133605361361107)) (node (lf 9445818463007429755056) (lf 891787497707765768) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10330573028833030774792) (lf 6346364587667236257808) (lf 9003074065242245660740) (lf 10330573028833030774792)) (node (lf 8389107741) (lf 7896026211044618059816) (lf 8389107741) (lf 8389107741)) (node (lf 1777753) (lf 1157555955245629448) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 9002956938666584981512) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29689901285415) (lf 6198808653873847435288) (lf 29689901285415) (lf 29689901285415)) (node (lf 5704884293) (lf 9298059828740921819182) (lf 5704884293) (lf 5704884293)) (node (lf 8523604047) (lf 747680010172940310) (lf 8523604047) (lf 8523604047)) (node (lf 69827243663455) (lf 1098987168514752524) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1071961176664227982) (lf 7379517368183718068248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7315496973) (lf 9298140897932261146678) (lf 7315496973) (lf 7315496973)) (node (lf 137454927315179) (lf 1157559256599134258) (lf 137454927315179) (lf 137454927315179)) (node (lf 3424565) (lf 9002902898769591320590) (lf 3424565) (lf 3424565)))) (node (node (node (lf 927828394321764490) (lf 954870333587488792) (lf 9076743931454231822374) (lf 927828394321764490)) (node (lf 9076653869361651925158) (lf 8855401011470265925660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330785989) (lf 9371909876321398472788) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329169461) (lf 9002650693891923230728) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119857371906186) (lf 8043483056850111528976) (lf 9224416980828165046342) (lf 119857371906186)) (node (lf 8523341883) (lf 9298077839840896450600) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 107762944606220) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 945833992576417804) (lf 2056315) (lf 2056315))) (node (node (lf 12416524455) (lf 7379409281792660979736) (lf 12416524455) (lf 12416524455)) (node (lf 113263121064130) (lf 9298140893534214635566) (lf 113263121064130) (lf 113263121064130)) (node (lf 778321) (lf 1125982378402258966) (lf 778321) (lf 778321)) (node (lf 140204310388927) (lf 1099009158747635724) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 16174686353) (lf 8043681219631762702360) (lf 16174686353) (lf 16174686353)) (node (lf 7449731143) (lf 8855364999165921312826) (lf 7449731143) (lf 7449731143)) (node (lf 1135039063399416012) (lf 1157555959272161348) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3457357) (lf 9224434964440348983310) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 565261) (lf 3514795) (lf 8560172038198548529174) (lf 565261)) (node (lf 1387172460931514421) (lf 8043744270026546003992) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5436465229) (lf 9371864833728054919240) (lf 5436465229) (lf 5436465229)) (node (lf 1144046262788374734) (lf 1071972167417741345) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14295670937) (lf 963877534184423468) (lf 8781541989675883348018) (lf 14295670937)) (node (lf 12416524441) (lf 7379535385880762466334) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 9298276037806919712880) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511223) (lf 9002758780282980319240) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10671546511) (lf 9371720687753653223440) (lf 9076897093423981297774) (lf 10671546511)) (node (lf 499745) (lf 7822320301741961707564) (lf 499745) (lf 499745)) (node (lf 6241869909) (lf 675618011645919246) (lf 6241869909) (lf 6241869909)) (node (lf 9372081034555501134010) (lf 945847186716147724) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 11068532865974057410572) (lf 8855193843688383250456) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 128106595147973) (lf 8855364995867386429492) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105553) (lf 1157554857747251238) (lf 2105553) (lf 2105553)) (node (lf 3547567) (lf 7748380186566983991310) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92369178460297) (lf 3416479) (lf 8781695096670051434518) (lf 92369178460297)) (node (lf 31339772796967) (lf 7526983236581629083676) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 9372081006510169096264) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991730552880) (lf 1099009158747635745) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 100615985504407) (lf 1135020368882270286) (lf 9224263857341322543172) (lf 100615985504407)) (node (lf 16845856947) (lf 7379481348182792060968) (lf 16845856947) (lf 16845856947)) (node (lf 118211661586583) (lf 1157516372826439688) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661371822294) (lf 9002893888271801679880) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1319069) (lf 9371864802941729341456) (lf 1319069) (lf 1319069)) (node (lf 2105529) (lf 7896026214343152943150) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 945833995731091470) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792886373586534460) (lf 891820483057057804) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 97318524477583) (lf 8855220865286147522584) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443753096) (lf 7896107283534492270646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 1157533967831318578) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408159) (lf 7305793436785970806798) (lf 3408159) (lf 3408159)))) (node (node (node (lf 43433863553039) (lf 963877532305375248) (lf 9076680881059448520742) (lf 43433863553039)) (node (lf 101717107859607) (lf 7895990175650529263644) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089990970819895490) (lf 9371909873022863589454) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16443662515) (lf 1071931485486940168) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822190145161576584) (lf 7600743184681767469072) (lf 9076870048736472842308) (lf 7969822190145161576584)) (node (lf 16980091067) (lf 7822257249148155150376) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 1157560353292206088) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445145505848) (lf 9224416946743304585224) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100617059377319) (lf 6862891440528599253016) (lf 100617059377319) (lf 100617059377319)) (node (lf 112163609419970) (lf 9298077843139431333934) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967070927) (lf 882794047717539862) (lf 14967070927) (lf 14967070927)) (node (lf 115457138711704186634747998) (lf 1062964968028782604) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3288670225) (lf 7896026202248525037592) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629957) (lf 9372062982216054931510) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 891820483057057825) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375425) (lf 8707809036785230168078) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9346855575561) (lf 878300893853155356) (lf 8781713119864653971494) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 9372062967922403770396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443416787) (lf 9372062998708729348180) (lf 16443416787) (lf 16443416787)) (node (lf 68177573347380) (lf 6567716504954852261896) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 1286173) (lf 6346391609265000529936) (lf 9224434995226674561094) (lf 1286173)) (node (lf 8523341871) (lf 9371873823335123632168) (lf 8523341871) (lf 8523341871)) (node (lf 6241869907) (lf 115459526115340) (lf 6241869907) (lf 6241869907)) (node (lf 69827243499579) (lf 1098956382188716044) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 128104984289447) (lf 7895918115857467949080) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964805) (lf 9372062977818008420398) (lf 48933166964805) (lf 48933166964805)) (node (lf 729169) (lf 882796790993436705) (lf 729169) (lf 729169)) (node (lf 9445881521099733975230) (lf 1126034055449444364) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3624304691) (lf 9371846792941266337816) (lf 3624304691) (lf 3624304691)) (node (lf 7449731087) (lf 8043744288718243676218) (lf 7449731087) (lf 7449731087)) (node (lf 1135039063399170220) (lf 1126007667169984545) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3391829) (lf 9076897040647423164430) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 4899086345) (lf 3441009) (lf 9076680872263355498518) (lf 4899086345)) (node (lf 12685058227) (lf 8855419023669752184856) (lf 12685058227) (lf 12685058227)) (node (lf 5436448841) (lf 9371873840927309676616) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696787118) (lf 1157560358258262098) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14228553880) (lf 927848737299611694) (lf 8781596032871411892274) (lf 14228553880)) (node (lf 4094124083) (lf 8043681222930297585694) (lf 4094124083) (lf 4094124083)) (node (lf 65426780905495) (lf 141300398063649) (lf 65426780905495) (lf 65426780905495)) (node (lf 69277286588470) (lf 7305712368694143107080) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 14966579343) (lf 9150368766067990708240) (lf 14966579343) (lf 14966579343)) (node (lf 96718788214909369626001440) (lf 9150503889449974857772) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 747686058359308302) (lf 6241820749) (lf 6241820749)) (node (lf 9372076526007534436538) (lf 1098969576328445964) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1433647) (lf 6420241640352802766872) (lf 1433647) (lf 1433647)) (node (lf 119310502125705) (lf 9371909858729212428340) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925315) (lf 1098969576328445985) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 9002758783581515202574) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294652559497) (lf 3359103) (lf 7305712385186817523750) (lf 900812294652559497)) (node (lf 65424767508503) (lf 9371657643955939688476) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 8043735291414593568844) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 1157560360539963508) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100066162573463) (lf 1135024766928781398) (lf 9002956971651933814852) (lf 100066162573463)) (node (lf 4094124077) (lf 9371729708147047514152) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068439) (lf 891801246032773128) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050111280234678) (lf 8560181037701221892104) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12081004712) (lf 9371900831738748370960) (lf 12081004712) (lf 12081004712)) (node (lf 9445588753034933305504) (lf 8855274920576303972398) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 1071934785297694734) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 1071964470836232204) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 131404458746023) (lf 6715425574329711493144) (lf 131404458746023) (lf 131404458746023)) (node (lf 737356) (lf 9298077847537477845046) (lf 737356) (lf 737356)) (node (lf 136355549880520) (lf 1044932980890206258) (lf 136355549880520) (lf 136355549880520)) (node (lf 3506473) (lf 8781532962685419290638) (lf 3506473) (lf 3506473)))) (node (node (node (lf 87420906365067) (lf 878288798956634136) (lf 8707755006783841157158) (lf 87420906365067)) (node (lf 100617327796375) (lf 9371765730346996776988) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610195) (lf 9150666037728258162766) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 5534662808028219293704) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550643851) (lf 6346382602065745772560) (lf 8560235114981610897478) (lf 12550643851)) (node (lf 12684992669) (lf 9371783751342576058408) (lf 12684992669) (lf 12684992669)) (node (lf 8120901657) (lf 141296773742604) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554745) (lf 9224443968341068857352) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12215238823) (lf 7895909108658213191704) (lf 12215238823) (lf 12215238823)) (node (lf 47834058006599) (lf 8855364992568851546158) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 1044923634303172630) (lf 17114587351) (lf 17114587351)) (node (lf 115457138711701987074490430) (lf 1126015363751493644) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11879702697) (lf 9371765728147973521432) (lf 11879702697) (lf 11879702697)) (node (lf 129757137731789) (lf 8043681238323460374586) (lf 129757137731789) (lf 129757137731789)) (node (lf 61579966644268) (lf 945863679390810145) (lf 61579966644268) (lf 61579966644268)) (node (lf 3506497) (lf 9224317870850037137422) (lf 3506497) (lf 3506497)))) (node (node (node (lf 44531361882121) (lf 954870333855924252) (lf 9076870032243798425638) (lf 44531361882121)) (node (lf 8120639543) (lf 6715371534432717832222) (lf 8120639543) (lf 8120639543)) (node (lf 14832804037) (lf 9371927891819419615318) (lf 14832804037) (lf 14832804037)) (node (lf 134706483601589) (lf 8559964864919107715080) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020239958028) (lf 7379409277394614468624) (lf 9224471024023693590598) (lf 10478164998020239958028)) (node (lf 12819325087) (lf 9372026945722454507560) (lf 12819325087) (lf 12819325087)) (node (lf 8255168603) (lf 127552006717452) (lf 8255168603) (lf 8255168603)) (node (lf 140204713140467) (lf 801723200399654924) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 12416524425) (lf 9297870665461944008728) (lf 12416524425) (lf 12416524425)) (node (lf 57730333745223) (lf 9371765743541136310324) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827037) (lf 891803990382395425) (lf 1827037) (lf 1827037)) (node (lf 1056895) (lf 7231799294908138962958) (lf 1056895) (lf 1056895))) (node (node (lf 133602945179827) (lf 9371864807339775852568) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858267791) (lf 8855419042361449857082) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856700463) (lf 1044943973859000390) (lf 62129856700463) (lf 62129856700463)) (node (lf 3424599) (lf 7748380190965030502422) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 22541666230281) (lf 3539313) (lf 8781541974282720559126) (lf 22541666230281)) (node (lf 16443154611) (lf 9372026936926361485336) (lf 16443154611) (lf 16443154611)) (node (lf 7583965201) (lf 8043744296414825070664) (lf 7583965201) (lf 7583965201)) (node (lf 62129856913489) (lf 1157555961688080488) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30238650343447) (lf 927851487487967304) (lf 9003083062545895768114) (lf 30238650343447)) (node (lf 8254873651) (lf 9371900839435329765406) (lf 8254873651) (lf 8254873651)) (node (lf 119311441748167) (lf 141303753916449) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672243) (lf 8781451894593591590920) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 122608365592719) (lf 7379517363785671557136) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564833) (lf 9371873825534146887724) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 882783596853862414) (lf 6241755165) (lf 6241755165)) (node (lf 68727732084797) (lf 891810587452260364) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 4228243495) (lf 6715398552731947221016) (lf 4228243495) (lf 4228243495)) (node (lf 128107668906181) (lf 9372026952319524274228) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 1107976778603741222) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 7305712371992677990414) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42333143965709) (lf 3473791) (lf 9002812839971183280166) (lf 42333143965709)) (node (lf 65424633258023) (lf 7895963154052764991516) (lf 65424633258023) (lf 65424633258023)) (node (lf 6040485971) (lf 8855419052257054507084) (lf 6040485971) (lf 6040485971)) (node (lf 9445818464107210014928) (lf 675614712372756488) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117659959279767) (lf 1135043458626453624) (lf 8781695121958818873412) (lf 117659959279767)) (node (lf 4094074909) (lf 7896017203845363302440) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571222) (lf 1044923633363648520) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393785) (lf 9076689871766028861448) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1474732) (lf 9372026932528314974224) (lf 1474732) (lf 1474732)) (node (lf 1613893) (lf 7822320302841473335342) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 1125977980355747854) (lf 6376087583) (lf 6376087583)) (node (lf 9445872510601273245884) (lf 945864778902454284) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1071961176731410598) (lf 7896017195049270280216) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7315497029) (lf 9298086854736732602422) (lf 7315497029) (lf 7315497029)) (node (lf 1117024664621220008) (lf 1071954575231434785) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3457325) (lf 7748524301755060109326) (lf 3457325) (lf 3457325)))) (node (node (node (lf 113810124955787) (lf 878300893584719896) (lf 9224263840848648126502) (lf 113810124955787)) (node (lf 135802505322663) (lf 8855274910680699322396) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544308438262711230546) (lf 9372062995410194464846) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007157) (lf 7305550239107557474312) (lf 2007157) (lf 2007157))) (node (node (lf 14698143883) (lf 7526974222785304559632) (lf 8707908146763358076998) (lf 14698143883)) (node (lf 1564735) (lf 7896107275837910876200) (lf 1564735) (lf 1564735)) (node (lf 14564384921) (lf 91268122460172) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 747675606019325964) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10920724719606218145800) (lf 6420178589958019465240) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5772001351) (lf 9150548926545760272430) (lf 5772001351) (lf 5772001351)) (node (lf 17114587295) (lf 1157555956185153558) (lf 17114587295) (lf 17114587295)) (node (lf 140204578824415) (lf 1108013059601661964) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11879686289) (lf 7527172385566955733016) (lf 11879686289) (lf 11879686289)) (node (lf 5436465223) (lf 9150503897146556252218) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091597) (lf 1157552660737228868) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457353) (lf 9076842997451894620174) (lf 3457353) (lf 3457353)))) (node (node (node (lf 114908697059465) (lf 1135014318951071772) (lf 8707746006181656166450) (lf 114908697059465)) (node (lf 8120639513) (lf 7379472335485979164702) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 9372062999808240975958) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 9224047651573859532808) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14832607389) (lf 7895918111459421437968) (lf 8781713144053909782610) (lf 14832607389)) (node (lf 17114325175) (lf 7527055302971760164908) (lf 17114325175) (lf 17114325175)) (node (lf 14832853203) (lf 141303216979980) (lf 14832853203) (lf 14832853203)) (node (lf 139105067032763) (lf 1044917583901540364) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3959808045) (lf 6715371531134182948888) (lf 3959808045) (lf 3959808045)) (node (lf 57729796874249) (lf 8043681235024925491252) (lf 57729796874249) (lf 57729796874249)) (node (lf 1826977) (lf 945847192018108454) (lf 1826977) (lf 1826977)) (node (lf 2105599) (lf 8707538820807587446798) (lf 2105599) (lf 2105599))) (node (node (lf 133053122248883) (lf 8855364980474223640600) (lf 133053122248883) (lf 133053122248883)) (node (lf 131405532684431) (lf 9298239979323086733370) (lf 131405532684431) (lf 131405532684431)) (node (lf 61580100878382) (lf 1071965573770756166) (lf 61580100878382) (lf 61580100878382)) (node (lf 3473755) (lf 9002758787979561713686) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 1589386) (lf 3440993) (lf 8781451902290172985366) (lf 1589386)) (node (lf 64325524299827) (lf 8043735262827291246616) (lf 64325524299827) (lf 64325524299827)) (node (lf 1071978771065200782) (lf 8855355999663247949896) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 140203773485263) (lf 1157562556476244038) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 936845490254913672) (lf 963877533244899358) (lf 7748524321546269409330) (lf 936845490254913672)) (node (lf 12416622761) (lf 9150368773764572102686) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907539) (lf 9298276025712291807322) (lf 65427317907539) (lf 65427317907539)) (node (lf 1135043461982617780) (lf 8560036922513145774088) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10551960982613844549654) (lf 6420223621556246741008) (lf 9003083092232709718120) (lf 10551960982613844549654)) (node (lf 516153) (lf 9371765739143089799212) (lf 516153) (lf 516153)) (node (lf 16846119123) (lf 141303753916428) (lf 16846119123) (lf 16846119123)) (node (lf 138005018534075) (lf 801731996492808204) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 7315267629) (lf 7822176175558769311768) (lf 7315267629) (lf 7315267629)) (node (lf 99135754527527676485861384) (lf 8043699249423435006004) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777873) (lf 1157552658723962918) (lf 1777873) (lf 1777873)) (node (lf 3449251) (lf 6567788565847425204238) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 9002956946363166375958) (lf 110511187435657)) (node (lf 16443220149) (lf 6420178592157042720796) (lf 16443220149) (lf 16443220149)) (node (lf 14027432137) (lf 9372026963314640552008) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991999184976) (lf 1157559260491448428) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 47282624069655) (lf 981896882039767116) (lf 8781541999571487998020) (lf 47282624069655)) (node (lf 12819325107) (lf 9372080983420424912926) (lf 12819325107) (lf 12819325107)) (node (lf 122609976631495) (lf 1157503178686709768) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310421687) (lf 8560172030501967134728) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 270361) (lf 7600959357463881646096) (lf 270361) (lf 270361)) (node (lf 2105533) (lf 7379508373079091216430) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 891790800202547214) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 1098976173398310924) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7449468943) (lf 7822203197156533583896) (lf 7449468943) (lf 7449468943)) (node (lf 8560226109437932765320) (lf 9297996782744185028662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 65978214719528) (lf 882803394304573490) (lf 65978214719528) (lf 65978214719528)) (node (lf 3473693) (lf 9002812826777043746830) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1171471) (lf 878304191582781456) (lf 8707745999584586399782) (lf 1171471)) (node (lf 101717107957927) (lf 9371720694350722990108) (lf 101717107957927) (lf 101717107957927)) (node (lf 133605361377491) (lf 9372062994310682837068) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 945830694041518088) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893321) (lf 6420151563962208682000) (lf 9076861041537218084932) (lf 10268893321)) (node (lf 12685107381) (lf 8043600163634562908200) (lf 12685107381) (lf 12685107381)) (node (lf 5973401685) (lf 1098966828892192776) (lf 5973401685) (lf 5973401685)) (node (lf 66528305946681) (lf 9076743914961557405704) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3087335463) (lf 6346382606463792283672) (lf 3087335463) (lf 3087335463)) (node (lf 46184589230149) (lf 9371846805035894243374) (lf 46184589230149) (lf 46184589230149)) (node (lf 6375989279) (lf 1157516373765963798) (lf 6375989279) (lf 6375989279)) (node (lf 69827243663423) (lf 1107994367903711244) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 7583703087) (lf 7527091320773662916632) (lf 7583703087) (lf 7583703087)) (node (lf 59928551661581) (lf 9371927874227233570870) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1107983375673507890) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 9076689875064563744782) (lf 3359035) (lf 3359035)))) (node (node (node (lf 927837190414786698) (lf 1144021517937393688) (lf 8707908129171172032550) (lf 927837190414786698)) (node (lf 9076653869361651925142) (lf 8855419025868775440412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804051) (lf 9298140914424935563348) (lf 14832804051) (lf 14832804051)) (node (lf 68177774944340) (lf 9076437670186895654920) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 119859250970780) (lf 8855139796094808195088) (lf 8781713137456840015942) (lf 119859250970780)) (node (lf 4228309039) (lf 9371864816135868874792) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 141300398063628) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979483) (lf 1044913185854963724) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 11342766217) (lf 7526983234382605828120) (lf 11342766217) (lf 11342766217)) (node (lf 117661167575234) (lf 9371927869829187059758) (lf 117661167575234) (lf 117661167575234)) (node (lf 778273) (lf 801731996492808225) (lf 778273) (lf 778273)) (node (lf 140203773386943) (lf 1108016358136594444) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1466419) (lf 8855337958876459368472) (lf 1466419) (lf 1466419)) (node (lf 5302181903) (lf 9298086856935755857978) (lf 5302181903) (lf 5302181903)) (node (lf 1135039063399415980) (lf 1098986072023400516) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3490125) (lf 9003083042754686468110) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1122313) (lf 3539297) (lf 8707745990788493377558) (lf 1122313)) (node (lf 12416622771) (lf 9150548914451132366872) (lf 12416622771) (lf 12416622771)) (node (lf 5436465225) (lf 7822347338732888768584) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374702) (lf 1071972170840522834) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14295670941) (lf 1135014320024813612) (lf 9002902918560800620594) (lf 14295670941)) (node (lf 16711622825) (lf 7600959365160463040542) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003799) (lf 9372063014101892137072) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440148023) (lf 9076545756577952743432) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12819095703) (lf 7379481334988652527632) (lf 12819095703) (lf 12819095703)) (node (lf 466993) (lf 7896107278036934131756) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 725162012908371982) (lf 6241869901) (lf 6241869901)) (node (lf 9372081034555501002938) (lf 1044926379994693644) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 15906250925) (lf 9150341748868272947224) (lf 15906250925) (lf 15906250925)) (node (lf 110514274869385) (lf 9371873829932193398836) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 1071947978161569825) (lf 1712289) (lf 1712289)) (node (lf 3383707) (lf 8560036925811680657422) (lf 3383707) (lf 3383707)))) (node (node (node (lf 109961364504713) (lf 3441021) (lf 9076843001849941131286) (lf 109961364504713)) (node (lf 31339772796951) (lf 7600770212876601507868) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027399313) (lf 8855365009061525962828) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279994892218925104) (lf 1157559260625666158) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118208171548823) (lf 963886881576763476) (lf 8560235113882099269700) (lf 118208171548823)) (node (lf 1126004373065261234) (lf 7600842277067709333544) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804116164759) (lf 801729253485199368) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050661371822262) (lf 9076680864566774104072) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1319065) (lf 9150512881256066826256) (lf 1319065) (lf 1319065)) (node (lf 1450145) (lf 8855256906177794457646) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 1157552657113350158) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245805) (lf 945863679390810124) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 131403519221927) (lf 9150368770466037219352) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107553869) (lf 8043681236124437119030) (lf 6107553869) (lf 6107553869)) (node (lf 136905372803241) (lf 945853789087875122) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522847) (lf 7748515294555805351950) (lf 3522847) (lf 3522847)))) (node (node (node (lf 43433863667727) (lf 1135014318145765392) (lf 9224254833649393369126) (lf 43433863667727)) (node (lf 135802102669479) (lf 8855220867485170778140) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089990970954113218) (lf 8855419053356566134862) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846348531) (lf 1098953083653816328) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671595659) (lf 7895891089861657165840) (lf 9224444001326417690692) (lf 10671595659)) (node (lf 12685058221) (lf 7896044225443127574568) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 1157562552315494408) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 9076861008551869251592) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 100067236446375) (lf 7379400274593406222360) (lf 100067236446375) (lf 100067236446375)) (node (lf 116561655931074) (lf 9371864819434403758126) (lf 116561655931074) (lf 116561655931074)) (node (lf 17114587355) (lf 882787998994300950) (lf 17114587355) (lf 17114587355)) (node (lf 115457138711704186634747966) (lf 1071972167417741324) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7583703081) (lf 8043600154838469885976) (lf 7583703081) (lf 7583703081)) (node (lf 1062970472298815684) (lf 9372080996614564446262) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68726792233005) (lf 891820489163980868) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408193) (lf 8781596013080202592270) (lf 3408193) (lf 3408193)))) (node (node (node (lf 44531361898509) (lf 878304192388087836) (lf 9003074048749571244070) (lf 44531361898509)) (node (lf 1515577) (lf 9372080982320913285148) (lf 1515577) (lf 1515577)) (node (lf 14564368581) (lf 9372081013107238862932) (lf 14564368581) (lf 14564368581)) (node (lf 139104933028083) (lf 7231799291609604079624) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1279055281669775372) (lf 6420178585559972954128) (lf 9003083073541012045894) (lf 1279055281669775372)) (node (lf 8523341855) (lf 9298140890235679752232) (lf 8523341855) (lf 8523341855)) (node (lf 8255152219) (lf 141301337702412) (lf 8255152219) (lf 8255152219)) (node (lf 69277555056698) (lf 1107963581577674764) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 128104447402121) (lf 8043492068447412797464) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 9372080992216517935150) (lf 57729259987013) (lf 57729259987013)) (node (lf 729121) (lf 882796797234806822) (lf 729121) (lf 729121)) (node (lf 9445881521099197104318) (lf 1126035154961088524) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3892740147) (lf 7600977376260437671960) (lf 3892740147) (lf 3892740147)) (node (lf 61028197523471) (lf 8855401027962940342330) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 1126007667640188996) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 9224480000436622770190) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 2751668233) (lf 3457393) (lf 9224254824853300346902) (lf 2751668233)) (node (lf 12685058227) (lf 9298140881439586730008) (lf 12685058227) (lf 12685058227)) (node (lf 7583965261) (lf 9150539933640156676168) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 1157562557281550418) (lf 1974385) (lf 1974385))) (node (node (lf 14228553884) (lf 1144021519950659638) (lf 9224317890641246437426) (lf 14228553884)) (node (lf 4228341811) (lf 9150485867354883948574) (lf 4228341811) (lf 4228341811)) (node (lf 103366625961301253300994070) (lf 141302814277665) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 567519531733008438) (lf 7748434226463977652232) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 14966841503) (lf 9297942718657935556624) (lf 14966841503) (lf 14966841503)) (node (lf 1564861) (lf 9298077842039919706156) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 747675612126429198) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 1107976775717404684) (lf 2072701) (lf 2072701))) (node (node (lf 3288719399) (lf 7379472332187444281368) (lf 3288719399) (lf 3288719399)) (node (lf 128106595147913) (lf 8855419039062914973748) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990851) (lf 1098969579348983846) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 9076545759876487626766) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1171595) (lf 3383707) (lf 8560090982201348735014) (lf 1171595)) (node (lf 34638307680279) (lf 6420223628153316507676) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033618231379) (lf 9298113888429124780108) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192074449) (lf 1157562559563251828) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117658348617879) (lf 1144031966183538774) (lf 9076743947946906239044) (lf 117658348617879)) (node (lf 4094124061) (lf 7379508369780556333096) (lf 4094124061) (lf 4094124061)) (node (lf 135804116066455) (lf 1157533965012746248) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 8707754990291166740488) (lf 2039929) (lf 2039929))) (node (node (lf 12081004712) (lf 9298140877041540218896) (lf 12081004712) (lf 12081004712)) (node (lf 1614019) (lf 9371783754641110941742) (lf 1614019) (lf 1614019)) (node (lf 6376087639) (lf 1157555955648282638) (lf 6376087639) (lf 6376087639)) (node (lf 9445872513900345131196) (lf 1098986069003108364) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 131403384938639) (lf 7379508360984463310872) (lf 131403384938639) (lf 131403384938639)) (node (lf 737358) (lf 9371864823832450269238) (lf 737358) (lf 737358)) (node (lf 136355549880488) (lf 1157552659529269298) (lf 136355549880488) (lf 136355549880488)) (node (lf 3522857) (lf 9002893891570336563214) (lf 3522857) (lf 3522857)))) (node (node (node (lf 113809185431691) (lf 878294296514854936) (lf 8781541983078813581350) (lf 113809185431691)) (node (lf 135801968418983) (lf 7379535384781250838556) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045651) (lf 9298239990318203011150) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 6124958618387998687240) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698127499) (lf 6420169578360718196752) (lf 8707809067571555745862) (lf 14698127499)) (node (lf 16980091053) (lf 7527172394363048755240) (lf 16980091053) (lf 16980091053)) (node (lf 14564384981) (lf 88520752545804) (lf 14564384981) (lf 14564384981)) (node (lf 136905641238745) (lf 9076897037348888281096) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1384489) (lf 8043483061248158040088) (lf 1384489) (lf 1384489)) (node (lf 47284235075655) (lf 9150512897748741242926) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038111) (lf 1157552657650221078) (lf 14967038111) (lf 14967038111)) (node (lf 140204578889967) (lf 1062977062656868364) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11879702673) (lf 7379535382582227583000) (lf 11879702673) (lf 11879702673)) (node (lf 129757137707204) (lf 9150485882748046737466) (lf 129757137707204) (lf 129757137707204)) (node (lf 68177036410924) (lf 945863684692525124) (lf 68177036410924) (lf 68177036410924)) (node (lf 3522881) (lf 8707908115977032499214) (lf 3522881) (lf 3522881)))) (node (node (node (lf 82209907429036952849072136) (lf 963877533110681628) (lf 7305793456577180106802) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 6862945487022662680606) (lf 3825639449) (lf 3825639449)) (node (lf 16443482325) (lf 9298239994716249522262) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028053) (lf 8707538817509052563464) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020239958028) (lf 7526983229984559317008) (lf 9224480031222948347974) (lf 10478164998020239958028)) (node (lf 17114325179) (lf 9298275998224501112872) (lf 17114325179) (lf 17114325179)) (node (lf 8255135827) (lf 141302814277644) (lf 8255135827) (lf 8255135827)) (node (lf 140204713140411) (lf 882787994900283404) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 15637881001) (lf 9371657641756916432920) (lf 15637881001) (lf 15637881001)) (node (lf 57729259986953) (lf 7527172400960118521908) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827033) (lf 891803996489564198) (lf 1827033) (lf 1827033)) (node (lf 1056893) (lf 7305586271203111387150) (lf 1056893) (lf 1056893))) (node (node (lf 133603213615283) (lf 7822347312344609701912) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405666967695) (lf 9150566947541339553850) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 1157552660871446598) (lf 69826438094895) (lf 69826438094895)) (node (lf 3473751) (lf 8560036930209727168534) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 40133852274697) (lf 3408249) (lf 9002902903167637831702) (lf 40133852274697)) (node (lf 16443154611) (lf 9372062965723380514840) (lf 16443154611) (lf 16443154611)) (node (lf 14027448525) (lf 9150548940839411433544) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913457) (lf 1157559260223012968) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47830836387863) (lf 963880284506996808) (lf 9076870038840868192306) (lf 47830836387863)) (node (lf 11585104751533025091634) (lf 8855419026968287068190) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 119311441748119) (lf 141304022384673) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775538359) (lf 9002812823478508863496) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8191210140627843072142) (lf 7896026197850478526480) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105535) (lf 9298140892434703007788) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 882794047180668942) (lf 8389369885) (lf 8389369885)) (node (lf 68727732019293) (lf 945853783786012684) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3154436111) (lf 6862972505321892069400) (lf 3154436111) (lf 3154436111)) (node (lf 119310502109321) (lf 9372062981116543303732) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 1157560355305472038) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522841) (lf 7748434229762512535566) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42334217707533) (lf 3506559) (lf 9076599816266155704358) (lf 42334217707533)) (node (lf 65424633258007) (lf 7379472334386467536924) (lf 65424633258007) (lf 65424633258007)) (node (lf 6040502355) (lf 9298140910026889052236) (lf 6040502355) (lf 6040502355)) (node (lf 9445818464107210014896) (lf 747672307484426248) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1253401) (lf 1144052856904466556) (lf 9076843027138708570180) (lf 1253401)) (node (lf 8389107765) (lf 8043591156435308150824) (lf 8389107765) (lf 8389107765)) (node (lf 9076770979996205891734) (lf 1157552656710696968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440295513) (lf 9224263824355973709832) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1368103) (lf 9372062961325334003728) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 7896107279136445759534) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 1157562552718147598) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 1044943972181000204) (lf 2089087) (lf 2089087))) (node (node (lf 1071953480082833550) (lf 8043591147639215128600) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5167947789) (lf 9371900852629469298742) (lf 5167947789) (lf 5167947789)) (node (lf 16040960235) (lf 1071954578654478386) (lf 16040960235) (lf 16040960235)) (node (lf 3506477) (lf 8560181040999756775438) (lf 3506477) (lf 3506477)))) (node (node (node (lf 113811198697611) (lf 878304192119652376) (lf 8560235097389424853030) (lf 113811198697611)) (node (lf 135802505322647) (lf 9371846795140289593372) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308438262711230532) (lf 9372081009808703979598) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727597867093) (lf 7748272096877392019464) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698373279) (lf 7600761199080276983824) (lf 8781695123058330501190) (lf 14698373279)) (node (lf 4228341815) (lf 9150485872852442087464) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 141298384551948) (lf 14564368585) (lf 14564368585)) (node (lf 9187586568371679461560) (lf 801718802353078284) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 89464347826477860678582280) (lf 6641539518842936737816) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 118211393167559) (lf 9371909855430677545006) (lf 118211393167559) (lf 118211393167559)) (node (lf 9371950412022486253726) (lf 1157559254720086038) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824383) (lf 1126027458379579404) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 16174686381) (lf 7600959361861928157208) (lf 16174686381) (lf 16174686381)) (node (lf 7449747535) (lf 9298077849736501100602) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091565) (lf 1062957275004371012) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490121) (lf 9224416950041839468558) (lf 3490121) (lf 3490121)))) (node (node (node (lf 792721505079378056) (lf 1144021518205829148) (lf 8781532982476628590642) (lf 792721505079378056)) (node (lf 12416639157) (lf 7527046288075924013086) (lf 12416639157) (lf 12416639157)) (node (lf 48934106587207) (lf 9372081014206750490710) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863572) (lf 6567788562548890320904) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1302559) (lf 8855148803294062952464) (lf 9076861049233799479378) (lf 1302559)) (node (lf 12819226783) (lf 7600842279266732589100) (lf 12819226783) (lf 12819226783)) (node (lf 16846135515) (lf 134148203487244) (lf 16846135515) (lf 16846135515)) (node (lf 140204578857179) (lf 1071939182068416524) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 376876) (lf 6862945483724127797272) (lf 376876) (lf 376876)) (node (lf 57730333745161) (lf 9298059832039456702516) (lf 57730333745161) (lf 57730333745161)) (node (lf 1810649) (lf 1157540564095877158) (lf 1810649) (lf 1810649)) (node (lf 2105597) (lf 8781325797102559870990) (lf 2105597) (lf 2105597))) (node (node (lf 133053390684339) (lf 9150512885654113337368) (lf 133053390684339) (lf 133053390684339)) (node (lf 131406606491791) (lf 9372026955618059157562) (lf 131406606491791) (lf 131406606491791)) (node (lf 69276682272814) (lf 1071965571623272518) (lf 69276682272814) (lf 69276682272814)) (node (lf 3490139) (lf 9076545764274534137878) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 106505) (lf 3473761) (lf 7305793441184017317910) (lf 106505)) (node (lf 1387141674337476658) (lf 9298113859841822457880) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 8781650092566125265038) (lf 9150503904843137646664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411798191) (lf 1157552661676752978) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 12147990681) (lf 1144021518340046878) (lf 8560181060790966075442) (lf 12147990681)) (node (lf 12416622745) (lf 9371729702649489375262) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470487) (lf 9372063002007264231514) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023543) (lf 8707610875103090622472) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613844549646) (lf 6715371526736136437776) (lf 9076897090125446414440) (lf 10551960982613844549646)) (node (lf 516129) (lf 7379535393577343860780) (lf 516129) (lf 516129)) (node (lf 1126021967399051474) (lf 137449758998540) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 138004481663163) (lf 882796790993436684) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 7315365933) (lf 7895963151853741735960) (lf 7315365933) (lf 7315365933)) (node (lf 114912455614661) (lf 9298077846437966217268) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105561) (lf 1062940778772611105) (lf 2105561) (lf 2105561)) (node (lf 3482023) (lf 7231871352502177021966) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 9076743922658138800150) (lf 110512261177481)) (node (lf 2007221) (lf 6715326497336932417564) (lf 2007221) (lf 2007221)) (node (lf 16174948557) (lf 9298276015816687157320) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991999184944) (lf 1157560360003092588) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 387339256781275159) (lf 1135019269370642508) (lf 9002902928456405270596) (lf 387339256781275159)) (node (lf 138001528610995) (lf 6641611585233067819048) (lf 138001528610995) (lf 138001528610995)) (node (lf 122609976631447) (lf 725162012505718792) (lf 122609976631447) (lf 122609976631447)) (node (lf 135805995245751) (lf 8707745983091911983112) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 270353) (lf 7822320286348798918672) (lf 270353) (lf 270353)) (node (lf 1515697) (lf 9371756733043346669614) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 1157533965415399438) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658288700) (lf 1107983372787269644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 61026049777679) (lf 7895990173451506008088) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 9371783759039157452854) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 61579698176040) (lf 1157532868319674418) (lf 61579698176040) (lf 61579698176040)) (node (lf 3490077) (lf 9076599803072016171022) (lf 3490077) (lf 3490077)))) (node (node (node (lf 25840603766799) (lf 900827137522073616) (lf 8781532975879558823974) (lf 25840603766799)) (node (lf 101717107957911) (lf 7379481341585722294300) (lf 101717107957911) (lf 101717107957911)) (node (lf 981902380739748034) (lf 9372081008709192351820) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16846332147) (lf 1044909887320064008) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416393367) (lf 6715299469142098378768) (lf 9224434994127162933316) (lf 12416393367)) (node (lf 12685107373) (lf 9371765736944066543656) (lf 12685107373) (lf 12685107373)) (node (lf 5973401673) (lf 1157559253780561928) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950943288) (lf 8781695088973470040072) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3624206375) (lf 6420169582758764707864) (lf 3624206375) (lf 3624206375)) (node (lf 117111747322053) (lf 8043699246124900122670) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 801729254424723478) (lf 8523603999) (lf 8523603999)) (node (lf 69826975227999) (lf 1126008766681628684) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3288702993) (lf 7600878297068635340824) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114897932) (lf 9298239977124063477814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 1157560356110778418) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 9224263827654508593166) (lf 3391803) (lf 3391803)))) (node (node (node (lf 927837191354318991) (lf 878288799225069596) (lf 8781695105466144456742) (lf 927837191354318991)) (node (lf 9076626847213796245654) (lf 9298239962830412316700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 9371927890719907987540) (lf 134704470319301) (lf 134704470319301)) (node (lf 68177774944308) (lf 9224011622776840503304) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 119859250954378) (lf 9150287701274697891856) (lf 9003074066341757288518) (lf 119859250954378)) (node (lf 4228309023) (lf 8855364989270316662824) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 108862456250380) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979451) (lf 1062927584632881164) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15637749927) (lf 7600770210677578252312) (lf 15637749927) (lf 15637749927)) (node (lf 117661570228418) (lf 9150666020136072118318) (lf 117661570228418) (lf 117661570228418)) (node (lf 761945) (lf 801732003941990438) (lf 761945) (lf 761945)) (node (lf 9445881521099734106334) (lf 1126030756914511884) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 32439284441139) (lf 9150485864056349065240) (lf 32439284441139) (lf 32439284441139)) (node (lf 7449862223) (lf 9371873833230728282170) (lf 7449862223) (lf 7449862223)) (node (lf 1080994218401956012) (lf 1157559257807093828) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3359055) (lf 9076870019049658892302) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1677860873) (lf 3375473) (lf 8781532967083465801750) (lf 1677860873)) (node (lf 12416622771) (lf 9298122867041077215256) (lf 12416622771) (lf 12416622771)) (node (lf 7583965263) (lf 8855365006862502707272) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913600174) (lf 1071972168693039186) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12080873624) (lf 900827139535339566) (lf 9076689894855773044786) (lf 12080873624)) (node (lf 16711622809) (lf 7822320294045380313118) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907527) (lf 9372081028500401651824) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975031351) (lf 9224119709167897591816) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14966579351) (lf 7600842263873569800208) (lf 14966579351) (lf 14966579351)) (node (lf 466977) (lf 9150485875051465343020) (lf 466977) (lf 466977)) (node (lf 8389369947) (lf 1157507577135939598) (lf 8389369947) (lf 8389369947)) (node (lf 9372081034554964132026) (lf 1062940778772611084) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15906349229) (lf 9297915701458217795608) (lf 15906349229) (lf 15906349229)) (node (lf 128107132035271) (lf 9371900851529957670964) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445732885817342951584) (lf 1071947981584711718) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440913) (lf 8707610878401625505806) (lf 3440913) (lf 3440913)))) (node (node (node (lf 109962438246537) (lf 3506557) (lf 9076870023447705403414) (lf 109962438246537)) (node (lf 65424767508531) (lf 7895918118056491204636) (lf 65424767508531) (lf 65424767508531)) (node (lf 16174948497) (lf 9298086866831360507980) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107241) (lf 1157560360137310318) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782161559) (lf 1144030866671910996) (lf 8707809066472044118084) (lf 118209782161559)) (node (lf 1548349) (lf 8855220874082240544808) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 882794046778015752) (lf 135804653068487) (lf 135804653068487)) (node (lf 1117028513516011702) (lf 9224254817156718952456) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1319057) (lf 9371873810140984098832) (lf 1319057) (lf 1319057)) (node (lf 2105521) (lf 9150404811357684154414) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 1071934784021995534) (lf 14832738461) (lf 14832738461)) (node (lf 139105067245789) (lf 1044942872669356044) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 131403519221903) (lf 9297942723055982067736) (lf 131403519221903) (lf 131403519221903)) (node (lf 6040436812) (lf 9150485880549023481910) (lf 6040436812) (lf 6040436812)) (node (lf 132506789159081) (lf 1157540564901183538) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424553) (lf 8560172033800502018062) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42884040622095) (lf 1144021517400522768) (lf 7748524314949199642662) (lf 42884040622095)) (node (lf 105015642841255) (lf 9371729701549977747484) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 9298140911126400680014) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 1107960283042775048) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550660253) (lf 5829873768000938803216) (lf 9224471022924181962820) (lf 12550660253)) (node (lf 12685058205) (lf 8043618178033072422952) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 78067540279308) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554793) (lf 9003083039456151584776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11678318759) (lf 7526974227183351070744) (lf 11678318759) (lf 11678318759)) (node (lf 116561924366530) (lf 7896134300734210031662) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967070879) (lf 891801246972297238) (lf 14967070879) (lf 14967070879)) (node (lf 115457138711704186634616894) (lf 1098993765584617484) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7583703057) (lf 9150404799263056248856) (lf 7583703057) (lf 7583703057)) (node (lf 120960239378628) (lf 7822320309438543102010) (lf 120960239378628) (lf 120960239378628)) (node (lf 68177238007884) (lf 891820487016497220) (lf 68177238007884) (lf 68177238007884)) (node (lf 3440961) (lf 9002956941965119864846) (lf 3440961) (lf 3440961)))) (node (node (node (lf 26939175854089) (lf 900827138327379996) (lf 9076861025044543668262) (lf 26939175854089)) (node (lf 3825655861) (lf 6420223629252828135454) (lf 3825655861) (lf 3825655861)) (node (lf 16443449557) (lf 8855419057754612645974) (lf 16443449557) (lf 16443449557)) (node (lf 136905641320661) (lf 7305586267904576503816) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1279072873855819788) (lf 6641539514444890226704) (lf 9076870049835984470086) (lf 1279072873855819788)) (node (lf 12819325111) (lf 9371927866530652176424) (lf 12819325111) (lf 12819325111)) (node (lf 6376087635) (lf 127550328414220) (lf 6376087635) (lf 6376087635)) (node (lf 68177976049722) (lf 1125977980355592204) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 11879653513) (lf 8855148807692109463576) (lf 11879653513) (lf 11879653513)) (node (lf 40136939708425) (lf 7379517383576880857140) (lf 40136939708425) (lf 40136939708425)) (node (lf 663585) (lf 882796795087323174) (lf 663585) (lf 663585)) (node (lf 9445881518900173848766) (lf 6124994650483552600078) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3892756531) (lf 8043699234030272217112) (lf 3892756531) (lf 3892756531)) (node (lf 100949364644900102929432590) (lf 9298122885732774887482) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 1157562556342026308) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359063) (lf 7231871356900223533078) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 4899151881) (lf 3482023) (lf 8560181045397803286550) (lf 4899151881)) (node (lf 134702859460787) (lf 9371927857734559154200) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436448785) (lf 9298113886230101524552) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946281) (lf 1157554862176436328) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116560313417880) (lf 918841538850160698) (lf 8707908135768241799218) (lf 116560313417880)) (node (lf 67624193450035) (lf 9298077834343338311710) (lf 67624193450035) (lf 67624193450035)) (node (lf 103367511432038939215151126) (lf 141303082745889) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 65978684325942) (lf 8560090965708674318344) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 105014031999119) (lf 9371729694952907980816) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564857) (lf 9371864818334892130348) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 1157516373229092878) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084845) (lf 1125991174495322124) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3288719375) (lf 7600833261072361553944) (lf 3288719375) (lf 3288719375)) (node (lf 128107132035269) (lf 9298140896832749518900) (lf 128107132035269) (lf 128107132035269)) (node (lf 16242262210) (lf 1098969577201500198) (lf 16242262210) (lf 16242262210)) (node (lf 3424537) (lf 9224119712466432475150) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1946296333) (lf 3408255) (lf 8707664934791293583398) (lf 1946296333)) (node (lf 65425170161715) (lf 7379454319987958022172) (lf 65425170161715) (lf 65425170161715)) (node (lf 49483795300435) (lf 9371900864724097204300) (lf 49483795300435) (lf 49483795300435)) (node (lf 132507192074417) (lf 1157562559697469558) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117659959230615) (lf 1135039060579942512) (lf 9224317900536851087428) (lf 117659959230615)) (node (lf 8389107771) (lf 7600869298665473605672) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 945844441561317384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393833) (lf 8781541966586139164680) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1409192) (lf 9371927853336512643088) (lf 1409192) (lf 1409192)) (node (lf 1630403) (lf 7527172397661583638574) (lf 1630403) (lf 1630403)) (node (lf 6376087631) (lf 1157559254183215118) (lf 6376087631) (lf 6376087631)) (node (lf 9445872513900345000124) (lf 1107993268392067084) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 131404458745999) (lf 7527082313574408159256) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 7896134305132256542774) (lf 1679437) (lf 1679437)) (node (lf 131957033337000) (lf 1062947379399721010) (lf 131957033337000) (lf 131957033337000)) (node (lf 3391789) (lf 9076680867865308987406) (lf 3391789) (lf 3391789)))) (node (node (node (lf 96217938927759) (lf 878296495538143256) (lf 9002902911963730853926) (lf 96217938927759)) (node (lf 135801968418967) (lf 7600896313666168111132) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135158341) (lf 9372026966613175435342) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 6567680476157833232392) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698373277) (lf 6862891436130552741904) (lf 8781596043866528170054) (lf 14698373277)) (node (lf 16980091037) (lf 7600959370658021179432) (lf 16980091037) (lf 16980091037)) (node (lf 14564384969) (lf 91262015512588) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 9224479997138087886856) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57727112241161) (lf 6198817661073102192664) (lf 57727112241161) (lf 57727112241161)) (node (lf 5235081287) (lf 9298086850338686091310) (lf 5235081287) (lf 5235081287)) (node (lf 17114587343) (lf 1157554856673509398) (lf 17114587343) (lf 17114587343)) (node (lf 140204578889951) (lf 1071984262045827084) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 16174686383) (lf 7600896311467144855576) (lf 16174686383) (lf 16174686383)) (node (lf 1062970472298815684) (lf 9371846811632964010042) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104396091627) (lf 945863682545041476) (lf 139104396091627) (lf 139104396091627)) (node (lf 3547567) (lf 8781695092272004923406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 82209907429036952849055752) (lf 981891931620196380) (lf 7748515314347014651954) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 7379454321087469649950) (lf 8120639541) (lf 8120639541)) (node (lf 16443416773) (lf 9372026971011221946454) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028021) (lf 9002686722688942260232) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1548445) (lf 7600770206279531741200) (lf 8781695129655400267858) (lf 1548445)) (node (lf 12819292335) (lf 9372062974519473537064) (lf 12819292335) (lf 12819292335)) (node (lf 12765696389844770185298) (lf 141303082745868) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 139105067229403) (lf 891795194289242124) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 15637749897) (lf 6420223625954293252120) (lf 15637749897) (lf 15637749897)) (node (lf 57730333745221) (lf 7822320306140008218676) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827025) (lf 891803994342080550) (lf 1827025) (lf 1827025)) (node (lf 1056889) (lf 7748308128972945932302) (lf 1056889) (lf 1056889))) (node (node (lf 102266796671155) (lf 7896134288639582126104) (lf 102266796671155) (lf 102266796671155)) (node (lf 131406606491847) (lf 9371927876426256826426) (lf 131406606491847) (lf 131406606491847)) (node (lf 69276749652046) (lf 1157554859894734918) (lf 69276749652046) (lf 69276749652046)) (node (lf 3359067) (lf 8707610882799672016918) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 40134926016521) (lf 3424633) (lf 9076689879462610255894) (lf 40134926016521)) (node (lf 1515701) (lf 9372080980121890029592) (lf 1515701) (lf 1515701)) (node (lf 14027448521) (lf 9298122893429356281928) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695761) (lf 1157560359734657128) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832447000599) (lf 1135017070347386952) (lf 7748524331441874059332) (lf 47832447000599)) (node (lf 12685107379) (lf 9298239963929923944478) (lf 12685107379) (lf 12685107379)) (node (lf 135804250415303) (lf 88519812939784) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672215) (lf 9076599799773481287688) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1318945) (lf 9371765723749927010320) (lf 1318945) (lf 1318945)) (node (lf 1548473) (lf 9298239971626505338924) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 1157532865903755278) (lf 14832853205) (lf 14832853205)) (node (lf 68727732019261) (lf 1044932977064558604) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7449468967) (lf 7379481339386699038744) (lf 7449468967) (lf 7449468967)) (node (lf 128106595131529) (lf 7379535399074901999670) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 1125991174495322145) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375389) (lf 8560090969007209201678) (lf 3375389) (lf 3375389)))) (node (node (node (lf 5167751181) (lf 3539327) (lf 7305793449980110340134) (lf 5167751181)) (node (lf 65425170161703) (lf 7600833263271384809500) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410953392339) (lf 9298239989218691383372) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464107209818288) (lf 801715503818178568) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10330573028833030774806) (lf 5756068777307456864272) (lf 9224416979728653418564) (lf 10330573028833030774806)) (node (lf 4094009373) (lf 7379517376979811090472) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061472918) (lf 1157554855733985288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440295481) (lf 8560235080896750436360) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 30239724216359) (lf 9372080975723843518480) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167980613) (lf 8855337970971087274030) (lf 5167980613) (lf 5167980613)) (node (lf 8523604055) (lf 747680004065992726) (lf 8523604055) (lf 8523604055)) (node (lf 69827243729007) (lf 1062958370958917644) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1071961176731410574) (lf 9371756720948718764056) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7315628109) (lf 9371909859828724056118) (lf 7315628109) (lf 7315628109)) (node (lf 16846266603) (lf 1157555958064201778) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 8707754993589701623822) (lf 3440943) (lf 3440943)))) (node (node (node (lf 113811198828687) (lf 900827138058944536) (lf 8781596026274342125606) (lf 113811198828687)) (node (lf 135801968320663) (lf 9371864809538799108124) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 8043744303011894837332) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867061) (lf 8559928836122088685576) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698373259) (lf 7822122127965194256400) (lf 9003056051943247773766) (lf 14698373259)) (node (lf 4228341807) (lf 9298059825442386935848) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 97867339808780) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302006923448) (lf 882783596853706764) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10920940896786848227336) (lf 6715326495137909162008) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 963883583378350274) (lf 8855419035764380090414) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778333) (lf 1107974029086474262) (lf 778333) (lf 778333)) (node (lf 140204578693311) (lf 1071986461069115404) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 11879653521) (lf 7822320290746845429784) (lf 11879653521) (lf 11879653521)) (node (lf 5436465167) (lf 9371864826031473524794) (lf 5436465167) (lf 5436465167)) (node (lf 132507057627309) (lf 1157554859760517188) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375437) (lf 8781713106670514438158) (lf 3375437) (lf 3375437)))) (node (node (node (lf 936836693155233928) (lf 900827138461597726) (lf 9002893911361545863218) (lf 936836693155233928)) (node (lf 12416639145) (lf 7379481342685233922078) (lf 12416639145) (lf 12416639145)) (node (lf 65426915254355) (lf 9150666044325327929434) (lf 65426915254355) (lf 65426915254355)) (node (lf 1135043461982863540) (lf 7231871349203642138632) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 34636696838159) (lf 9150296708473952649232) (lf 9003083080138081812562) (lf 34636696838159)) (node (lf 17114325167) (lf 8855220876281263800364) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356819) (lf 134151224066060) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578857147) (lf 1098960780235292684) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 475180) (lf 7379454317788934766616) (lf 475180) (lf 475180)) (node (lf 99135754527527676485877828) (lf 9371846808334429126708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810641) (lf 1044926379994693665) (lf 1810641) (lf 1810641)) (node (lf 2105593) (lf 9002686725987477143566) (lf 2105593) (lf 2105593))) (node (node (lf 133053390700723) (lf 9298086838244058185752) (lf 133053390700723) (lf 133053390700723)) (node (lf 1071978771065200838) (lf 9298276008120105762874) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140203907735759) (lf 1157555959406379078) (lf 140203907735759) (lf 140203907735759)) (node (lf 3539291) (lf 7231925400095752077334) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 565257) (lf 3490145) (lf 7748515298953851863062) (lf 565257)) (node (lf 11363716799950966136882) (lf 9371900836136794882072) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1071978770998018190) (lf 9298077857433082495048) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140203773255855) (lf 1157554860700041298) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295474329) (lf 1135014319756378152) (lf 8707755013380910923826) (lf 14295474329)) (node (lf 16711622837) (lf 7379508364282998194206) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 9372081016405773746266) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511255) (lf 8781397851398063046664) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572614550765582) (lf 7527046280379342618640) (lf 9076897092324469669996) (lf 86441664369572614550765582)) (node (lf 499769) (lf 7527172396562072010796) (lf 499769) (lf 499769)) (node (lf 1810525) (lf 141304022384652) (lf 1810525) (lf 1810525)) (node (lf 9372081034555501134042) (lf 891803990382395404) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7315234829) (lf 8043537104443686584344) (lf 7315234829) (lf 7315234829)) (node (lf 119310502125765) (lf 9371864822732938641460) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777825) (lf 1062940780182470694) (lf 1777825) (lf 1777825)) (node (lf 3514795) (lf 7305658328797149446158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 9224317875248083648534) (lf 110512261243017)) (node (lf 1499191) (lf 7379409283991684235292) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 9372062992111659581512) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991998988336) (lf 1157562559026380908) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47282624118807) (lf 1144026468625399884) (lf 9076689904751377694788) (lf 47282624118807)) (node (lf 16845889723) (lf 6715398561528040243240) (lf 16845889723) (lf 16845889723)) (node (lf 135804116164807) (lf 747672307484598280) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 8781532959386884407304) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319071) (lf 9371846788543219826704) (lf 1319071) (lf 1319071)) (node (lf 1515681) (lf 7600878309163263246382) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 945833992576573454) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672121417788) (lf 1125997771565187084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 91277957943850287122137102) (lf 8043564126041450856472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443769480) (lf 7822320307239519846454) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 65977744687144) (lf 891810593559330866) (lf 65977744687144) (lf 65977744687144)) (node (lf 3359007) (lf 9224173755661961019406) (lf 3359007) (lf 3359007)))) (node (node (node (lf 43432789811215) (lf 918841536031588368) (lf 9002893904764476096550) (lf 43432789811215)) (node (lf 135802102669491) (lf 7600842270470639566876) (lf 135802102669491) (lf 135802102669491)) (node (lf 1089988771796639938) (lf 8855401038958056620110) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16443662547) (lf 1062924286097981448) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563877015) (lf 6862873421732043227152) (lf 9003083072441500418116) (lf 14563877015)) (node (lf 12685107357) (lf 7379535391378320605224) (lf 12685107357) (lf 12685107357)) (node (lf 8120901719) (lf 1107974028146950152) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 9076842994153359736840) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3624255527) (lf 6715317487938654404632) (lf 3624255527) (lf 3624255527)) (node (lf 954875284611965122) (lf 8855355985369596788782) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070935) (lf 1157522970835828758) (lf 14967070935) (lf 14967070935)) (node (lf 69826975227967) (lf 1044950569250865164) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 7583703085) (lf 7822239225953552613400) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323589) (lf 9372026953419035902006) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930605) (lf 1157562555134066738) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 8560235084195285319694) (lf 3506491) (lf 3506491)))) (node (node (node (lf 927837191354310794) (lf 878296495806578716) (lf 9003056034351061729318) (lf 927837191354310794)) (node (lf 9076653869361651826838) (lf 9372026939125384740892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 9372026969911710318676) (lf 14295916741) (lf 14295916741)) (node (lf 65978550091828) (lf 6124994647185017716744) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 119859250970762) (lf 9371648630159615164432) (lf 9076861042636729712710) (lf 119859250970762)) (node (lf 8523341879) (lf 9150512894450206359592) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 141300532297740) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 1071934784021839884) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 97318121824393) (lf 7822131139562495524888) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 9298239972726016966702) (lf 1646665) (lf 1646665)) (node (lf 761889) (lf 1157522971909570598) (lf 761889) (lf 761889)) (node (lf 9445881521099734106302) (lf 1108019656671526924) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31889461510195) (lf 9298059816646293913624) (lf 31889461510195) (lf 31889461510195)) (node (lf 6375989263) (lf 8855392020763685584954) (lf 6375989263) (lf 6375989263)) (node (lf 1135037413930401964) (lf 1157560357318737988) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3457359) (lf 9224443971639603740686) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 2751602697) (lf 3408241) (lf 9002893895968383074326) (lf 2751602697)) (node (lf 134702591025331) (lf 9371909843336049639448) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465169) (lf 9150512912042392404040) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788145326) (lf 1157555960211685458) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14228357272) (lf 918841538044854318) (lf 9224263847445717893170) (lf 14228357272)) (node (lf 1531963) (lf 7896107270340352737310) (lf 1531963) (lf 1531963)) (node (lf 65427317907479) (lf 9372081032898448162936) (lf 65427317907479) (lf 65427317907479)) (node (lf 69277286588502) (lf 7231925392399170682888) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 12819095695) (lf 8855220860888101011472) (lf 12819095695) (lf 12819095695)) (node (lf 401441) (lf 7600977387255553949740) (lf 401441) (lf 401441)) (node (lf 6241869853) (lf 747675606019481614) (lf 6241869853) (lf 6241869853)) (node (lf 9298289549712696230074) (lf 1071947978161569804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 129754989985965) (lf 9371702677753190219800) (lf 129754989985965) (lf 129754989985965)) (node (lf 128107668906183) (lf 8043744285419708792884) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990891) (lf 1157555957258895398) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8781397854696597929998) (lf 3457297) (lf 3457297)))) (node (node (node (lf 109962438312073) (lf 3539325) (lf 7231925408891845099558) (lf 109962438312073)) (node (lf 65424767508519) (lf 8855148809891132719132) (lf 65424767508519) (lf 65424767508519)) (node (lf 8855378520966094717072) (lf 9371873843126332932172) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192107217) (lf 1157562559160598638) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118209782210711) (lf 1117010368419266646) (lf 8781596042767016542276) (lf 118209782210711)) (node (lf 4094124085) (lf 9150368779262130241576) (lf 4094124085) (lf 4094124085)) (node (lf 122609976533143) (lf 1157532865501102088) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050661371592886) (lf 7748524298456525225992) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12148121769) (lf 9298113855443775946768) (lf 12148121769) (lf 12148121769)) (node (lf 2105505) (lf 7600896323561772761134) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 1071945231530573838) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245757) (lf 1062957271447273484) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105015105872015) (lf 9371729699350954491928) (lf 105015105872015) (lf 105015105872015)) (node (lf 639052) (lf 9371846809433940754486) (lf 639052) (lf 639052)) (node (lf 136904835670185) (lf 1044932977064558625) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457321) (lf 8707745986390446866446) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42884040736783) (lf 878287699444989976) (lf 8560181054193896308774) (lf 42884040736783)) (node (lf 105015642841239) (lf 7896026204447548293148) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972369477) (lf 9371927887421373104206) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 1125974681820692488) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698143901) (lf 6198808649475800924176) (lf 9224480030123436720196) (lf 14698143901)) (node (lf 16980091061) (lf 9297996775047603634216) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 88520215609356) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554777) (lf 9076870015751124008968) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12215189671) (lf 7600761203478323494936) (lf 12215189671) (lf 12215189671)) (node (lf 1630279) (lf 8043708253324154880046) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 945844442500841494) (lf 14967038159) (lf 14967038159)) (node (lf 115457138711704186097745982) (lf 1108000964973576204) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11879702701) (lf 9297978751853001097240) (lf 11879702701) (lf 11879702701)) (node (lf 129756332400836) (lf 7896107285733515526202) (lf 129756332400836) (lf 129756332400836)) (node (lf 68177238007852) (lf 1157533969039278148) (lf 68177238007852) (lf 68177238007852)) (node (lf 3473729) (lf 9076743918260092289038) (lf 3473729) (lf 3473729)))) (node (node (node (lf 44531361898505) (lf 927848736091652124) (lf 9003083055948826001446) (lf 44531361898505)) (node (lf 3825655849) (lf 6641584558137745408030) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206597) (lf 9298140915524447191126) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320629) (lf 7748308125674411048968) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1279072875734892573) (lf 6862900443329807499280) (lf 9224444002425929318470) (lf 1279072875734892573)) (node (lf 12819325103) (lf 9298239969427482083368) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195859) (lf 127554154201100) (lf 67626341195859) (lf 67626341195859)) (node (lf 69277487677498) (lf 747680004065902604) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 15637815465) (lf 9150296712871999160344) (lf 15637815465) (lf 15637815465)) (node (lf 57729796874311) (lf 7527091336166825705524) (lf 57729796874311) (lf 57729796874311)) (node (lf 106390194915959185433296928) (lf 1157532867514368038) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 2105473) (lf 6567716508253387145230) (lf 2105473) (lf 2105473))) (node (node (lf 102816619602099) (lf 9298077831044803428376) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967751) (lf 9371909862027747311674) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574767) (lf 1044943972181000225) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408215) (lf 7305658333195195957270) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 4899282953) (lf 3506545) (lf 8707754997987748134934) (lf 4899282953)) (node (lf 1482931) (lf 9298239960631389061144) (lf 1482931) (lf 1482931)) (node (lf 7583965257) (lf 9371900862525073948744) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 1071984262045827105) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 918844288233209928) (lf 8781713126461723738162) (lf 1237015)) (node (lf 8254906427) (lf 9371873817837565493278) (lf 8254906427) (lf 8254906427)) (node (lf 103367511432038939215052822) (lf 141303216980001) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69277219209270) (lf 8707664918298619166728) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 122606218043535) (lf 9371756716550672252944) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564849) (lf 8855364991469339918380) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 801729253887852558) (lf 8389369933) (lf 8389369933)) (node (lf 68727732084829) (lf 882803388063301644) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 7449485359) (lf 6641611576436974796824) (lf 7449485359) (lf 7449485359)) (node (lf 114912455598217) (lf 9371927873127721943092) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1157559255793827878) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 7231925395697705566222) (lf 3473689) (lf 3473689)))) (node (node (node (lf 24740957921293) (lf 3441023) (lf 8781451911086266007590) (lf 24740957921293)) (node (lf 30239992635415) (lf 7600815248872875294748) (lf 30239992635415) (lf 30239992635415)) (node (lf 5772050515) (lf 9298122895628379537484) (lf 5772050515) (lf 5772050515)) (node (lf 132507057856689) (lf 639585914816921608) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870386419859607) (lf 1144046259834699888) (lf 8707908145663846449220) (lf 963870386419859607)) (node (lf 4094074925) (lf 7822230227550390878248) (lf 4094074925) (lf 4094074925)) (node (lf 8191327264458147414166) (lf 1157540562082611208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393817) (lf 9002902895471056437256) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1474728) (lf 9298239956233342550032) (lf 1474728) (lf 1474728)) (node (lf 1728707) (lf 7600959373956556062766) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 1157560353694859278) (lf 8523604059) (lf 8523604059)) (node (lf 9445872513899808129212) (lf 1126007667169984524) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 855780697969049742) (lf 7600869289869380583448) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7315529805) (lf 8043708257722201391158) (lf 7315529805) (lf 7315529805)) (node (lf 136355079848104) (lf 1157554858552557618) (lf 136355079848104) (lf 136355079848104)) (node (lf 3440941) (lf 9224254820455253835790) (lf 3440941) (lf 3440941)))) (node (node (node (lf 113811198713999) (lf 878297595049787416) (lf 9076689888258703278118) (lf 113811198713999)) (node (lf 105015642742935) (lf 7896044218846057807900) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544200349672429731908) (lf 9298276019115222040654) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9224480056519836713138) (lf 7231763262812585050120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550660235) (lf 7379400270195359711248) (lf 9076743949046417866822) (lf 12550660235)) (node (lf 9298010295745849426076) (lf 7822320299542938452008) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885015) (lf 91270269943820) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 675618010907656204) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 57728185999369) (lf 6346391613663047041048) (lf 57728185999369) (lf 57728185999369)) (node (lf 5771952199) (lf 9371873826633658515502) (lf 5771952199) (lf 5771952199)) (node (lf 14966972575) (lf 1071945232067444758) (lf 14966972575) (lf 14966972575)) (node (lf 140204578889919) (lf 1099005860212703244) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11879686313) (lf 7896044216647034552344) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 8043699252721969889338) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 1157540566109143108) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408201) (lf 9003056021156922195982) (lf 3408201) (lf 3408201)))) (node (node (node (lf 97316511015049) (lf 1080971123422527516) (lf 8560172053591711318066) (lf 97316511015049)) (node (lf 8120639529) (lf 9150341752166807830558) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 9298276023513268551766) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 9076473698983914684424) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1810589) (lf 7822131135164449013776) (lf 9076843034835289964626) (lf 1810589)) (node (lf 12819292319) (lf 9372080988917983051816) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 130849265950732) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067229371) (lf 945838390622994444) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 8560118009301034123400) (lf 6641584554839210524696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 7896107282434980642868) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105567) (lf 1157533967026012198) (lf 2105567) (lf 2105567)) (node (lf 1056881) (lf 8559964868217642598414) (lf 1056881) (lf 1056881))) (node (node (lf 1089973376620331187) (lf 8043708241229526974488) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 122609439662223) (lf 9150666026733141884986) (lf 122609439662223) (lf 122609439662223)) (node (lf 69276749652014) (lf 1071965570347876385) (lf 69276749652014) (lf 69276749652014)) (node (lf 3391835) (lf 8781397859094644441110) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 324281165013975049) (lf 3449251) (lf 9224263832052555104278) (lf 324281165013975049)) (node (lf 16443187381) (lf 6198817663272125448220) (lf 16443187381) (lf 16443187381)) (node (lf 16174948559) (lf 9371909869724328706120) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695729) (lf 1157562558757945448) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447049751) (lf 1144024269602144328) (lf 8560181070686570725444) (lf 47832447049751)) (node (lf 138001394393267) (lf 9372026940224896368670) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311441649815) (lf 141296371073032) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672183) (lf 7305793433487435923464) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270367) (lf 9297996761853464100880) (lf 270367) (lf 270367)) (node (lf 1548465) (lf 9372026947921477763116) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 891790796242821134) (lf 14832853197) (lf 14832853197)) (node (lf 68727731888189) (lf 1062947375842476044) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 4228243471) (lf 7527055291976643887128) (lf 4228243471) (lf 4228243471)) (node (lf 8560262142083443769540) (lf 8043618185729653817398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 1157562554328760358) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391773) (lf 8707664921597154050062) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217805837) (lf 878287698908119056) (lf 7748515307749944885286) (lf 42334217805837)) (node (lf 65425170161687) (lf 7895981168451274506268) (lf 65425170161687) (lf 65425170161687)) (node (lf 133605092925651) (lf 9372026965513663807564) (lf 133605092925651) (lf 133605092925651)) (node (lf 9445818464106941382832) (lf 882780298318807048) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107210760) (lf 5829855753602429288464) (lf 8781713136357328388164) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 7822239234749645635624) (lf 8389107757) (lf 8389107757)) (node (lf 9076798001593970114710) (lf 1071931485487112200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 8781596009781667708936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29689901285415) (lf 5829873772398985314328) (lf 29689901285415) (lf 29689901285415)) (node (lf 5704851525) (lf 9150485876150976970798) (lf 5704851525) (lf 5704851525)) (node (lf 6376054815) (lf 747686058896179222) (lf 6376054815) (lf 6376054815)) (node (lf 69827243728959) (lf 1071965570347876364) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 8781505959783715618958) (lf 6863008534118911098904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241755149) (lf 9150566945342316298294) (lf 6241755149) (lf 6241755149)) (node (lf 16846282987) (lf 1098976176418750514) (lf 16846282987) (lf 16846282987)) (node (lf 3391797) (lf 8781541969884674048014) (lf 3391797) (lf 3391797)))) (node (node (node (lf 783713206245908618) (lf 918841536568459288) (lf 9002956955159259398182) (lf 783713206245908618)) (node (lf 7010591510958326464662) (lf 9371900838335818137628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368595) (lf 9298122900026426048596) (lf 14564368595) (lf 14564368595)) (node (lf 66528305913909) (lf 8781289765007005958152) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102265185861770) (lf 7895909104260166680592) (lf 9076843028238220197958) (lf 102265185861770)) (node (lf 4228341791) (lf 9371846801737359360040) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 141299189956620) (lf 14564368537) (lf 14564368537)) (node (lf 9445854496202495295672) (lf 891790796242665484) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11879653543) (lf 6862900447727854010392) (lf 11879653543) (lf 11879653543)) (node (lf 963883583378350274) (lf 9150566940944269787182) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778329) (lf 1157560354231730198) (lf 778329) (lf 778329)) (node (lf 140204310388959) (lf 1108015258624950284) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 16174686377) (lf 7896107267041817853976) (lf 16174686377) (lf 16174686377)) (node (lf 6375989319) (lf 8043708259921224646714) (lf 6375989319) (lf 6375989319)) (node (lf 139104127393965) (lf 1071964474259128388) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391821) (lf 9076861011850404134926) (lf 3391821) (lf 3391821)))) (node (node (node (lf 936845490254913678) (lf 918841536971112478) (lf 9076680887656518287410) (lf 936845490254913678)) (node (lf 12416639129) (lf 7600842271570151194654) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 9298239996915272777818) (lf 48934106587159) (lf 48934106587159)) (node (lf 1117027414004367540) (lf 7305658325498614562824) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 52228882882575) (lf 9297870661063897497616) (lf 9076870056433054236754) (lf 52228882882575)) (node (lf 17114325151) (lf 9297942734051098345516) (lf 17114325151) (lf 17114325151)) (node (lf 14967070931) (lf 141303619682316) (lf 14967070931) (lf 14967070931)) (node (lf 140204578791611) (lf 1107967979624251404) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 475182) (lf 7527028270378879615000) (lf 475182) (lf 475182)) (node (lf 99135164195684672269221896) (lf 7822338320538517733428) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105565) (lf 1044926383820439590) (lf 2105565) (lf 2105565)) (node (lf 2105585) (lf 9076473702282449567758) (lf 2105585) (lf 2105585))) (node (node (lf 1482805) (lf 9371873814539030609944) (lf 1482805) (lf 1482805)) (node (lf 999913480378695822) (lf 9372062984415078187066) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140203907735727) (lf 1157559257941311558) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375457) (lf 7305712376390724501526) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p35532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15642a9854d0aee15c42988205001a003c0378125000e001456482131282263c4c389850ee2143c56380ed13061e743cf878b0f021fd4400856f08fe131c27a898b0dc21ba4371867712f6263416187348427025c0218127023615642ab85530aea15cc1028011001a002c1098ab78ee22c3455c89e88427010c04b8127023615dc56485590aae154c2a68531040a0044006806d024a00140058ba9156e46c41098baa956f2f44005800500da00340088097040a2b245d48043024e046c2bb85590aae154c2a685750ae614c45ba91850016039410b800104be05a455b4b75a31604948c281d1235a469c4ca91ab057a03ac3ce879f0f161e0441887cb16e94616110833097a3002c002806d001a004404b820515922ea40218127023615dc2ac85570aa615342ba85730a6204945e88ab92362084e0e88abb04260cc25e8cbab179b16bc8cb86dd0cde1ac25d5c9df129627844f489d313821a3428782e10dd203b43a691b90f392ea60218127023615642ab85530aee15d42b98531024a0b0c19881d703a246c48d691a71572265415e80eb0f3a1e7c3c5878110621f2c5ba91ab03de098c1558ba78c961aa25bac2e7235e456c18881a304e226aa4cac9910092265255cc5af074e0cd455c4b0d8ee21dd450d4acb8f12202a564c20501192b0e0db8165156d2b063398734957f1dc43dc4abb8292097a55cc5af156f0d941d347b9938226cc8e489d2840b049c04b8011001e01b403781250086001c002800b0f7209ac18a8325050a0a2413f828d023615342a985570ab22c3410280cd010e2adc55c91c915862b045638abe95732b2c5668ac715912ade55d8ab7158e2ae2102c00f161a01b40218005040a2d060a781b6961b1dc43ba8af496131e0c40e4ab581da2a9e2b7879f10522002102c125156a2c2415c80eb0f3e1e843c087830f961f04188820504662b141748aa6961328dc0248a32956b2a940248ab48f73049c04b916b098215cc2bd858509be138c27284d902360b6417882f705f60bfc3dc80cf010a2c245858b0d0ee21dd46134b0d961a14248e38b7723462ea2586cb7923462eaa585cc1316ea2e9c3ba91a296132f4c3ba8bcd179e2f44563c509238d1ee616c87b9158e2b6c55e8a3505661dd41388b05a30a03aa3dcc0930f722914529812f02f228ea3dcc313160a03ac3cf87a10f461e043c1878510021fac3dc812f044a2c2428a845708b6473c58581890b8605e439c8b3f0cb62d02585cb0b239a2c328e7cbcf17a647363ba847e96132c245e6817916712c1615982bd025e2c128e5c5070a4614a44b58967238f14cc8e351c985b6468a11fc77504121efc3c087cb10360c4411f86c6a38f130c219856f08ae471640091c390521fa2403c787100e15ba8e0c2ef12be0b6417a82fd12ba25cc8dfc77123451eee28885c90f751f8e2b983fe8f6f1dec3be877f12e225bc4b68513057e196c26585c708b606243f5881f0f6d1eee0c483c50f7620243f151bd8622456c8ddc7c9237320cc41851b78ede1de43bd877d12e625c44b782e9236b0aec13a91b38cba46928d8c99d0092276a8d7c6890d1a282a8d1c2af04da079418891a3040946b64d7804913fd46ae4cc8049138946a64cb8049136d469e4a28049129d4696104831123471efc41487ca94f31dd422d87e90f02200440d856f091e1b1a0cfc1d703a229e48bc82b704121efc3c087cb033e0c428d0c4e10db9467e2de85e6a337136c4ab8851044a466c0b286df12de467479983a507523cb42be841d0d6a11dc1b284a71e69467615e8471068a258c28c80f30f461e143dc81890b86172c39c8970a337255c78281771e2a0d142d6896312da17248ca8f0c854b0a9412691998ca607f28cbc5af0dbd46562de85e4a32704ac8b585850661464640f87c0a31f192c2ca518d850602328c5c2cb03ae0cc28c4c5bd0b29461e4ea8049133529ce539828912bd46163d283110f0e1f428c1c1b10eb618428c0c98d22da2b728bfc75b0c1545f610e917b82c204da8bac08d22ea024a8bcca7d22da25628aac33322a945de0c0817aa2eb137c8b55173842e02328b8c333000545be2df9168a2db04ac27180c8a2d704ac06451698ca616523a8c64f1a02085c049808d026e137c14480c8890b1dc429e875088ff121423f856ea2cf1d4c358516590661f0a8b1c241014145862df8594a2bf0cd41ae515d8ee215043a8515b8ee21d428acc8290f3d455e3b987770b9d45562338448a2a715bc3fa88330ffd454641987ec8fcb20cc3f2514f842e07d28a6c2250271452e3568f24a2931dfc3bd877918b617bc62951478ef62bfc5a451458b120cbc196807ea287066c0bf514187ae0eca89fc3e3076544f63bf877d0b620d9c1aa513b86ce0dac1a48de6a27316fc89bc77f0ef2182289ac48706b144ce22a8438a26319740f5512f833a05ea896c1a5028d44ae71683e11c0144a611b81e6a24f08dc6af5125847207b2891c77d0ef611a433d5121866e119c1a6511f876a0ec288bc68d16d12bfe3bf877b222e2bfa88ec3b90761446e3be8779094e1aa288cc5890aee12a41b280b90806016602c8002a22f1dfc3bd85c90b962d9a57fcaff0b8a2bf288ac77d0ef6444e10d867ca22337fc1f08e2a84ab1aa412a84b6a21f16442c784a9089544360ce8e18a217105c0e5859d0c51) (ReplayFast.packedGroup 6 0xc6402182a305da0bcc1af8ab70b5a16bc0b28cdf1e2e08dc7824cdf883a11c41c487510802153c30586af0b1e337c11d82371e25337e8e9914a976b023c06f82ef23521bee5da8ac08def0ccc2a48ac90ea11b6e8a782f1019e00440068043000e0014005808f09b646140e886f701c6037c28e8001036e06f40a486fb0c0a15241108225042e05948dd859508ce141432586db23a20cc466f8cff1a0646b467951d199ba33f46808cef235b08ec35a89cc8df7023c04b80430df52b0e2a3858c8df707440de851d09b608848dd91b108ce14142df85950c961bec25c860908522b0a37bc1d1000a04bc003828f058646ec1998345036e06f410b86f7055618142ca864b23a20cc466f91ad1a05474666e8d01235b08ec0f646f78586085c0b282ab0b7e165437e86f70c12179c320c77f085219028c2c08f012e010c5da8ac123a2038c06f8001230a152428e8221042e46ec23391ad0a0947460478097008646a400091d1230b0cb4195841d09b6025c0218225042e057c0b7919704be0ea41d3835f08e20d6c3a885550d5e461411d91d384823c0a8e8c2c3236246ec10b91ad055546ee6708ce3066146c62bb8579066146b620e840307fe16fc1c48595156e192c13151ab868a14941e651a9883a136c55c9187a2e20e828a7c2f1011944a62a4841d06360c6428f858d08060ffc1c781b102ed2f463bf8640976b012402391789593147428f834c957f0bf417782f5157d2b064b2804513412a2e3e58310933306440bd413f846e04fa4cac6150bf11f762c786a88463027c4e240eb83a20af4075879d0f3e1e2c3c088310f9606dc0de81490bd6181c4e089e90ee2456c11883108ea310745e8858c86bf2574022899885e3033c04b80110086001c002800b22d615cc2c184df09c6139426c875105e20d7c560899486bf024c10982ef05ea037c357800106be085c1a58f171e6a3ca411d849107c62ed2178c00b012e45ac26c84e309be160c2b980cf0022010c04982f103a2084c54580df051e1f74560c33507fd1f760ff8007000a057c10b834b1e2e44a478242f1a2d6137c1784751812e45ac26c84e30b0615cc02187dd0ea20bcc54580de8ea345ac26c84e30b0615cc3a88a8b800226523a8d16b09be024c26c84e50b0a15cc07080df0e020b0c3b486850ea21ab453ec1ef05551d463a882aa932b0d8c1ff47dd812e45ac27184df0426074417e82f1a32608ae11080928427084c024804714f9084e5458045166d0816199834a819f025c008800d001e01b403781250086001c002800b024e0814067826b062a046c298854d0aa6156410980cd019608ac4c78987130a25ec3b882e10dd20bc4140827b131625dc34382af0f871d3423fd1bb06210bc64c78771130a2b1c4c189792392022c4bb422b824a0a0c13e8abf000615d42b98333066a0e82109c0970086049c18a811b0ab2154c2a685710a620ca418e8125231a25044c78987130a1dc42878ac701da260c3ce879f0f161e043fa88010ade11fc26384f513161b843718ac11319033e102800d001e08ac06788530196000a067c22b04260bfc17d82f705e20c6c16c8205024e0044006806d00de04940218007000a1f0c2ab80cb019e26544f489d3133a270455f89e10ee21ba429b80f70fba163456489e50d1209c43a688310f161f2418882b113252b2626e84d713ba2b1c4ef47dd8a6e1dc420f841b13c627642f7850b0e9e20c43c587dd078a17244c9c12f1325265620e8ab907fd1f0e1098113001a081410982fb024a01b4178918705ee46ac17f91ad0ee247248d480112362002c18b822b0636049c00380050196033c3e184d509c246bc35784db09aa461c79a8333070e04bc2228f43132a3d3c244817913491f0e8d691ab0f862b248a791d108461a248d351d197521aaa8d3c08b1e6a458e199834c959303dc2c647c38b5e2ada115c21305fe0bec17b82f106360b64102812700220034007806d024a0014564897d1282263c4bd897912ea1dc4159804901d626043ce879f0aae10743c587810f861f2c18882710456262c14d84e10dd21b942c689870a422632564c21305fe0bec17b82f106360c5c18982d9040a03ec008800d00da04940218005159247348d3855722c5469e17f82fb05ee0bc418d82d9234d47364a589e913a627043b882b301d61e743cf878b0f021f0c3e5831104e208ac4f2829b0dc21ba437289e113ce19d42908734a2c7002c8e69162a39f190c35551cd883a2adc1ff85af06b61aba8b1c41d001a001c002800b156e0ffc1c481511e6a458c78251a7824a46ac8d891ad230e469c3b882b301d61e7c3c087cb062209c48a784e1044a465a8a7c9fb009226aa55fcabf13d12f461c383fe95730cd40014ab782a205da109c205024e025c008800d001e01b403781250086001c002800b023615cc2ba85770a9a154c2ab85590426032c0668ab71572263c4c389850ee22b1c045898295730b34198809703a246c48a78ab917a207c4354826702d2000c8e3c335074d462e2e08594a29f07448d691ab179a46bc8a786af230b3c9411b815f1e252ade55b885300052eae1338b758c9e07ea55bcab7024a2dd48d887b917562aea5bac12515722dd40e891a9230e47248d58bab17a3098c5d486a8975707ec5d4c59300052dd607a83308427025c02181270236)) (q (ReplayFast.packedGroup 6 0x15043b884230852258c4b685110bda26c62b7915b135346e43ff47b790a2049402186fb0f6e135427084db12d225bc4b38775158e25ac42cc0d300051ede20e867312d221644b787750116259c563896b047e1edc4cdc12f12ad216620e877d232e19dc11f867512ce25ac4b88773158d1ed63bc86af1a050ae64b78775083a08fc4b58ac70116259a11fc1291361062620e81290efa16bc8cb8bcd0cee0ea42aa834d0a5a1632027c00b000a001c037806d001a004406780eb01da0494021804f01fa03fc0238189057213042c284d509c2136c4cd8231132e074409487b51392282c500826d0eea197c8e4823f13ae0ab455b47b583a204a404f89cd138e1dd413a89a90cbe2b1c1988a791396144489489c2846327d44cb82308573074404b88590f6a107415c8991132e26da4c8c54f06b6264419b84b6936f04a44db89c914161dd48e489d7058e0bbc19887790d5e283c4e7c6891a0526de04f89cd135226dc3bc89d10d5e26fe3438d02936f04a419882fd05de27444df8687055e272c4d8c523176926a613a8775055a0b5418889cf0f9619744cfc7810f7e082215cc41d0b5e471c15c47b583a204a44cb89c504da267c54789fb0eea47244ea82c706621dec3da89fc933f0bf417789ff237e275242cc09710b226dc4c8899b9372027c4d8899785ea2a924c8c41d0a9e0d6c25b84bd080a19343028594857307443be85af232e2a3c54386dd0c860bf417a86b0831301140948097024a010c37d8997083a062426085730af6161426a84e109b626944d589a304ea197c53c8511133e0ade3a883cc8313107402280ff01fa049402182b913561dd413a8673134a027c1af82b703121dec4d687b5857646ca0c4c1290312163215bc5230a52269c56389a28313131c13a87750a9215544d389af0d0e0abc4cd8a8d03ae077c4c889a9056e0c443e487cb0f9a1e2c3c0878310621ed440e915b03122a2630a86c8855f09d43ba82ae8ce710742a7835b07fd0ae620e804510ae03fc07e8129024a010c3be85af232e2a1c36e83a90cb22694342809f0dee0d7c4d3869f135e1dc456389a30ce62a244d6404f80160014003806f00da003400880cf01d603b4092804312b60ae40c881d123822a944ae804f151e25ba027c0eb019e003403681251522013a552c1d1152705240db4a9184ea1dd409491c912be0b1c19887790ef61dfc4b9897112da0b9c34482bb0bda11fc8ae4a8f82521df419882d102710ae604b81250df60ae48bc4a89857614343718a6d8e9a1c943e1c8311066209215cc2b909b6024215cc12912b646dc15c896f0eea10744288a8712d229b43e191cb0b191f0e13a87750a6215242aa896b12e61a1c1748a89151a257c157c2af0dd21f0a546c129058e0bb41984a8985d209d43ba81d703be255c4b682b70bde46f2543c41d0252153c1ad858d074214a453bc52d069929b64ad8129236e0ae44b7877512ba47244af8275083a25a42638a6d12ce197c53c8ac70a0e2ed44b54a6d92de25744b4868b083a04a4294858d0aaa1abc4a5c0d1111b45c479a42b9883a13842d791970752067e23a809081db025c092916b22da021404384c10af6160c27284d901da011407e819f03a2252c4a082b9111a09b413a8bac92830bd40a48bab1575223615c888d12821dd460d809f1759252e16382ef232525068d18b0b055e2eb432f91a4911b2e7404f8bce85732db404f8b76833f049459c8b3b111a2c8c59f865f04ea29e42888b3506960f32076c09722d613642728087010a45b45478a8d150e2a4c32f80f504ea1dd40cf8ac723262a4416c80d515120abc8d240eb819e0044006800f00da049400280eb04d603b415c897d14ea28d4142828d01fa2acc55a8ada857309ac1418289051626cc4b0894b19be2792076c0eb064a0c5413580cf001a003c0368125008600140768a6d12aa250402280fd008e25d44c08a71160a0ae44bb827b168129c620e8329064a1dc43ba8777131e262c4c4860714df16a431f4a6d84d6010c142827f051a29b41928315168129b60928a6d008a03f45528a33156a2aba536ca1f14de29dc5388a6d05721dd41718b0499bf03f455ac2b90eea2c1228ac049008e2562076c0eb05124632075c0cf012e0044006800f00de0494002800b01d603b44be8a75146a45ac07f84c109be139456b8adb0a2a1dd455a40ed81d6033c04b800d001e01bc0928007000a002c8b68955008a011c4ba80ed13012ade17783308fc319142ca40ed883a025c8b68941011a023c8d5897f0a3203b43d187850fc20f142e186db844204d4178c1cf031d04fe1a283a081d7033c008800d00da0494021800505e204fc4b0804501fa03fc023899d13b6252c04680eb06260c6c17e82ef05ea4732075c0eb132504fe36d831b06320bc40678011001a001c002800b011e136c55b82ef01c6147409f841d176b15242c6413f85e2023c06786db00160014003800d0022025c8a78bb5156e0bbc071851d05ea0644097800109b60c6c18c83170626003c0368225042e337c78b8477027e10f4782816506ca0e9266fc225024a337c2a3914b127e46744ab4cdf88ce147426d8097024a16342828395070a1b840bb84b70276337c8a5c047138a027c4fa4cdfa33624fa55bc4db06360c6404b86fb083a2adc07185490a3a163255bc3170636) (ReplayFast.packedGroup 6 0x1efc41387cd040e1ca439183110a36143414a8a51178603545d2495b8ef21df45e484d104f21dfc5e38419039a049432c877b17962eec28980c10f261e543c087830fd21e3422d800900e925563bf877b0bae17842f18779178e1df45e48599175e166c5628345129704bc34148538efe1df43bd85890b6616c409791ab0bd1175e2e187790efa2f243bd8bcb0ede214c5b881390cba0aec13a85d704122ecc3e085170f0620ac394485390a616f43bc877d17921dfc5e3877b17961624191831b042e0aac5d287b90cb62eec4a591ab0bd204bc56285b30b3622324a5c77906360c8c1558ba50efa2f243bf8bc7175e16c42cc888d9b660a6470f48538b1e1f7e3be877b044a19f23eec2ab17491eee23a867a8f7338cc14c8dc08f6f0c8c18d865105551bee32982a903f919ce710819d1b11148e70183e11c5d0f16324911486bf00cc07342b98efe1dec2dd85e0856f1dfc3be87790fba1822158c6ab1c490abe11b814684d712a407e423f8066000a118c7790aaa163209fc5ab0dbd04c62878533019d03fe3ba84c70a6615ba07ec33506c903ae211813e819f2a9c079406d8aee0ffa027c011001a003c036806f024a010c00380050016033c0758129009e09ac19480ed026225544be804501fa03fc0238975130229c420e823f130608c426085730af6135427089851316027c4bc827b12ee197c53c8511056e25fa11fc41d10a60ca4094852909b6163411f85550a9e261c4c78985013e25e4140827b131625dc34382af031225ea098c04302620c9418a8161036d06260688002826309f407680430a2a0d7c5608131008a027c4ce8673134904c60768515158209f41af828b05060ca4092896112b625bc3ba91c914e604c44b3818909aa25a456380d512d5062620e8851150e08fc4b48ac712d504c628a8ac1083a214413e835f05160ca4094852909b61634543855512d225cc357868d129503b61448285026d013e07580cf012e0044006800f00da01bc0928043000e002c027813112aa25f402280fd01fe011c4ba898101da06243b7877b0efa46044c5808b0f6e260a0c4c8530312022c4c1823109aa26145638859130d03b604b897701da1dbc3bd877d230246d44c540ed92ee25f420e88530252025c0c480ed130608c4260857309aa13844c2898b013e09d432f897914f20bd4289898d05aa0cc4201860503561654133864f04bd08c64c1841d10a608fc1188987158e2612076c97d09b603b20c4c7750312262a118c41d0252153c1ad858d14ee0e820c4c41d0ee21ddc4c789890c0e075453740ed92fa107409485290b1a153c4c2809f12f20bd407a80ec826304a404b812522d645b404280870982161427284d914ea2acc56b8adb15b2011432f8275013e2aa453c8abd0a260bd456e82d501db0cc40e78130809f03ac09480cf00220034036806f024a010c0038005001603b4027885d12c2011407e80ff008e26744ed81d103120b34158833104620bf417782f5098227a44e989c1013e277c26984d713ba27943448a6d10b22782158c76f0ef61df44f389e501161edc4ee4231859a0744094833105de0bd44e0809f13be153c4e981290116277407b858d083e106c4f189d913260ac43dd418983a204a44d98abf03120cc43b7877b0efa279c8da89e483132afc0e882c705aa279c3b98a930f71013e0058005000e01bc036800d0022033c07580ed0252025c0928043009e0b340c480fd01fe011c15c84c10b0a135427084db078a0744118833105fa0bbc17a86af0a461bec4e48a0f13ae46bc5368a092252469a37dc2fd05ea1abc58681d1013e22344e889cd22521a1c8d343c5808a049442b89a51356268c3ba8ac710b2269a15cc04701fe03f404b812500860ae41e2876f0ef61df404586fb132227ec4fe89f30f6f132c3db46fb932e1df43bc86af0df6272450791af1a051bee3be8779013e27444df89cc8a47271c04f8a00878b07441668129012e0cc417e82ef05ea1bec586895d132227fc4ea89c513f61a24138808b13e6132c53689f70a46151c2c68423085227ac4fc85110ade1ffc40088030f161e043c188310fbe20748ad8a8907892576166812903a20cc417e809705de0bd437d8b0d0462107411f808b111a27245058a0f13ae280450484cb235e29b2446c09f138e2b1c4e546fb8b5e465c33b8bcd0dba196433a89910d0a27f44ff89d513e61dcc4e142b981fe011404b812500861bec33989a50116268c26182b90ede1dec3be89ad13561ede32d85130f6b15bc8e2845a8573107411f89a7158e1dcc3ba89ad135619d48cb4189859a04a409280430f6e07444cb895d0312161426a84e109b60cc44b4896f12ce0bf43ba868b158e1abc4b580d311190626428899712ba258c4b2899112d206244b7868b0f6a0ae44b44963932e25744b1876f0ef21dec3be877f12e625c44b7896d0a820b9c13886890bda456c418878b0f920c4415f899a92c7265c4ae81d1059a04a419882d905fa0bbc4b9895f0a8226dc4fa896f0d12022c4b384cb12c629b44b58523158529b63b885090dd226a62b789a90e9927d63b885af232e19dc36e86590cea259c342897113870ad4372851314d926de166812903a20cc417e89730ee20b644cb895d12d21a345e6896f0d5e131c0458967158e25ac291896301a6469c8b883cc92c7))) (q (q (ReplayFast.packedGroup 6 0x1de46218c3f025e2b8c2cd8589065e0cb40418cbb1252006404489f092eb25a43bd877f0bd21de43be8c43187e04bc571859b0b66386a4b4c77b0ef2229c3be8c43188a1624197832d170e258c32e8cff057204dc4b4816301063314494897180d208fc69a49699c561de4196831b0372365c0ce8b4a92c71dfc3be877b0cfa163c2f0491d81162972078c1210a360b04394882d0f0e1e9407848938f0a204a3ecc5c7006e33d221fccb3195e0dac65d43d5902a1f62103c77f0efa1dec3bc876f17962f1c5e483d5175e105c2678599040e2744091827912c62c0c0e385c70c5620443c18795087e03023ebc7890f6510fe3bc820713a20f545d7800b0036257448e4207840e1de43bf8bc70efa2f241ea8baf0b32133c3bd8bcb0ede10fc0448b71057609d4365899f103510fe10387790efa2f243bd8bcb0cba02245b842078ef20f54449834b0ef22eec2bf8589040e1de43bd8bcb0efe2f1c1ea8baf087e1f5a4adc77f0efa16c221fc5c5067637721eac77907aa2ecc21f800b0b120cbc196808312b624724b3c2250d050f564b3820712d2388c2c4857f07aa081c3be877b0d0619ec0ff864903d236da4b4c2070ef21df45e4877b179616242bf865b17760f561a283d492cf1dec3bc8bcb0efe2f1c2e38b0312c7081c410c32d0646063a21fc2070ef21df45e4877f178e1dec5e585890b0a10fc2cb859b158a208465e83a90b8e17145818bb3025e0d145b886830cba3312410c7790efe2f1c3be8bc9087e166c5628025123a20845d9895b8ef21dfc5e3877b17961714103832d064633d401d818f1605208610387b98b1215fc1e845d78f1a1e0c3ca80c0887f081c3bc877f178e1dec5e585890afe175c2e28bb310421ee421f83d490431de43bf8bc70ef62f2c2e38b030efa2f2413b8275158a04bc5b847b98ef21df45e48bbb0ef62f2c32d877f178e175c2e38b030f7232ec66286830fbb04bc2d947b98ef21df45e48bbb09961dec5e5865b0ede1b2c41087850f5e1dfc5e385d70b8a2ecc2e38b03040e16242bf87b907aa0e7470d815d0d0604bc56245d7840e1de43be8bc90efe2f1c3bd8bcb0ede32f470a839d0f721f744088783103a256c2eb8bbb0cb6132c36545d78ef21df45e48207197a256c70a839d0efe2f1c3dc87dd10221e0c3d685d709a22744013815d1589256e13b8279158a009c4e845d7840e32f470a839d0ef21dfc5e387b90fba20443c1881d0f2a32543be8bc90ef62f2c3b786cb0d9219742eb8b71017e258a3eec2070ef21dfc5e3876f0b1215fc31584130faf0f545d947b98396073456280251239175e04b8685040e1de42c285771c2a0e4c6fa84bd09222ef221fc2070ef21dfc5e3877b17960d145d985c5197a0e7470a430b81821ee43c94207840e175c2e187790efa2f243bf8bc70ef62f2c3b785850afe15dc2f0843f061615942b484c70996133c2688bbd17762ebc4e8834508ee1964043808914a219f416086430e5212e441380c30f022574407891d06fb0734315430b887e1dfc3bd85d70bc2081c3bc877d17922f2c2c2857f0616196432d865d17762dc423b808901160ce41a289d114a22ebc091851b05820df43dcc7810f3e03ba1bec7790efe2f1c20b877d179209e4091876f0b0a15dc3c987d7103602f41be86c9012e124434284b917790c2e10385c30ef21df45e4877f178e1dec5e5876f0b120cbc19687dd14a2146c16087b90e520c2c13b8279104e2b144e88781101e18ac20b8419175e247401380828fbb1dfc10385c30ef21df45e48bc70ede1f74365881b103a208c3c087830f0e209c408879912b6274409180c10016257448e81cd083218aa4adc77b0ef22f2c3b78087010a2eec5b8851312ab0aec39447dd84f209d44e8808516e11ee6160851b0d961ca440d86719052209a21fc7790efa2f243388ac504ee10c43bd820717961dbc3dc8bbb0fba10fc365865d16e225544ad895d123a00644b1c08913a125762c4832f065a020a4adc77f0efa16cc65d49558ef21dfc5e381cb0efa2f2413b82070b861dbc005815d0f5a1ebc3c1878510221e5c315856d082e10640608baf123a008c4e8443f8ede1dec3bc8bcb0efa2f2410384310ce22b1413b87b91776175c44984c7177a10fc2ca47dd8ef21dfc5e381cb0efa2f2413b82070b861dbc2c4832f065a207441087830f0a20443d7862b02ba1064005808312391ee632d84cb0a261b2c22c91c310351ede3be877f0b651c8e32391228ce31dfc3bd85d70bc61de43be8bc91796224c191831b0e46165432a8651025e2dc432e87b90fb9081e2eb87791126081c33887238c8e1652338c2070ef21dfc5e3877d1792166c56285d70ef62f2c44986710bc604bc5b8865d0b2a1edc32887b9174919c610387790efe2f1c3be8bc90b362b142eb865503f21dfc3bd812f0bc50a563c4879a840f081c3bc877f178e1df45e48599175e166c56285d70b861dec5e5876f0bc617840978b710cba0aec14a8339068a2eec26585130e5220ac3c187eb08b50a563bc877d17921dfc5e38599175e166c56285970b1216142bf84770752009c04842078ef2175c2e1889312aa16543bc877d17921dfc5e38599175e166c56285890b2e16141d4802713a2134413c8025123a0734092800b0cb21dec5e5876f12b619c45b882bb01821e4c3ca87810f06) (ReplayFast.packedGroup 6 0x20c09780ff0cba37fc71583e1227903fe3bf87790ede245c1be8b9881ab016436285970efe1df43bd85890b0a15fc2bb832f065a035407584670fb217a42f082b90a2e16f41fe85b30a0a25ec44687811002203c04184c70efe1de43b780ff0a7615bc092830f0c5624e207fcc4f125a049407f488d8a2e1de43b7882712aa22341d5812f171525ee3bf87790826102462a488d8ef204bc5cb40d588f20ccc3bf877b0ef21dbc2c4857f0aee0cbc1968c67010624c40928419039a18ac40788130f021e143cf880501fe319422385050b7a1c2406a8a5f0a360b0407746c58b2e1dfc3be877b0ef21dbc2c2858f0b6617842f180eb12ba319c4988419039a18ac40788110f021e0c413881d0d8a223463046c58ef21dbc2c2857712f612d434286a5025e081c5c682710cba1b124bdc7790ede110c632812f0a1a2e344aac65d12a922363bc876f098e04bc5c6865d04ea1b2a07fc50d01fd1efe02c877f0efa1dec3bc876f0b1216142bf8577065e0cb43df833308ea0d2c6338c690cf6020c1d386430c8a191c4988597096a14140928419039a18ac6308c65102614343c2880501fd1efe3be87790b1216141d0897b087e1efc613443f930610fc6e783731bb11efe4bd85850b120e841e286590efe1de43b7832d06520c8c18d8c23111a05dc11287df16fa19144ae82750576082415589270f7e2f5409281cd0f0247243e582070622052416e8b42911b16142c483a112f61e9c6ec800719751fa63c381230f3203023eec58f0bc51e9e3bf87790f4e16644d147a78efe1de44c98c228f3b166c446478f88ae1ffa3c5c56f0f2a207c401405980b2130c3ee45698f0a1e3a2afc729105a1e1c3d280ee898716242bf83cc80b311343be87790b120cbc19683330696272402c8123024a286c49d8023010501663be877913920ccc226834b0a2616242c28577065201642af85690986133463c8a1b0fd212f425b916b0c9a008c22480031276274406980dd00662a845348bff07fe0b7c16080ef18b21e74023878b0f4e04123f4c7790efa1dfc645876f0b121614197832d012e030c05680ab01060e9c1038aa11276165c17281cd0c56040c406845790661e9a02cc77d0ef227243bf8c8b06720ccc289876f0b1215dc4e5845700b21fa42b74059866627243be87790b1215dc02c8c8513a22a842a18c59047e0ffa4e8c0d9000501663be87790b1215dc29a853918b22a8402c83fe8fd3103420c8c5912760ff41ff805709df16ec30544578a261df43bc876f0b0a15fc2bb87ff1002200c3c587810f061e9c3cf87e9104e1e5422d84570e4e198421886e11736141464286e7086613bc5ff80ef18f229a406684b7010a2a8404b8a1b02060c0c05e49cb8efa1de416082b514d206245ff49c9889a1f7419c83b50a261df43bd876f0cb6132c22d87e90fd61e043c1880110561ca418489670ede37fc1d783d907be15ba3eec44d22c6258c3bd877f0bd21f643be87790b1215dc15c83fd1396196c3308c5917361f744e48dcf139b0f846f047dd8efe1df43ee49cb8b1215dc1fe87790b0a37fc6f28e2b06760f84608913d073d27263be87790b12161419c833b073e309a4e3c0cb0161271611386969387032c05949bf82c604da4dbc77d0ef2190c3548479086d26b63be87790d5526ae3be877906520c6c12f82610c8612cc35449a7818602d24bbc33312ed260e21f83771305261e6fa8e07090e38924bfc77f0ef61de44bf89871919267e279843a92d336dc7128329063625a24b1c963133d269611281369347167c578499f865a0c8c112899d831e04e24b1c22512c5266e1dc8de69327166c56f49918efa1dec04380850d0526162c4858507521dfc3be87791432286c4c289e8931f007465d498d8ef61de43be8c8f0efe32342c48585075230a42cc801b1975262e3458c7493131df43bd8779191e1a2c63d49878b922c824bfc77f0ef225fa4c2c599087e37644c1c36d1be526066e291271b3525fe2e285cb163d25ee3bf877d0b1216141d085b092ef11d41a6492984ba1aba48ec39d0691223600c8cba8fb31f341968323031e1f62429c4d101811f663ec87790efe30fc3e6877b188a2c542e3914d1c451f663bc877d18861dfc61f88530b3230242cd8ae3111a24a43e6877b188a197432d8b87186a04bc58a87d9123922362c4832f065a009404148538f9a1df43bc8c430ef631143bf8c3f10a62e1c4bb897b025e223458a8a5d0b8e388c045865b186925ee3e6832d0646063c09a49778ef2214c1128b86911b1de44298b87111a1f343bd8c450efe30fc2c4832f065a04bc0ba8b1501061f6449449758efe1df40b285b290a722343e6877d0ef2310c3bd8c450efe0ca418d81ff0cba214c71183c50cfa36dc32185b31c4a05944b4c9691b11214e3bc877b188a1f343bf8c3f065a0c8c429496984c208e4103488d86461f3419687790efe30fc3bd8c451c2a214e2e3818f16291f363be877918861dfc61f877b06460c6c2f489690f9a17842de812f0b660f1457182ab0b3622345ee47cd92ea1de43be8c430ef6311432d8c3512d21dfc2f485c3187e1dbc196831b025e2b8c2f082b904ee072c2cd85bd10a6324c70c8e1f0e3225dc005815d0f5a1e0c3e68811062218ac0d0840d08322d2c617892900ae06f24bbc9690efe1dec2f488530efa)) (q (ReplayFast.packedGroup 6 0x1dfc019881c80e31de43bf8589065a0cbc0418939039222dc4b1807083931de43bf806b14ce1dec646877d1916196c32e880e80e333144b88cfe80d71dec3bc877f191a1df46458589065e0cb41948323063601ac04b81c90106464c49c8a1900e21f6401c8c9f00322bc44b18cff0cba2e6409785e912fe33d2038c7790efa1dfc645832d06360c8c194806b012e07248c98a1904f213442c4832f010624e43bd8c8d0582146c038865b18ce46ac611801b061501c603885890ef21dfc196831b06460ca403580970392464c50c832f010624e40748cc519fe006c00c803718462bc458f91ab025e0252038c5890afe0f341e885c30ef21df43bf8c8b065a0c6c191832900d6025c0e49193143209e4268832f010624e43bd8c8d0582146c090876f0b0a15dc32c89170e52209c3c0880110361b1c34284b918ea122c2478ceb196e01c42b741c98ef61de43bf8c8d0582146c3be8c8b00161e1c63381c9143213443d4430b82420c2a0e4c77b0ef21dfc64682c10a3604843be8c8b01122e6407787a10f061f040e4445990561e0c22c47878ef21df43bf8c8b09961dec646865b0582146c090876f0b1215fc07787a10f4a1e0c3c387eb105a116c3948339079a1f644b183c319fd1ea6090827906151e7e2c2857706c212da3c9c32306360aaa06ac5c301a911663f5845885cb170c2c4857f065a0c8c0c783d112fe1f620e4c65d04ea0822035c06b0f021e7c3bc877f0ef63234160851b024203ba037c12101e501ae3bc877f02421df4645879300d628642688279017901ae3bc877f12f62e6440d877d19161dec194831b00d61f740448d5b18ce086c265806f04e2081c13186430cf501be19487dd1ab60c6c3bc877d0efe322c3b786c70d0a098c1038723124d01ae3bc877f0b120cbc196806b1272030c041406b8ef21df43bf8c8b039231d426388010f521dec646851b02421dbc172830304e2081c05480c3153e14fc2b7810700de01ac64f42e590361de43bf877d1916072463a84c710021ea43bd8c8d0a3604843b787dd01861b1c345820701522a7c29f856f130a04040378c9e83931de43bf897b17321f2c3bd8c8d058204843be8c8b0ede1624197832d015602b454f820704e20b9418880c3010624e40e481c515e204bc58f498590021ea43bd87790efe323428d81210efa322c3b78589065e0cb4345820701522a7c29f856f0202010c035807f1271260e23a84c292f71de43be877f191609d43bd8c8d0cba0b0428d812104121f043c187a101dd24ee3be877904a6193c35547af8f2e20543d749318efa1de48e749278ef21df43bf8c8b0b0a15dc6af84b91315245e3be877b08ca191c33d488d903e1e5240ec8b7000501b63bf87790b1201b4307480f98ce022c5cc47dd8ef61de43bf8c8d0efa322c32d865d18ce02245cc47cf8346363a3e6c8090f311efe0e1862a8f3b1e74361836b0f4f44346c146c39aee06746fe40d58efe1df42c4858501aa0e842d886c28f3b37840ce8d6e8d8716142c480d507421efc02c877f0efa1de4197832d087e308c6138c170f4e386c32e8b7d011226143618adf0f3a020c49346c381aa10fc2c2858907421de43be8c270f7e1e9c70d865d16fa1dfc3bd812f0d86178a3d3c57f01aa16143bc8589074210fc3be8c270efe1dec3d386c30f0b0f342f046c38ef216142c480d507421df461387bf0aee16ec1fe8c1106fa2df432e911086fb1dfc3bd85890afe04bc075c3cd0bd103563bf877d0ef216242c28577065e0cb4194833301aa0e9c04180eb1916309c49d837d15ea05dc361878519661f3466085bb0aca0ffc30447cd8efa1de42c485770bd60f841fe8c588f0b0dcc67380690d8b08fc69246c3865a1df43bc8589065e020c49d8cbb19e601a411f8d2a86fb16744c740eb866616242bb80eb07fe0ff42dd837c8acb1dfc3bc81b30c150df63bf87790c16016c00140eb8efe1de407580ff8b761822075c7bf01aa16242c283a706660d2c196832f010603fc3bf877d0ef61de419480eb02ee0ae41be8c23124e04940e685650be22d0c0a483e11bfe197435a8b7d1c0204bc3ee86aa8acb1de43bf8c23081a1dbc7158dfd0c4e197435f83df10262df43c2808b100a296c28d856e86fb1dfc3bc859912720df41b983e119810df63bf87791bfe32cc32e801b1732022450c42b99be60f8470c40ff8efe1de46088c55125a166465d8e1b003619744ff8089171503ae2c48585074e1de43d38df3197638641f08c1115d2007449640d58efe1df42d880590efe1df43bd87790b1216142bf857701aa31a407584670fb2178415c85bd07fa141462c83ab190903562cb80590efe1de43b785890b0a0cbc196832901aa03fc3e680eb0106319c6308931024a10640e6862b101e204440987810f061e144138795103a1f3c1be8b8d0aca1b0c362827904e2281c10386c9815a45aa362c7790ede16142bb86c90d0a12f404b80bd0d8a281a361c7790ede161419484d10d86281c8b586c5810a02ac0568a5f1532081c16082e5062115963bc876f06fa2e342b28729060e0b043658a5f09a21b122b2c7790ede159428d86cb14be09e4362c085140d0df632e827512aa159436540ff8b2e0ccc3df877f0efa1dec2c4857f0aee0cbc19683b50bd20d342f082b908ce16f41fe85b30a0a25ec4468781101e) (q (ReplayFast.packedGroup 6 0x2cdc60885ef18191e6610989228f2f1dc43c8879b10661f54418880b0e9e0f6c2b7479583b201fa3c7c54b0ed91e362a884b4874b2cb488b8b5887470e8c2c183a48f03106c1ff46298eee18a233cc42b00fd175e0e186268b7319e429387348a7307640c742df8a1a1dcc29c811f056a1b9c16f87810e4d0d962b8857507a10d3626a854f083a1632159c5bb0c21041e2b7878f020d03be09082b301dd0cbe2ef834c81e7048415e803701e50b963b985130cc21ca2098c647066e11a422440c980ee05b4016401b803600cc3d04073824a09e426885d700e5006e3bd87790efa323c02c832f0b120cb43c68081127a1e5400d8c2912b61664064401b8f2a16e400d83890262001c68e4131803616e41c4877b0ef21e542c4832d065e1e34040893d00d2001c671401b80361dec3bc87950b120cb4197878d010224f43be8c8f00b20ca40bb8af70b3603263d88d2a8037006c3bd877911760324001879500b21624196832f0f1a020449e8419024a16e4035877d191e1dbc4ba82e506b631ec26383650196035c05480d914d630043578c87056602f4034813086cb25d43bd877901921e542c4832d065e1e34040893d00d61df46478059154602e412e80bd00d201145b5814915ee166c67942e592ea16e400d80c90ef21dec2c4832d065e1e34040893d00d61df464788bb18b60d9405584b31546011c05ecd351a561ad469b401b8ef61de445d80c900061e542c4832d065e1e34040893d0b72287400d801918522bdc05e8165131a1e5c1ad87c10292271c17247978b120cb4197808113860b96047808d068a04bc03840bd8ef21dec2c4832d065e1e34040893d024a032404b877d191e134413c80bd0f32202440b879500322bdc02c8419039a1dbc19481770b2e0b9431540c98f2a1de43bd8589065a0cbc3c68081127a04942dc834f0b0a15dc194831b0192046c50e8aa3003600646148af70f2e0d6c62d87c1008e343404c8a9317951e5e3bd87790efa323c268827900d60ca418d8c7b013614fc6ad80bd0f2220cc3f684970d0a1ad44c48d53179625d413347958f1a16e43bd8779065e1614194879701921e5450e47978f2e25d43d287ab8712256a3d2c7970f4a12a43d2877f0efa16cc0a98ca90f5633244c481448f5719343d547a5995e01ac662877b0ef216142bf8cb708ee1154635479780d633143bd87790efa323c02c832d065232ec2cd86b515ee33240bb84b312511e5602c87790ef61624196832f0f1a020449e81cd063602ec3d285eb037a328c3bc877b0f651e363bd87790efa323c02c800b101e206c3c6802500462bdc50e859b04ee209c09184d10f5e03023c6c80f103a206c005806b0ef61de43be8c8f00b21dbc196831b127a04943cb859b15ee009c0b18a1d0f1a365c13c84d1018234d43cc82e51012205c3ee86268f1b1de43bd880f0efa323c02c87970b362bdc0138a1d02c624f4092881d1036002c3b7832d06361b0435f80c10f321e54404881f102e1e3403982e50c4e17ac0df87b383462daa3cbc7790ef624f4092880f103a206c005877d191e01643b787cb0bd618a44098819102a1f543cb87b3104e2bdc0138a1d04f2214a413c27702b91f2e2dc880f07260cb418d87cb02c606f40a647cb9c3234ac3bd8779065a0c6c3e58d82901f002c2dc834f0ef61de43be8c8f00b21dbc196831b1852105c2cc84cf07021f6c404881712b634ac8a2893d005a07340b186291b061f762f587cb834a1f723dbc64d223516e63bc877b0b120cb419785b9010224f42c2831b0f6e0e9c4ba880f036e01b23dbc7790ef61624196832f0b72020449e877d191e0164614859912b634ac65d87b180d233ca2dcc7790ef601643be8c8f0b721664614859b15ee009449e80271036002c0b1880f0bd61e9602c84190ef61de43be8c8f143a134413c81230ede03043cc8809102e0b9431345b98ef61de43be8c8f0b721e942dc87cb0ef21dec8a2893d024a002c3d888090f321df464787b715ee009c4298a1c8f6f054c3db47b18ef21dec8a2893d0b721f2c40e881b00161df464780590ede1ec440b86290bd6203c09d816b15ee09dc0ad481d8ef61de402c832f0b120cb420c807f1279206e02c877b0ef2072c0e68af7004a24f2407c5890aee0cb418d880e8b731dfc3be87cb02ea16e23e5c77b0ef215dc2c48d2b0f9637ca407c405037e1f023eec1bf16d51f2e1ff83e318b51f063bd877918b601645b585f10ef61de462d877f16d6183c0248d328f571df43bc86a88f53190c35447a584ee09e457b802714391e863bd87791176000a3c4c4a90165157e19a838b0691146e28d82c10abd1e1e32185948f071dec3bc86450e151e064178105091f1e243d540718efe1dec3ec85e912fe01c20e4c0590efa1de45ff859b15a101c63bc832d064633d40c7807111ce00fc4844071807200ec521406b8efa1dec2c4857f12c60f3423a896680b31dfc3bc8589065e0cb445b806b14ce01c40e4899112c601640018033098601fc185c38b005501662bf87790efe07244b1877b191a162417284c307a211d402c8c6683931de43bf806b14ce07243bd8c8d116e000c0c482e501a62fec7118c810dce38cc2de870c80e30724038830b19fd01c6038877b0efa08944c1868286171de43bf8589065a0cbc0418939039233140348d350ef2) (ReplayFast.packedGroup 6 0x16fc23c83350fc203f41b183d706ce0ecc1d7843307823c44568c6b50cc617142d04acb87822b2607e8ac587ae0eba310c62120662abe10b8aab8ca60aa40fd4621a0c618845558437087613b46c08d7d0dc207b411a822d02fa07ac0c18185155e1f54347883d0e9d2b0e1a98ac1875e2afe1b38ab7876a0d22310d063155610ec27484ed09ce10dc1478ab7209e188411d8ff314be2a4c7c54aab88f2121c8278aab06c52aee33081ea956f2aac1b08f0b07ae2ad61e083ae956705ec0ca8a8b0ce21c942e9462185220a4c14790650b7e36046be86e103d22abc349873b0e9e1c44386883b107a19143899067040211443ea8807030618842e74aaf83fe1134359865f20ce2ab6322867e95573c2c004800520820e2c7414aa985522a9e37d822712812a9619a859495471cec3474aa18df640da54fc6fb1ac529a62df8a691533184454bc4e722812a4e1f1835892ab189c449880292831a5c21d873b09ce1c42419c4e714f11e5e2a0879690530cdc88c48138be6204a40fc27d1281146e090851a901700cc5a045158a2a2b022ebc7770bad0cbe199832e90131dd44aa47bf8eee1efa06ac0d5003504fe3be813e900b1df48cb46cb8eea1b2a3a6c7710e991d3e3b8874e8e931dc43a4474b8ee21d2a363c7750d8d01d609280748c4b1ddc31246238eee188a315c7770c55030609180c0817f048c05f47258ee61c92394c7730e511c9e3b987268c4f1ddc31347fb90121fea3edc8090fb51fc640f87f08fd7207c3f547f790521fda3e2c8290f891fd641987f48adf202c2b74803900a15ba400c8030add1ffe400856e8fa31ffc2b743118fa20c42080c11f0201040e08f8102820b047c08247818a921e023c7c7790f1d16e63bd85b895231df48d04795825a1e5233cc12d0cf1143e16282f085cb0aec17240ef8a1e03ba547c33315912a2621191aa950f1ebc8a44083825a020a03ec12d00f901ee096807a810304b4040434986660d2203fc12d00fd046e093811a8c7f1dfc31f463d8efe18f231dc77f0c7518e63bf8638888f0cdc2234445866e1112541c77722150d1e199834686c70cd41b14361866a0d82224c3370891112e19b844a8e731dec39c46df8efa1b7a3b6c7790ed91b763be86dc8db31df436c46d78efa1b5a36ac77d0da91dae3bc876a8ed31de43b447678ef21d9a3b2c7790ec91cde3bd87368e6b1dec39a47338ef61cca48ec33312390d7619a860d06ba184c1b385a08f5b207c3d64a798e261c3a53bc61307ae18323e9c3110ade2b2c3e94a738b4a29c6309860c94df1a5c21d873b09ce29a2536c0c3021202c2418c73b09ce13b4388874f051e20c40be8833030a1f263e483108fab0c443ea87d294d705e40a34a698b7e1c3438985cf14cf184c3054a5f82120d7a4b1c3b1087610e41de83b908fa116a203c03312c51006827861520a107062038575080106ee0dd8317038129763bd820717721b8c5db4a5b8772373a528c4790875290e0a9814484ab1df43bc85850aee095250dc77d0ef2016462c8599182122de05886a50165209e41386e7116d286602c877f0ef6286245bc77b0ef222da50ccbe10dca314a505cdbd047238b24fecdfd1c0237cc70188150e7a01624fdc227028d27e6248835884ab193c12a86aa93ef2a0c023891093eb2a5c022892c93e7260c71a48159bfa18546fa47f38d6a1a523f3c7e7102a1fca4bdc77f12f627cc2cf859b181927ce3bf877d18a2167460749eb964e1df43bc8b570d122d4a4f2c77f0efa2aac5a9859b16a1278e02c8c590b362ba248ac915008e2a124ecc9d91c5926463be899092f71dfc3be897a93b7380c4ed8e3493bb27746cd49e19be638742438e0493270fa41f18dfc932326444c98aaf0b322aa24efc77f0ef62d442e38b548f9f066c3e749dd9aee121c6bd49db890e384a4eccdfd090e383a4ebc77d0ef20164642859b15d9242648486e70ef6081c48486e5178127563bf877b00b231fc3728bf093a71c54376479b8efe1de43cd49cb8ef61de460f8c190dc6307249cc77b0ef224e43738bef0dc62fb249cc77b0ef224e45f449918efe1df44c849c99b1e36f411b8d58938731645a985ef18a11a2e3bf87790d162d324d1c3d71313064430749819312350c4c0823b1acd24a63bf877d0ef624a24c9c59b0b3a2cfa4c8cb65155a167c59e498f821202e24c6c22703d9262e23c83589313260411c82411a8d261659886e516cd260e3bd877916ae2d544bfc6e3076525ee5728ae70b322b524b8c19d1b3d17ee39e85fa874b1df43bc83a492cf1dfc3be8b5316a2166459b468b989217bc62343a5874a1a2c344868716511a2e3bc877d074a081c3458b5a92c70424033495b9af608e46d6493d9c62384448b8de6927331bc3728c7092533224577859f1841249e6c48e25047236da484c77b040e2e7c3718ba28dcf1ba4373801a916f209c62786e51899214e71083e11be920b68bb85e2904f1dec3bc8bdf17ca1b8c5f1481d8ef61f645ed86e317ad206e3bc801b16c61b9c59948138bda243c0238a80901f2bf42f68afa8fdb336c0c38d888fbb1de458c85890afe0f443bf8b0f162e2bec2f787b28f97061c0be47c199f2061c71047b399f20f0471047b19a0e0f0471347af8be617c402c47a59b1e058c66047a18fb21dfc3bd8c2b0bda2c3c2e38c2c8f37))))) (q (q (q (ReplayFast.packedGroup 6 0xee41ac909e975f2ecc22a8baf213d2ece86e83e31fad2eb61999163069604d42118163074e15ec1e84195890e11f42418df11bde1e5c5d68333076208fc79d84e9075e3eec0c383dd02f617444018195112618a2574c5bf0c421a4c3cb8ae8975f0f8c7d64ba385422eba5a6c6450b7e1c44387875b0e5e0cc210fc21f22f52ba658f8a69830245323cbc48708fa120c6f88def213e2eb41d783b109d210cc1a1840b000e200c1ea83808d271a4c3cb8ba3030e29a23cbc479091603f43cb8ac48d272d345568bb30306061c0c28693044e08d411681511eae06cc21b843b089a114422984ed15d20ebc6788ced1dc62ed61ee87d295d30ed48b18ae897672d3458f4baf854e0cc25d6c3c11e752e96272809097470cd45d14b6b844204e2349c185030e060c5568b990b7e2dac1b086410c1a18246788ced1eae06cc39d81ed1dc60a4c34986b70d722e941ee83e70fa613a41de83b0974b0ebc1d983bd076e13b43e94b6b87ae0fd41fc8b6b075d2e8e8b78f1c973f16fc07e836109aa190425c8b9d8eb218223cbc3c10f2d2e6e147817c973306ac5c5c15f02992dae1da83c1077233cc6778f2d22c60d24238875096b7058c5acc1ff02652d3623c80fd07f20fd41eb8363075e0ed41e083b919e633bc7968751169711c48b14b4186ce0d5a59fc43703d211340ff867e967733dc3e94b398d1e168c39d86130b922b143044b3782a2053411386970e7618443058b23883e2c8a59ac3d70d2e1cec3084b298d2a089c0a781530b4e168c1b385c9164f2b141b047c98d2e1a543b882e10d7a0a6c8b287c50f9220d42b1874e9647077c5e84a6982fa05ec147819114d205444e2c73b1389299e34885a30e76299a590c0c301192c7e0be817b051e06445378b15844e05423cbcef90f2e3c72585c1b302992bb60bd83af14ef17440c88a7695d30f041dc8f2c95c706440a84ad587ae0d82396c6450e5a1c3a550c17b0ba229c60c88a7092ab194c12881fc8f2f094437d462186661f82074c62101d241a44aa8797206a1bec555822704321fcc8354797886e2a841d884e909ce0ebc1eb8d850dc22b5482883e31f1a2bec7fa823b03da1a5c34a80a306ae0a4c35d86bd002a1e5c0604ad5889a16fc19a8aad20d61ad422a8adf160a410a550c3b5086e10ec22683ab154241ac556905106a60d9c1b5834720852ab62df83350fc12a86226845522c6410a4aad0690b7e36146c38479090e11f42419051066a1f8407e836320d60f5c1b386b50b4e16841d983af0826072c274895481d303a43104a9f858a063a418c455086d187e30f81830ba103a6565883101d240dc5508aab044e086434a86b520dd03a64188acb086e11340748ff7047607a434a81ff0d661ad4556906e81d310ec2738437089a3c3c56a8187075e05ec1eb8afb1f1e0124020800501d23a1c53cc0c3011d20c656586e10b7e29e45718ae915ba2c2c1d883af09da13a41ec843710622bb435a84510d2a1a3c113877105ce1d3c54f8941900e20ea418ca7915962b8c5748add16160ec42df8645086e113441882270df60d5c19f8367040a40ba418c6e10d2e1a544a087710d7a0a3c154817d02fe358c0c182e910612c2e21d8437089a2c2a574cacb14f22b8c2df83350fc22ba41d783d715da1ad456f8b0d86ce0d82576d0391553194c5544ae9876a0ee457486b50d2a089c21b86fb089a458c8174ae98fc245a481c4ae38dc210dc21d844d09ce13b42748ae316160ebc57486b508a21a54347823b046a1dc43a78fef1a7a20ec1ec880695d310ec21b844d09ce2b8c58583af07ae13a427685bf161a0f645748ff904762bb2574c64515ea10ec273828f05220a4c4a0870f0e2208ec11687130e76350469e8ae8961b3fbc82a823b0c8a07b4147894096170ed41dc83ab22c640f44fc8fec95c711342df83350fc22b8c1d783d715da08ec7fc86b508aa2b7c7f68b0586ce0d2a576c5bf03da1a5c147873b0e1a182438986130b992b8e1da83b922c63fb48238ab384761fca53ccacb156629e456e8ae307620ebc27383d707c62bec7c18aed16071bec35a8afd844e1a5257dc40714be064457bc28f02fd2bb67c18f9115cf08645554a798b7e0cd43f08ae707620ebc27383d706c20d9c56f86b520723c4432982a914f22b62573c3c122d23c0a559c5bf15962acc5738aed15eb07ac0be81ff15e3060409c4aef8faa11442b74aed875e10ec273828f05220a4c52f8aed0d6a1a5434781e50e761994389870c95db10ec27484ed09ce2bbc1f183d91a26343c7c8864515d92bbe21d84e909da139c6ba8d7120aa3e1c32283dd15db1c3c38889410e261cec1168ae98b9a1a3c30f86bb0fa52b9e21b844d15a92b8e21d83ab06b22b6a559c43b09d2139c21b844d0b7e0cd43f08ad5075e0f5c1b0836715be1ad4788818715b205f415a828f0526297c5594adf8d1e168439d86130c112ace3708d951e223e446c8818702f62acc0c8822d14dd2b561da83c10772458c7824acb88f2121c56a905315963c3a56bc3d701f92b562438ad715aa2b76557903095af2b5c0be8187090e2b547834ad7851e16fc2438ad515ae415435a8adb0762139c21986630cce1c4c0f2870d0e761a4256dc3c11e0d2b5e3228ad709ce1c3c3898f0715b3061c1e085d295af0ec421c83b5077211348b1903c95ab) (ReplayFast.packedGroup 6 0x356e2818d598ca245526a3c42909b60e7a27ec4f709fa16326a1c38918e30d841eb8c709a830e241a44d3da07e066c7d54d358ca2112a68ec23f0805344e0ff81e89a1f0f841d74b298d6a2ca2676c17b02fa06441478151044e1a5c39d85f30bde33b41d94cfd862e0c940d5816919f7098c0a54a8b871230741b08479151527161d8817b02fa174c2738191051e1c4c0a889c50e1533de2df862095170f5c5454cf198121c2a676c4e70e161c4c2e74ce38c2a169266fc1ab02d2053265fc75907fd32f612080a6997717442e681850e4932be0bd8ca3189d32a62438c1a99470ee41e08f04993f18542fb83b102fe173439d84e7051e1c4c3854c8d87160812645c38506c132061c4836098f317342fb870d8e261cec385c70d0b1e1c2a63ac033080e297c084850100be10841fe44fb893e297c27d858c98e32adc1d7404f809e0132634c1a302f5200e27683e507651d1e30a837f07aa060c0c28157877a055a1eac1a10e8e17da1bfc61502fa05ec2e785d105ba065c28b82b502af0edc3e988030d7a0f542d085a302ae0dfa633c333047d316e1f0835898ab0f841a94c4f875e17c42e84a6b847229aa626c61109aa1d6425c4a6f973629ba624c3d7080d29ae53581ec966b2cd41ac4c438d962c2441b4c3f8ca63002617c19b028d2a5e7d4900514be2a5c20347e59f52372480287d10fca0fb4611c3b3183f139c52f4c1d87120d8a19fc437067e0d5a5a0cb4115d2081260dcc0f06b240f260cc4e712c530461d5843a981f0ee41d74c0d840a0d2426985250b193026273843a95170ebc1da8ae9068d1f163e28a8a98030ccc2ca4bfb8e221c3c0728779025214bc2c64bf182aa050a5f7c367089a08125f6c65317d316fc5524be58d2a167c0a24b3f833605ea57ec6e1167e2f8c35a861f179e2bf25f1d0eb218e2f861b58356979f061434a868f044e1dc4173874f02a2053c41a883d0322054c3e2817f0b460a6c2e3822d03ca1f543328e2895fb05ec2e88bcf0322166457e8150967f1b843228b3e976b0ee4851843b07560d625d6c4870916428c80c83b9076210cc1a1836706ee3ad40b180c3005d1f261da83ab22c6113421a401f832a0ccc3a88ad100822d6c1d884ed09d2007c3e48181026a054c0b18be10d6a43ac7668b0586e60d5a3e4c5d1179e16642ce8be0803f1b84322861f06662eb40c08139026a07fc10c815302c62f8435987750d7a10dc35d844d160a06142d2861d176a05fc3e482db0fa60494091801f197d2f8619985a717bf0d9c5eecae906950106243847d090601025eac3b501df11348b140419bee37ec11f8f3f1f7e061c1e0817b02fa17441d883af0092187427480410ffe45640774b3b844a26fa568cad117ae2f241d883af09da13a41eb836106ce2f543708ad117ae2f241d783d706c203f41d884e909da187c3228bad0302061c0c28b290eea1aec35e836709aa087c09c81350446054c0af81630b4a0ea430e85890b160cc416c8b3a97af11e407e83d7075e2f261e083b91e612b465e48ad116b60ec41d784ed09d20f5c1b0836717ab2f3c0c38b290d6a3d825e7c61f22ae05ec0be85d10ba6064416e861d056a05340a985a7179b1ad435d86bd1c521f4a5e4cad10dc219145ad8b3f94d22eb23e4cb3f0f912ed60c8817902a2089c34b81e705d236e43e94bad8c3e05ec0be819102a2089c34a86b3167e174c15a87c896b70ed4574916295a311e407e83d7075e0f043f58f6108f203f41eb83af076a25da4aac18115a21e0e0a981348ea306542df8751166e06440bd817f030e0a3c4aa85bf176a1ad459b81b303622e645ad8783175a0ee47a08bc71dd12ed634a8b39175f089c0a9814e975b42945498fb28f0706042df87e10002087c09c8223173e0ec4273878301ca04a44b14b9f877246ea5adc181175925562df8b37032205fc0bd81b30d0a2ca43ba86b50d761af4556828f030a061c0c18b9908622d6c5d783b907620ebc27684e907ae2e7c4aa8f2319f63ba41498bb4975f2ab47994b5b955a0cd40c28187030606042df8595026a194c0a98ad107620ebc27684e907ae0d841b385a51e4633ec30e82930fa52b461da85c906922a861b385a48fd70ed48b18349089a0d9c56847518ea2120c245847d090e11e42df87eb175e2f241d883af08660f5c5508181030e3ca47a083430d6a0ddc3338b5b1c812f2e0b1813297930f045dcc3b91e512ebe24385bf175e0ec41d7843307ae2a840c0818702723d040ff8bb78d6a199a5d7c3b50782458c1a4844d06ce2b447a047eb973216fc10f87eb07620ebc27383d7226e258c0958127016635324b1cba316991fae2df821f0c4219645cc83bd07720edc6e78dcb1b9a37245d18801169a1fac27389628ea311e4556836301fa0d9c1eb83f507f20ecc1d78433076a0f041dc8ad11e66458c2388cff19fa1d420cac195175e436c2438bb9220610dc2268455176e42e25dcc4870d0a19145dc4bc787c60eba5e1c2f506612ef65a08348977310dc226822522fa024433f84e50db92ede1998b4106952ebe0ca8baf02be3d540a68bb3830e26625d7c335047e2ecc0de82f5175e053a5d9c14d175f058c76280051ea92eb65d68ae9889a10da349c29f03f50656349819515d12c7e13e826295d32ba434985bf163e060459b8437036611345d68baf075e)) (q (ReplayFast.packedGroup 6 0xd445394c0d8b7e303c1d98dd318323d5a5efd0ab000e3af25e4cfab000e396a4b1c5bf00860f8c89f806d181e139c6e9903f1eae2e6410f8962976b386c79c4afd8a1a1f4a565c18102f90e3619982ad00820e3486a8a67847e3d2c7e586fd87822f1a1c6ce1b066606447a3838d1e12066c11f8ee0871b16fc1998a670fc21ad47a6404180820e340c885c30dfa2b2c074819b15f60d5c1ac83d715fa00cc203806701f61aec806836b20512bf67ea836b1f612bee8518fbf181e00cc1eb840700ce406407d86ba9597170c0ca8bb5076213b42748afc8dfb01041c68191090e122c3cb90a320322eb45658c0f03360f5c2038fbe80830e342e1801f01d2066c19980410dfa0fc2551c0c300550fc611f8fbe8083121c02090da871b0e342e1875101d2066c0c883f11c361a140198aa315f60d5c1ac8a6b07ae019c20380fb021e1aec5e48aab0df6082c1334bc9a0020dac7fe4afb9c362a8c2df8aa900662b6c60783d700ce101c07d8a6b0d763ffa56dca6b20e52a8e243848b15162a5c1548a6e9517303c1eb84071de929be2458487152e38a483943f19c360e342e1875101d2066c2df819107e23b7c1ab835907be2a2c1b58a6b15523e5a535c23914d629ba545c6e11f5a2a2c418826887e3386c0cd83f0871b170c3a8838d01d12a2e11382390df63e7237ecbdf06ad1aee2458cbc89f7121c1ab43f7876a458c226843707e3121c76f438d98ce16fc19985950ca606442e1838d06920ed4893438d8b7e2f5c306860b083a32fa156c191055a0d741c684fb1c16383c82e819b1f9611fc6408c1d07120fc41fb8c0c89f7350c2df819109f6066c35d8685189a3eaa27dc35d0d7640fa1c6c191055a0d741c68a8b09f6066c37e40c987264464064863d0fdf107c1b046fd95160cd43428bc9075e0ec41eb84e706c203f41c783930dfa001c11f8e5e8dfb3ec40198afb22b913ee8228c0f07ae0d841c980071d0d0e360c8835d1a86196c0cd835d066a16fc2ca8d430cb60e3470d84fb0d770ee46078aed07ae060430683610b5a04d227dc6530b7e1a1435d80fd0c2244dc1b0847909aa1cec3ac86fd09721a5c11c8da309f63e5a35dc3f91db9196e5568e1b1e0a0ee488b435d82ca0532156cadb06ba0ab423fd0af00123d2a156cadb06ba0ab482e819b21ea453c1da87eb22c611d487e42ad95b60d7470690f51c1206440a6815102a6057c0b0847f07720ab4857447f83220544113814d02a61b841d883af0c3e14d41eb836101fa0d9c23c85a7138a1a5c35e818505d211fc3a742ad9c1e38347048e0b076a0ef41db87eb12aa458c1a490fd02fa136c2378367070a0b742c685a70b4a14c435e86bb03861f4c156829123620934848435d8322170c34285bf155a124c09d819b0cb6452c69e8fc71f9a303c35a83d706ba184423c8aa28cb7170c89483b506922f5c30683f91f8e1fac7e64493955a16fc2e184931eae0ee460783d706c203f4306861106ce11e4309873b06861a3c59b85cd0cb6417a249caad0b7e0cd41a785c30dc21a148948595076a0ef4329834917ae183430583d70e761d6c1d99165029a054459b8161044e14cc1318691012e131c24987ef0fef1fdc27a5165a0be1fac82d4f57a07e42ac7ab90b095b7170c8b28ad115b545be09c81fb03022e6a8b4c28302ed2b462e18ad1032945962e1875115b72b6c0745155843207e28a5c5bf07f20d8407e860d0c22135432084290eb20ea40ef81e1097200a40558064a29311e407e4bd78c82077c0ed813495b7066c19a81910d0a2b6c5eb83b9181e0f5c1b08367068611540049149155a31347744bd783221a148a58fb100662f5c5e4843b075e139c1eb8afb06c203f403384d522a9452e3428c4d1c363b72626c5bf07f2101c1b08c4d01f92b6e0cd819115b6452c8a7c335075e0f5c1b0838b047e453a8aec06722ab154c25c514f9faa397c0aa8145044e08e437d8fa0a297066c1e08335229308fc7734adb8b7e2b6c894c5c3075e2bb41eb818106c2183409a81df0c81449e2df819b1c362bb476d817922492b6e1e08aad066a000c0198ee90fd63b8a319d04d0b7e319c0198adb0b861a141d783d70c1a184420386330eb23fbc25f848b00060f3c4505123843a04da88dc0431e0e001473f891d82ea24741ce802d026a109c3ca511982ea0e4c2da51179e223c14888c455068610dc886c36708f20d8a3a2c3af0b9217e22fac3b9069e185467185a306ce133c1b0874707ae1d142fa510b87ae17cc881c0fd08f21a5a586c6bb161a1682837c467088d41ae2738d3520cf11e462d5039873a081281bcad5076513f60c8817e893319442248447093213f281ac3ef19151e3e387870905f21e3a7fcc2cf0e713fde14086d8871b0fbc1c683609feb194419b91609fe703f41b183d706ce0ebc2e485a09faf0f8c5604f578d6a299e0a6815102a6089c5334c4387160d8a134c147028a066434b8695099e1d3c13b8c4284cb09a418a826495832b041aa436986d212041ab4ecd88f2372a6fdcdfb028d38a614791249c3716fc0c383c115d937ee0c88b349be306442034dcb8a0634d26dcc1550289365e1a18d95889a11226c8c46308912b7e35a8ade9b0f090411c8f6e9b0b139c8aa4d8188f234d26bec4670409359e28186510891358e233844909ce0ec46afc3b522c5) (ReplayFast.packedGroup 6 0x426216ec3af076214d4273861f051e124c00f817905ba455c2e985d10e26143415a861d0e161cec32884491a6a119423c8bcd0d1d1f1e14d84f50ff61f1a3f5caa709261fac00f49c58926007c5778503032a34d47d88f3108f2061c1e0817b138a066c8224aef8926007c3f5861f075e0ec4273853515b62bb40bd81870ca21b842248d3508ca11e47b086b5179d2bb61d884e702f236044e24adb8c3e0a4c148828f08622b6c0c0818702f204d40a981411e1d2b6e27386e122ae174c389850d0e1613d439d87f50ff6209439286b50d2208e41168d8b06211fae1da83c10fd6458c2328f6095a3085c0fd4aa7954e124c568817a954f124c553817d15a3061c7aa4aa782f2124c00f8503032a34d47ea8f5508f2066c1e089c520c929ce1b58e408f0706043c14a6b82c605323bac1951db11d460eb818e89273fd400f4195866e08fa020c2cb039e0cc200fc195003e01040bd81871e9512360a382270472466483a41958eea007c02085c3032a124c3a8848d06b91d4681f817b030204d40ba86db800e3a02249c1950b7e007c020849302a605ec36d81630ea22f7c5358c0f000e3abc53983e303662f22535cbdf213a29cc2b283e303663eaa3a8caad17be2b4485880071d811b6e0c0905b207e303c1eb86db209a0dac2d386b5229a417a36dc5bf155a03f482f84790ea1124e02083bc84d31c4438485211ff1065600f8041032a350c0bd8e1b03023ce409a813904d23f5c0b2817302de3e240da8aa6832b007c0208195030e124c79c8181026a04e414185c30db6061c2df862114d62e6456d4a6b830204d40a9905b20be459435a83af16720d442d34493830204d409c82830b861b6c0c38aad092607445358adb83262a9a568cb290d6a11e47f94aa7844229be6758ce9066129ae8b286ba832b01040bd41938b7e06c48bf401f8082064c32d8195003d03a61658ddf208a0d740a781cf01d106560bd8181030e04d40b28f0e81d309ec5e1401f8b8603a4568817b0302061c79f85c3032a007c5688bad026a04e40a98163044a29ac8638ea70d6a0dcc2d34a6b86d62f8c1b4c6b50b4d064e020865b06d201040c986cb090e0d3c2df817b02fe386c0c08183030a04d40b2817502e605bc60d83d707be0f6489b828f090e16fc09c81ff14d629bc5618653154d2b0e73d8007205d29be21b829303d208b421d84e914de35b46b48aef208d29be22a8f1094d716fc32287e1000210ec2738711169a1d642c5858717f529a622a866894cf06041dc85cb0b92427c85286b50b4619940a98b5892c708e40f447e58d6a19923e4ca6902f5050611c814086d30da43bac0410cb51d4635a8b388db72f5c0ef8349084a2f4235dc17b075e06041eb813906c20a0c349c38b02ed196e1de847f82a6050a1ded17702690da62e1819308fe0da41de848d82ca1b6c09b4481830e05ea1dec3bd155a120460783d701fa0d8423c8393000e20c474444819c363c121b4c47f0b7e1a1461f83691a86337c0b289750362053c09b8135059609ec8d8833104c604ac0938587096a02ca23fc35d06d2196c1dece1b1e0d0da66a1836885c70f041dc8f16855b04ac2c081290b0e11dc04741a7844e0b8a0ccc65304221a4a0c9c5c30ea203a2020c2ad0082069c0c9847f034e0ab402081930332435213bc1db0c7906661998a66832706445da82690332064c35d85bf0dc209dc1de815302ea051411386fb20ea001c74943bd9c3616fc09a818115da0ee4795427784722cd40a28963090212340a983d707b2184439d86910eea09dc09b813503fe06040f38aed05220ef41dc8dd10fa51ef60ff81368d7716fc61f82691c363c6c319c239071b05140a982e284d30d7470d8f08834f0644020835d055a069c1c684870c66165c35d8269090e0d5c1ac836707ae1ef40a2869502a61acc2db47bd844e090437d9003080e3e82134c6e10472121c1ab8359086e1a540f483df0cbe09a2365c48716811aee243835d1f1e319c19f90448c67066c1f18bc7181e0ed45de9044871b0644829819b15f60ccc1f842e39a2604da105c21922dd069e0c8804106ba16fc156838d0416121c54981a709f637ec1ac8a6b06ce089c12083d70c221cec34786b30b6e05d437d82e3080e39a41b68ffc85c73e5c1b68e54834f121c5498e1b0b7e165c0c8835907ae184439d86970d1e089c17182710df63b6420383b707722bb40c18437034e113c22a87bd16121b2a1dbd02f04763fb2105c2ad00820e340c887c90c66386c1ae8edf0066082c1eb840700ce03ec35d8ef48417386c76f80330d0a303c1d783b3077a0edc27384ed0fca2b6c55582a90df6039c1058a5f021e099a3f2cdcd08fa122c53782a90fc918ce1ae86331f0d1f2670d819106ba066c783438d8b7e0644199838d090e2b0c1eb87c90c1a2bb40c081350b5a2f721c6ce1b03220d741b4819b18ce3b7a1b4d11b18ce3e1a020c2ad00820e341b4847e94e7170c59b814d02a6058c5398565981e3a841b9835486d306443708e1b176a15940cd83691e8e258c1eb8407181a0d5c1b58f2a981b124477b4963981e0ebc1d983591baa37441de83b70a6612044b143699f8e3eac6948d270772303c1b5834306d20ec41ef83d90a12258e8a984f48acb16fc2e189631e122e6459b814d02a605840b18bc90aca2f7c6068a7387ae))) (q (q (ReplayFast.packedGroup 6 0x196c3ba41578192007c0d1819d02ae313c0c3877482af0f043ba40c982ae0614064426f86ce16d20c2c16506ba06441de418380ce01840e980828193055c00f85eb0926060c0c28c0f07c22b742e18f89209a032436d41858306007c1bf903f033a05fc147848c8307007c0ab880304de0ee460783b107c20f6c27383b702fe0a3c63c86130eee17b40c1817b030e196c783418382f606140c1817f07720ec42748c0f07ae446407e8479086e1a5c3478007089e0b6c13887d30cb6329a1dbc26f0772007c1d884e9181e0f844018157033a06840cb8c4f0be2061c0c285cd0ee63c1c2f983db07ae442c07e836108f20e4c21b868f000e113c1388ca70fa509be00f837f04de05ec3a283e1076e196c81e43b7803e09bc0bd874507ae0dfc07e8479003e05ec3a283db02fe0a3c0c28183100630441d884e709d231e43bb85ed0d2e1a3c11382db04e21bec21b84cb0fa635a411c8da084df007c249837f032206747c2826f07ae0f8481e910b044e101c37d83b684df09bc89a903c84df13d47c2415787ee007c0ab84930dc215941dc8c0f07c209bc64f90d11f8e13d619a823e84df303c1f283b9076204ec0cb85f1189e17cc2e681870a1a13d43fe87f50fae209465d8f47000e1ad434885a304de05622b2c3f7003e0dfc0ab90ab1baa374430a85650bf2327c1eb83e107ca1d1c586909c8acb37446ea81910bea42741f08a6b0ac917d60c88151029a089c0a9910b0bea0eba1fbc01f06fe055c3cb83f70772303c1f08667193e43423cbc01f06fe055c249833507ee0ee43338c9f047e3f1a333c3b9033a313c0c38f0887ef42ac81f819d193e0f0479543d583222c521bdc1630295055e1bf83d506f6055a14dc3a90aea12e20abc01f09260a6c54b81570e8a0f841fb8c9f210a1e5c7dd8aa90066164400143f787720fda0abc29b152e06140c38183003e06440d08157075e0f842f98f29162a007c24986970d22122c3cb86b515162cd21fbd07315ce299a0abc803029a054c0b18aa702ad0a6e00f86e11672060c0c283f702fe1d1414783d701fa11e460883b1193e139c63c87770bda1a5c347822705b609c437d829b1b5e1f121fbcb39030e0cd400f849303220fdc0a6437b87aa007c401849306fe199c54b81810306061409a813902a6058c0ff81e903d608ec11a828f02f21d141f081570762327c2738fbb14be40520abc3b90b92373484f8dc91d3e338c1bd8156952f007c249817b02fa33b40c88c4f051e121c24583b9152d199e1ea801f09260dfc19a8b390302061c33381350e8a054c1eb836106ce338c11f8ee296730cd400f849302f633b40c88c4f08f205341dc836302a60d9c67189c5847e3eb2333c19102f2199a1eac3d506fe271400f8add833a196a4e2c01f138a2ce41f08adc9673303c654903c938b007c249834f066a2cdc5ac8181030e04d41fbc153138a000a1eac01f06fe0fdc1ea8afd833a1af64b1817b028207fc0c0840182a604ca1eac01f1006170c59c815316820f841ed904f207a35c46ba840116b2338c2d183b90b9a0f540c1818506ea1af457e83b09683200c89a8b409673078c24985eb026a04dc0c081ff02f605f40f48191189e0a3c1dc8f8518ea0eda1fbc01f06fe2ce40a98adb066a0d3c00f880309262d045ac8181030e04e40ff81eb02f2000c6518c9f07ed2d66401817b22ae313c1dc83ab1ad2410421d847d0e8d2d0660783af1ad235b4820861519c6168c26787469673007c59c819d12c605ec0ff818102652ce600f837f026a06046574b3799460eba59acf9915ce3f02594c2f504c52bee565813495df354c6a8833095db043c0d78066954f121c62d437f86fe007c1998aa700052b6e0ce8140954f124c0198aa70302061c09a815302ca14d476c4aa782f606440ce8c4f06ba0f0476c4535833a050a1bfc535003e124c199800306fe06040c3813502a6271601983f71db618542d18ae70d6a3ba21bfc33300060dfc00f4535866614d400147f9891610da29ac01f0a6a0dfe0bd819d06fd14d624981870a6a0fde0198ee286ff007c0bd8c4f0782455c249833900660fdc7708ee31db233341a7837e87ef0f0401983f71dc114d60c089550272327c0ff817903d50dfe00f880306fe11f4676449387d2068c105c74502f503a60b2814e803f1fe410585970926007c21886e101d214d423081951dcd11860cd865a81d3118407487fb80123c3a230c16506ba053c23081348ff3356c00f4535830e0f041d7853507611fae2d7867e8a6b14d40bd85d30ba214340e1840d09ea18a444987f88c3b08e40a2446185ea073c0ca81bc81d337848228165026a03a409b420b954e082c60783b907620f5c249801f08c205f40c3861c8ccf26340a8446187720ec42738c0f07ae124c00f8651051e11846ca834306ce0dac1b08ad12111187627386510ccd118660783b9076214d427383d70926007c328861d08c2061c333cd9706ce0dac1b08f3e8c3b0ec42498adb003d082e249820b02fa061c798801f0fd60ec42738d5885bb09040a2420b954e124c00f8651051e271416e907b041607ec0fe90c703fe089c35a86950cce119623c844d088d0b7655387eb05b91186576817a85bb0ec4273828f0926007c2e182dd02f6060409c8651089234d4230846508f23fe4385873b0d1e1a5c35a822703fa) (ReplayFast.packedGroup 6 0x1f5440c862487bb08bc34482e70efe1df43bd876f16be320c63e813d03861c643ea88190bae189420b85a68707363c113877d0ef2282c4e484b30d5d011e039844f0b861dfc3be857f0aee011c34287b70c96193c3218e0f1c5e14146de8e2b09e60e0c1ee84c305d213bc170843b18fa14f420c85f522b513be17486850efe1dec5e08c7f0d4a106463785d70a7a20348dc915a89871df43bc801b190a19740f443dd889e01cc02387b71c1e192c71784f30afe15dc282877f0ef6163c2f087790b12130c49a83dd040d130e039877b0efe163c2f08047089e1edc707864b1c5e13cc261864f1b7a1b940f644c38afe1edc2bb864b0a0a1dec2c4893317820f764ae86a518860f321c1c77d0ef61de45b18b5f16c20b863729130808f113c64b877f0ef6163c2f185e100e6170c3be876f0b1215dc71682e1080634cc8a284c302a205341b080fd08f213bc04b826b015a02bc70780470706243448989111186243c1ee83e709a2145431186b51c562a244a54515902e201c286843a8707170c227877b0efe163c2f085890aee0b842018d33228a130c039815101fa13bc04b80ad015e011c64b877d0ef21dbc28a83dd07ce012c45f88fb120223f447f82e904f213441c145158b86113c3bd877f0b1e17842c4857705c2100c6999145098601cc0a880fd09de025c05680af008e1df43bc88f512562324496827909a214543c880bf000a33e228ac2eb0a8a115c08143838386175c4068817103246e43614047876a14540238049075d011e64b877f0efa1c7c1ee89f7008e09e42688a81039a189c40b87cd070602fa38fc77f0efa1dec3bc876f16ae2d445aa8b5308320734313880d102e20648dc8a7f04f213442a282eb0d871f54403871f0e9d13be2c2857706520c6c13186550971130e170844f1a661dec3bf858f0bc245142c48577080601cc2bf832d06520d842778cf9079a0e2c6608177091a1f3c034890285c31dec3bf858f0bc20ed4562807306c21dec3bf858f0bc2162419684c30716020c17044ef8efe1dec2c785e10b1215fc3d583cc80e71df43bf80730b6213bc1ce86c3089e33e40028cc08d8701cc4ba86c300e61dfc3be85b109de0e743df913c8d87113c039877f0efa16c4277839d0f7e16242bb83fd0d861e143a247bf87c232cc0028ce68f4b0fa41f08d248f37068c0ce8d148e8b1b0c4c18e028d8b1dfc3bc8744887f07bc09c42e18066018a039c44f00e638642c4857707fa0b846998993087e1b140a687cf13c91b16227800b08c21e92170c03305c11a2e1da85e88beb175c2b2c893107110fe6998e191bfa16242c2832d074e3304040837312460e0e0348cf885c345c421f40d589ce0a3c3854073887e0ccc03983e907c21b12039c5890b0a113c2bb83fd01aa15941d3843f06660b8403985bd0b2a194432584b50d16067453589dc86232a1c3bf85ef0dc628642fa8c4a80e70b840ce8589089e15dc1fe8a870b0a03542b283a70efa1de4039814d0f4e367c4bf89e280e7068c0cb8589089e15dc1fe8a870016009401387c512fe1df43bc805918b224b44ff841900e50b862c48585089e15dc1fe80d50aca0e9c005877f0efa1dec3bc876f16ae2d445aa8b530706279430d8025004e24344d0812504f2134457b8b2f056a0b843f483108c431dec5aa877916ae1b943718b2f169e17d606e800287071624227857707fa0e0a06ac589089e15dc1fe83670f360f8406a89670707260c3c28e1e81ab1e6c1f0843f06721624227857707fa2a1c2fa87a7029a035402c86210fe903562e1877d0ef2105c2f787bf18b2205c26787db0706002c06a47f59c3e0c8c18d805914321cf4155893b1c3917d62c4844f0aee0ff4543879b07c20d9c21f85f506e6286c2f7862112fe332c3e2c19d02c6367a310c77d0efe3144199877b0b0a15dc2de85e30c421654328864b025e12d45c48c470cba1a1c718479b86ce10fc1998589089e15dc1fe877f0efa37cc3cd896714361b0c2f78c510f8a16f431085951bfe192c3f0c6b51c011f16191831b1c061cf450c8e0112760aaa3cdc77f0ef61ebc3a3859900b22d9c3c28e030f2f1b940bf47858efe1dec2de882c8e8f1ebc3bf877d0ef22d942f68b688cb716f43f0443f8e8e16142c4839f089e15dc1fe85650cb61e6c1f0843f0f0a376221fc5850b120e7c227857707fa1d1c2b2843f0bea1e5c4b3479b8b0a16241cf844f0aee0ff43a385651b9e1e161dd86da8cb716142c4839f089e15dc1fe87470aca196c3ba85bd0b121dfc3bd857f0f091dd67018ded06d6387a32dc589089e15dc1fe87470efe15fc3ba865b0f36260c1e687d90bda2d1a3cdc5850b120e7c227857707fa1d1c6f985f50aca10fc3cbc1630f39196e2c28589073e113c2bb83fd0e8e159421f83e106d6260c3d381630cb51dd66878dce8e8f113c6f0800919f11d16333880f16011b6e196832906460c6c6798ce706d646ea333c7af0efe1de458b85ef1631196e0a6879c8beb26443d7897a8acb1dfc3bc879b0f5e2cf42f68b4289df1dfc3be85890b0a16c42d981750741132e14c81ec891b330470c81551b1d113e3bf877909dd0fde14086dc87b7074c03f407d80fe01f40ee802e877b194c56843b785a2063a1bfc1bb037a07440a742db870e0812138c6150ba1055e064801f02ae082c1f4817b030e)) (q (ReplayFast.packedGroup 6 0x206040844f045e1f3c1c18d32845f06843bf877b0762065e0cb817a83431b9c0bf4081810201cc19a844f0b1215dc1c1840303421ebc18841a180e602042c4844f0aee0e0c20181a1228a1cf4370877f0ef615fc11785ed16ce1b8c5ae850501b61edc4098d36845f01cc2c4844f0aee0e0c20183350c41068639e86e10afe15dc0d0822f0bda209c4f987b70a0908be3bf877b130906863d785ef1431065e0c0868a81030684039844f008e065c11781950f6e0c6c2c48577080609ac08d808103de05441039145074a345469b82411a1902062bb831b02361624196832903f2089c133814d06c203f423c8297074a009404043a58ef20e9448a8b56874b1de43d789f4852f1a5c69b422f8dc206840cb829703de15fc2bb850500e60cd411f822e870713d4039422f80d601cc22785c30ef216242c2857f0aee100c07e83830972094c11743838a2a006c02c87790ede094405680af0f3626bc5428b63164a2d5c09184d10a861434404840d06fb19c43ff42978afe1b842bb850500d601cc19a844f0ef216240a8823f080608be3cd8b6316ae0f341d587d88343065c02381fd032e068402381fb00d60df40a641a183420ca418d826700e613bc370857f0aee141440d8a5f0f35068637080730afe15dc3db8505052e206a0cbc6e106460c6c15581970c32371414c8297045d065e342806b00e6113c194831b032e098413189750dc20c8c18d82ab0b1216142bf8577029a058c1d4836106c6100c05784a90a0a0d7a0cbc073066a011c2ca86e106460c6c15586850e7a113c2bf857702a2081c4c088290a0a17d440d406b83420f741c18227074a065c03584cb1b810e960d0831b06521894342838304c60f741d28073066a011c2ca85bd06460aac227877d0ef61de42bf85771b7a0a6420c8bff17fa1b8c5f9850509df09ac1eb84ee88330a643bc857f0aee1ad471589170a0a383c279843b0d0e2fd21c1c3dd0c4a0e940398335008e16542de832306360684155844f0efa15fc2bb815108320e0c6de8909053214145d089170d6a38aa20cc62507ba0e940398335008e165439e85f508310f763128685074a06840398335008e16542de844f0efe1df47178dc70d4a05441ee8d9f033a2cb4595859b15b51a963128073066a011c2ca85bd0342113c717868506520c6c11382630d4a065c71989170d6d065e3128685032d1ade191831b055616242bf85770a0a384c52f840301fa11e434946a586460c6c155857f0aee0f5c1f4826b1a76141452f462580e60cd402385950b7a113c3be87790c4a38bc71a87b70d52384c23c869307d208fc69d469396b60eba312c073066a011c2ca85bd06460c6c0d082ab089e18947168dc505321a4c11381511b360674117c22f09dd1a4e31281a109963712312c1a10c31186e33d844d136d18660238073135a1de43be86a908f2089c3db899f099636b21d2c073066a011c2ca85bd06460c6c0d082ab0f561df43bc8e1f074a38743db86a91c0a11e44cf43a580e61eac6d98e1f0532113c70c87790e7a2ccc14bc7af09dd06860398335008e16542de87ab089e1df43bc857f0aee0cb41948323063606840a886ab052e386470e8e1f1b061e9c39e820704822bbc41485051c0a13cc5b1429780e606840a8877d0ef2011c35583350b2a16f43bf877b052e0e9471a8d9b033a106427785ed0f2e2d9a1d2c29700e606840a88335008e16542de83a50c32106439e83c51c6518660d08297008e01cc0a883350b2a17d62de87af033a18621d2c77d0ef2011c355807302a20cd42ca85bd0d6a1d1c0cb861b0a2a05443d5832d0bea0e941ad8991156e1aea2fac5f5027a1a3c311d10d0b4d186e2de861989de367a2fac73d12e114563a3877f0efa1de44e1448d8e8e1df42c4857708061e6c5a94297889e1df43bc804703421aac0398151066a16542de8e2f1c5a445471586b509de0f5c1b087ab06ce0e2c24685a6834301cc19a80470b2a16f4227877d0ef206843db86a904a611e411382970a2a0f946cf4515933e35ec1f2c19d028d0a5e717899f1c1d06861138073066a011c2ca85bd0f56113c0d08e191c5e38b488a8e2b0d6a13bc1eb91490d290686113819700e60cd402385950b7a1df43bd81a1222638ca0d0c073008e0cd42ca85bd044e065c19c877d0ef615fc2bb81a11c6224f433e891709e613bc0f7850513aa1ebc2f6881a83431cf403984ef07ae440a0cbc073066a011c2ca85bd0f56065c0398335008e16542de877f0ef6068471a86b50e8e0ebc34883b50bd206040bd85ef0b420d9c1a441a18efe1dec0d08c9909de1ebc3a383e502fe1b0435f82970a2a1b942f68b668a2b1dbc02c801b0c36186438b87190fa513be3bf877b075e0ecc1da86e7159617a20d0c6b50e7a1a420cbc76f1926387470f873d00b2006c38b87190d221a5c35c86b708f22b5c1d783b30bf6104c27881a1032e1f4a261c6e702f9011e02384c30ef61dfc2c785e1076a1ebc1d744c38ef61dfc2c7882c88331eac3be877916d2016419683290b361664558869316850f766cf8e350472371a117c77f0ef208bc599423d82c625d41d4422f8bda2cc2023c44f192e01cc2e1877d0ef21dbc2bf8577008e089c0a88d8f0706193c32986491c5a38bc715822f0caa141470784f3047a0f7402c801b16c632140e187190d6a) (q (ReplayFast.packedGroup 6 0x166402c80bd0a6e133c036877f0ef61dbc64c8e011c5a44ac1b78c530a1a17e440382e910761d3213cc163005d09d64108196819f011c2c4857f1bea0f4434540bd817a0d9c81b80ce838f388c35a8e2482070d9c02383ad076a0d246ee8503067610e470340cf808e37d488f868a817b16641b3832d06520c8c18d80bd0b9a173c1da8349030e2e7a05ec36707620ed42e58349012f0ee40bd83b30c421ebc6f0406f877237b2036c1c700b201b437183b105c201b438a81c700b21b9437083670efe1df41da806f17ee0d24191831b05560f1405e406f838e01b402c806f0a8225fc02c406f85c20d9c1da806d0692033c26784110e361dbc3ff809722b201ba067c3b9192101be37081c705c2016403686e30e361c740678715077215fc2bb850500b21dfc3be877b0ef237941e086470cf601bc2a186a914c21a1c4cd40cf8efe298c1e0806e812f0b84036871b099e1dbc20887d108ae201c1da8715038e016437186e106ce1dfc2c2857f0aee033c13a850513aa0d24066899b15361cfc343810318da025c25c4275866e06241da82e100da1c540e380590dc61b9437083670efe1df43bd89d50692266c3438beb0886150c33d8be706763792067c8231076016437080470afe15dc34286c7060609e413a915b0bd6033c28283370c9a462a067c77f142202145c9406d85c2071c02c86e106ce1dfc3be877b0ef21dbc2bf857706460c6c64488b5099e01b42828c7f0dce14dc5fc85cd0b9e0ed4208850b06920dd434280cf14ca033454e84f10d52193c15540cf82420af401f80ce89e31dbc2c48577023e0bac40387d11076115c8ad8105020617ac021809708061e7a1bac77f0ef615fc37085770a0a31fc28580590a6e1df4644876f0b0a266c39f86890d0e2f1463984b9012e02b40578a17153a048c0818311891e15ba036c77b0efa1dfc0e38c89116a0d9c1708597062201b42ca86470b9a0ed41a4899b0d6a02f61dc8de480db163c3bd877f038e22d42ca859705c20d9c49483110dc2011c2c4857f065a0c8c18d85c106ea2fe415580bd031e0f4458e806d187902f63bd877d0efe32241b3857706360f141b1836109520fe4302811b228a02f43128b6686eb011c3bd877f038e22d42ca86e10b82165c17083110b9a173c27883748c4b2a74022893689e306041da836706c218140bc914686eb0d9c494806d832a1dec3be877f191201642c4832d063601b403f81b7126e052401d89cf17890c463bd877f0dc20d9c3be87790f6e1934354831117f21b9c63f85430b9a08141e086da86231df43bc864d0d56011c196832306360aac0f7899c85c3071c37080470efe1dec17088b5062231fc27986e71c0e2fe41ba8e250f6e19346fa85950d1617041da84fc86eb1dec3be877f19120164370804706460c6c35a86891c462f143238a7d0cf90c463bd877d0efe071c1708c8900b21b84023857f0aee14141888e250d6a1a1c7118c730c8e150c33d43118afe15dc2828367008e1df43bc87b70c9a37d4354836b0a8608146ee42e1838e08f402c42978dca011c3be877b05c207ac71181ff0c8619f211ec6e30dca011c3bf877912fe0f5c11e817f131238820e3c3670b3218940238297192a105c3b786a5076a145c1888e210986071c31388170d1637d41a48ddd06ea201c27890368d170d9c023836b0d150c4602386e10b1215dc2f585c10622214c1fe897f14350c4602386e106460c6c19a8ad512fe0ecc27384f30b2a0c44703865505551a9602383af09fa0f5c1b08852852f166430a85c70e2a171435b86e50dc61a94370832306360a5c37080470efa16242bf857717b20e0c1e589170a091ade37080470b1215fc2bb832306361f641e586a5078a245c155850506211a962618e2a8c4b16643708367008e1df43bd85890afe15dc31286a50c2a172462083cb040a1adc2828c8309e613f470746b7889a16242bf80470ef61df462083cb122e198c71584fd8efe1de41d783b107ae1b9c27e860e8d4b16641b380470efa1dec2c4857f07a233d462083bb0d170d246ee46258efa1dec45c8779191e011c312868b0d4a389439e84c31c411a9637080470c9a165426185c08d171b84023877d0ef615fc2bb8e070a0a13cc64146258c2a174c1da83b906923784261c4c30c431dfc3bc817b13460eca30cc3670efa1dec494859d0b322bca0cbc1630269011e0cb804687bb0f5c075c3b5075d011e0758047065a0c6c1ee40eba2e2011c0c8877f0ef616242bf80ea8beb27ec35545438afe15dc21e850489a326dc709419789a20f5c02381910efe1dec0cb83ae89df122c3f944d18efe1de407f444f844e07a220cc1530f790e962dd859483930e940e443dd806606f20e4c1c90dce275a1d2c77f0efa1dec1d286e70dc62fe45fe859b159d0e963bd89d50706166c57586e515990e0e3be877b19061b945f943118efa1de464286e717fd0a5e1e282aa84d738641b58dfc845f1df43bc8479174e2782040c36b06a901ce0a68d9a80d706940a14047810201ac0238073066a16542de8ded045e05340b18007199508be0398081045e0cd402385950b7a01ac3bf877b0b1215fc6cf819d01d705ec0c080ea847b05fc3d783b2845f02040238073066a113c8c48e2e810301cc2c4844f0aee020427a8402810301ac03985890b0a02040a6823d06c1) (ReplayFast.packedGroup 6 0x1ebc64f8522812f09ac04b826b04aa0f0467f40979bfe1dfc3bc83af07ae0f8471584fd0c1216fc719406f84aa09ac0368597008e1dfc3be85890b0a15fc1e5839f052e11e40378de50772300c3ec8c050c2a1a1c7158e31158a0ada037c5890afe011c1e585850b2e0e7c05e83750ef61de404b84e702fa0a3c373870b00dd0a5e03682550b1215fc02383cb0b0a165c1cf826b052e02f41dc8dcf057a0dd63bf877b06e90af604b83ab06a502f63bf877d0ef6300c6038c05057a19742cd8b07017a2dca14bc5850b12165c1cf8047065a0c8c6f283b9057a063c583425580da0f6c2c285890b2e0f741cf804704d6388c036877d0ef61de42bb847904aa0cdc14b86a91c4a1ad46138c250b2a08f471385a70b7e214c0a983fd12f50a5e023877d06460c6c32686510caa389471382ab1b6e1ad414c8bd284ab11e40238ddd1c461df43bd87790b0a15fc703898704aa11dc22a86a90c9636dc6098c17182a0a5c71343dd808e01b43be877907ba36dc1ed847907f2261c354864b0d5e389c11384ca87f3011c2c4857f08ce0f448b143dd87b611e412a865520dd09560238255130d0f6e02383571be909ae023826b1bea0f6c48b83dd07f2011c3be877908f21ea44c343f9808e245c703877d0ef62ef41a2843b0cf613cc3228e2687bb09ac1ed8917040a11340238e07136e261c21b43db84d601b42cb85890b0a0e7c39187df008e16142bf85770c86191425a89871c4e14144e543758b92172c61042bd8efe1dec60185c7180d09ae036826b0fbe1dfc3bd87790b0a15dc191831b0b1e190c32286470c9212d415582bd0c12182c1eb8191075e0ecc0bf85c90b961b9c4ed8c72857b15fc2bb85050b2e011c2c483fd13fa0af430a83e118aa28644ed42bd8aee161425a837484d71dfc3bc85890b0a15fc2bb832306360af42c786430c8a191c32484b50a0a0aac0bd81910c160ff4135837593b224e471742bd8e461df43bd867b089a01b43bf877906ea130c0bd817d0c42064414784e70c1e1c2c1eb8e03075e0d4c03782bd13b50dd63be877b0cf6113403685890aee0ff413583751bc20de61dc834286eb1df43bd87ba84d705ec081c047065a0c8c0c78666817b04bc569407382a604da036c77f0ef201cc081806d017a16242bb83fd04d601cc28a8191008e1dfc3be877b06ea214c30a8c89193e172c0bd437585c21452135c58900da0d9c2cb80470afe09ac1818de080e70dd4036c36700da01cc59380471c4e0ed41a4806e80e701cc3bf8779020716fc305913707ae0b82039c07306f2383c081836706c20f5c1b18479181e1a4c6f04379820602f41b3861515aa26542d1819102a605340ce83af02af0f0466d4073820602f41b38073003e185456a89950b4606440a9814d02ad01ce3288be90f6e040c03986151c5901ce08183350ca21edc05e83670b4616540a985bf1c5a2b544ca8191033a01ca174c7cf1a65040e1b3836107ae040c170c19101ab1dec3bc817f01aa0eca13ac23b0d29079e3bd877905c205fa081c04703ce0d9c1b083d706c611e43bd877902a2089c0818db704ea381c0f682e1851e33c213ac329063609d2081c22708f2011c3be877b0ef224ec3298e2502061c2c0f7867d0fe6388a081c4e7020509d63db84a904c5079e05e8047066a0cb418d80cf0372388411f848c819f1dfc3bc85bf05c2182205ec06d06ce011c06781e7017a0de471340bd83ce033c2cc8059017a14dc03683670b2e1dbc196832906f2326c6cf82e902ee332c30c850d04e90ba61748b2686f30cd42c4857706c20b8468e42e9876a157c0374275899e167c1bc88070286051441d82e904e90b863bf8779065a0c6c1fc85bf036e182a0f3c1e7019e0d9c1b083d7017a139c03682e103221dec3bc83db15ee1c2a1edc36707b50b86067836706c216242bb83dd05c2100a1eec0cf03ce0d9c1b083d700da1dfc3bc860b0b7e0f6e6658377075e2adc6f642e189ea033a13ac6890e99015e02b83da80b716242bb860500b6100a0f3c04704e9033e05e84e70b2e16643be877b0ef216142bb81e706ea192c38386ab0d5216fc06782e107ba1c8c25b43dd808e16242bf825d07a20cb418d81b906ce011c3bf83490f3a208457f8b4685c30dd43bc877b017a139c0f3864b0e0e16fc3be86a90d561c2c147859706ce011c2c485850afe15dc17084b704ba0c0c3ce817e85c30dd406783dd05c2359a1eec58906ce011c2bf8dff06d60c0c6f242e183ce1de41ba864b0ef602f427387070b7e0d9c1708dfd07ba115c1d7834914b5115e1d587af193d0f762c480470afe119c1e542e18b1215dc1ba87790ef602f427381e70c961c1c2df83fd0b3e16641b3836b0efe1dec17083dd0756314c572865d0b962e240978b1687bb1dfc615834913990dd62cb806d06ce011c2c4857f0eea0c0e1e88348857b245c26841e78b32016403683670b2e079c3ba8e35040a1ad4343844d1c66245c21b8e1283cf02f4273859900b21dfc3bd87790e160a3c0f3858f0b261914329830306ea0af489d83dd0c110dd635a868903da3702181c7e11bfd079e3bd80bd09ce1de4385828f0b3201643be87070b7e0af435a8689060637fc33e81ff078a079c6d443038ef602f427387790e160a3c1b3859705c21a2c0be8349030e1b6a170c0470f710af62c4857707fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x377200dc06f008e16242bf805b0f560f2c00d805900ba1f6439e8e250f6e381c27981c680bb01bc02d87ab05610166037805b0f560ac40e4801b0b1215fc023806f00b61eac1e580590e7a1b842bb805d03e614143db823d1bcd01760e4801b0b1215fc023806f00b61eac1e580590e861d042f5877f0efa16c43bd876f065a0c6c27586e3187a31042f786170bda2d2461681bf00ba0d6c0218a95186e047c08284c7062107ce02c85eb0efe0cb418d8c390bde06e45a241c992ea016a02cc0590fb1006e0f9806f00b61eac3bf877d0b620e4c4ba8255052e0ae400d81c90e2a001c66241c98b1215fc023806f00b61eac1e583b90fb21a143bf877d0b620d9c1c9877b06520c6c62086890d0e2ec461b8267000e0d0c2548cc508aa32da00dc77d0efe016c2d981530b6201bc3d5877b0ef237946b787150036050c0c881450c1e1a3434481c88573095402d81f30b1215fc023806f0f560f2c3bf877d0b661b843bd85850aee0ae46f38de50f6e1c5428284771bae13cc61d8c7f1906318c2e4865f163604bc5ca42b983e609541dc80070b1215fc023806f00b61eac1e5877f0efa16c41c986e10ef615dc6648cc50f6e1c542828cb709e630ea14bcde1000e330212ac1f30e4601bc02d8975078a26ac49885890afe011c3d583cb0dc21dec2bb850504aa13cc15c8e110fb2256c3718bb084ab01bc02d8975078a26ac49885890afe011c3d583cb04aa0b8448483b9133635bc11c8da484ab0f14370879283e7016c370806f008e1df42bf857703e6141470384f312ea09541e289ab02ae38944938969177e1a1c21d4255808e381c279857f0dc215dc282806f00b61eac6ee858907961614711847708aa0ac461841f380b601bc023877f0efa1edc71085b3098606044ba804702a636240a28139042e249a0e4c35b18ed071e0e483ac82af1df43bd86430c3501c602385890afe0f441d8843901de0ac202dc1c70dce0ba40be8157038e011c2c4857f07a201bc2af8297065a020c191818f065204e409a916302ee016c045807080b70cb41918047031e04e41d585890afe0f4437384e70dc201bc19a877d0ef60c6c3718255055607bc0f98303000605442ca805b18ad0956023877f0ef6247c5fc803b04aa33d2181c32d0646011c0c781390dc201bc19a831b055607bc0f98003127605442ca83f900b61a2452e4297865a0c8c023818f0dce139c370877d0ef60ca418d87d9103a1b8c155829718822c4c0bb8139127607bc1fc868917610ba60e380470efe1dec2c4857f065a0c8c1e582b1031e1f643718b13187a0ebc2f684fd0f810ae60238e070772375a0e3c3b10562071c370806f07620ecc1eb80fd0a86357a11ec06f0f6e002468141c7838e0ec2117c3b303930f5c52880fc838f0ac41d883b5224201bc02383b5038e01647039163089a08ba0e3c06f076a157c0e380ef0571071e0ab8047065a0ca411e828f053207241c18db702ee0f1449d81c6847b08f437642b9865a0ca4191831b078229bc037822f886a11e48a080fc82af011c70a83030762011c70a86e70f9633ca037c77f045e06443bc8157027601bc17487a709a2183a117c06f045e0ba470f8157027616242bb832d0636115c1fe81b90572260a22bc06f05d208bc70f84cf09f90ba6278815702761dfc3bc85890aee0cb418d83ff036e183c17442b5856a1f4a117c22f02ae16242bb83ff22720ba6246851502760cb418d81b7008e1dfc3bd82e9227a2d5422b8df48a2b1e944c98d32891b16242bb83ff00de0ae4246422f89e200cc037877b0ef2000c0ca85910b2638141178c090e0d13c6019877f0efa16242c285b30b6205d48c341578efe1df427885b10b6616242bb815707fe16140ba8c67074113c60ab806f09a30f5c1d784cf808e3854181c3c119e5055e03781571b06133c268830309e1123670c80471c2a0cb418d8d2b037a068c24644f1808e01bc70a85890afe0cb419183cb1bb20ee40c78b0e89a301bc6f9877f0ef20ae41f1860f036634aa181c047065a0c8c181818f032d0c0e02385890b0a15fc1d38302899f011c0378e15030e33ca0abc04712ea1fb44ba80471b12055c4ba8d770efe1de40bd81910c1e343c6c7448d8efe1dec5aa8457875e17145a842e98f360ba21fcc0471c4a061c68143dd8c962fa2103c77f047227ac10385ed16550f6e259826086eb12a422542e18ef61f6461d86e510390ac6196832906460c6c15883c123760ee4158c0470562377215ec25101610ade2c48577065a0c6c20181bd0d890ac61dd8cf4852f1dfc3be877b187a2b842cd8c4080b301642e2801a84d7011c3be8779044e08ec15842558b92171c5ed41a188d2111a081c047065a0c8c0c787dd13be061c0d18cf880930cb41918047031e0fa43e0890700922be205ec3e306a9025e1eb835480df025c0378255017a0f5c1d7877f0ef20f040818d070b7e0b8430540bd808e1dfc3bc860f0c1206442df80bd0f62040e4aa84c2817b120468381a10761025e04b8255008e16242bf857707fa0f4408180bd0782339a081c32d0646011c0c7826b07c2040c3d0426b865a0c8c023818f0efa1dec3b78cf90f66325c1d781870fb20f641ef8b1316221c5439086b50d7e25043a441038efe1dec30a83e118a6172c0818994817b011c3bf877b102a37f461e8c2b0e2a) (ReplayFast.packedGroup 6 0x1fbe17687de8fdb15f42dc865c8fd308ec0f447e18772343a268c24909a2053a3efc2ef02a11f763a987068fb304ac094808c8fab06440a547cf86da39723e6c25303f11f162438436871f0e3c24f83628f83126c22f84468f7f0dac27d47bb87260d8a3dcc48917c11ede1dc8343181e0d4419f47b38d661ab23c3c1d5036d09e60b182788d6f0bb435b40d5823e0352302c1630c091636199858c8c330eb430c41c980ea07220e1c1c30f0d1a3613e868c8f6316fc8c7451b8ee6146a3c8c6750f211e2614587888f5f11d410247ab8caa112a36ac5bf0da911761cc845c840f16ec103423d8b7608f23d4c64b22cd0c0e32583028f4f1954568413f851604fa33bc4dd0ced12fe2aa84be8d130bfc3444617875a185a15bc4e1056d095614682548b8f0ccc2e342e189ae0b82154c52b05511e9632a81fc8f4719540fd47a189ce11e4225479f884201fa3cec62d0b651e6e06b80b08f2f12441ab479384ba05423c8c2cf050e1cd42bd86de8f17073c0db478989ba04fa3c3c5f10c511e167dd83e11fa91c1638282aa8eff12cc1b1477d8f1602fa3bdc5bb0f0d1de62de862d0b2a1dd437885e08eeb16ec316860a8d2f1cf434b4075824e04a4071405b80b601d23b7c17502691d261f483ae8e8f20043a2c7f109291d0e102836718a91cb628f872c8bdf1c742f747418242049408f88cd0046289a39fc547096d1c8e0d185f88cef0a1c33b86de8e430764041471f84ba151238ec363083a03f238dc795084210b430747198c9616f438847178b7a1914395870e8def147c1e846e788aa2eda2c6c51f040a108c2c6445785da04e422b813688bb117410246db88be126c22243db864e049c18c812b01620f6c05946d58ea61822362c12d025600aa21dc48908751b0e093812b0f111b06366867c8d7f1c542e94099824e04ac53a809912f90066096812b157a270400c891880af108402b46bb850609ec0a746b9842e04da35bc049053a098a352c39306c11a56014802f08561e52349c8f90132232a346c27b026d12fe19a85fd083e0ff225dc4bf0ae612ea345c335083a0ffa344c55902351a1e26d84d306c519ce35886ab093a1b7a2dcc5710afa100a1adc18d031601221a5c2cf0b71041619a835b020a0d24292834a856303f4306860f0b7e0ac2333c56f0fde18fa320c6410fde2f4232ec36101fa13541d4432383aa0c8c2b783608c4f0cbc341462589ae1b52310c25702a1186e24484368c33058c0cb8a6b173204dc0d886050035185e0b1835d026e065c0a782f504f6006a302c2790c0309fc0a74279805219e413c45ef87520d8a2e5c5cb07d20f8c84445cb9f420f847cc45c982ca0a040a745c789c213741a5459f85f21da22c6c54700b21354269834a820b04142a7834b09a601622c4c4270105161627984388aff04e414181348aef08740b8c171026d15be214863e8ad3058c28a4545836605422a1d08506da41da291c52500b1145609a82cb859604da27ec4b301690f4e20d8402879f0f4c2be83ce89e31aac35884d70dbd13ae2aa876a89a30a2405844cf89e60eca261c2d3009112661f483b2891b147c1e6445784fa0fe2057c2f7015e154c08d44358aae156430843f983ae0b1402443dd82ca16da1e5c16502690f1665283ad825a04ac1d642bd824e04ac15e43ad82c600a21c1c129025645ca1a6c48906b10cc615580de865b04a4095808e8653178c2f282cf0a561cd2191c41f0c02075431f431b884a18fa188c4290c710c0e3a986a885d3182c3088b2302990b863508ff68573135c36e42b785162012158c55105f21a9c3b442a985a6177c39b429782aa169a142c4d509c602d2135c4b301f9095627286de847b18b410382fd0c11081e316860c83e7118c0f3c093011e0a148b540418c5a179200dc01b0081072600d8b4c838f006c24c415780362e8a082c01b0699040e00d86f680df006c546405980361632024c01b0661011e346843a8037012400d8059008e1ec202cc049003601646f6801b0092002468340598092006c02c806f030e341a037c049003601bc02c87ab1c3e1dfc3bc85d10c2a38bc0bd89a3075d01260378335000600cc0378059009244e45f483dd07ae194455a80590192340a024c32d063606f402c8047064645140c7804907822bfc3d981a319a103562a282eb1351033e516809912a101c6512809b128d017628180e080930cb41918047031e01642c485770636100c0de804919a234cc0c382b68093011c2c4857f07a20164024810280b715a43d14059808e006c71380591c0e016c3bd87790a060aa4385405b808e006c71380591c0e140c0238db70036389c02c8e070ca201bc19a85950ef61de4385910f051e355413581ec80b3011c00d8e2700b21dec3bc82a90e16139c0384059808e006c71380591c4619143ef4059808e0164712801b1c4e01bc02d8479091603f41b18d5507ae0d9c02e89751c2a1ad406a8191029a01b60a985a680bb01bc23c80fd008e016400d8e270b1215dc194831b04c2263c067840280b7011c6db80591c4a006c713806f066a16242bb832d06520c6c02d8d8904c2000c01980cf0ce606e420182071c41016e02380591c4a25d470a806d0d6a169c5d7869480b3006c0238e2700de1df43bc87b707ba192c7038e210d5211e40ab8e23086e079c22a87af0d26)) (q (ReplayFast.packedGroup 6 0x2243e3843311b9008e011807f0f2a21b40e98a3b000629140bc80d714a517c6467802314690b1e057805101520bdc08d855701fa15d40128121024a0b1c4678a39146e01fc1a881d31a3e028451942c786ce014405482f7023615d40128121024a16740b3820993be00b20b3c8e310ee01fc3ca800303a6290406b8a4b02f22962050c191033605346b84055833635c2028c02500a20484091811f127e049445e884f000601544a181d900fe1e7c213894f129a03641d5895280ab048c0908025109e047c49f80510006049445e80a1085601fc0e980548143048c0908025109e047c49f8051000600bc4cb8055928a05e406b894880a304840918025023e24fc09288bd00a2213c0014025804a0bdc02a82cd023a09ec02480a1019620740ec80cd02ce1ca2050c167004a0b340918125019a0bdc08e827b0092207c4f9867880ab17c45e5802505ee015405080cd02120ae2050c5f102ce009409180a1063e0b1c48880cb0e35028601280550be2059c17b8123023a033402480cb014208240e9881f83a200a202ac5f102ce0094192827d11920334014805500a21ca6091871b8142082610480028cf3230c4608179118d17c60b3802505ee047434689f282cf009417b811d04fe02a40668085057217c4168804902ce073c52d45f1804a021417b827f015203345e582b88b33164419985e30bce14b421283cc85732eac12f420990aa05e442b40a190b6000a012c125023e048c10488bf10a21ca44ab81d9004a23ec4b0823f0cf10096091811f04121a3409288bf0e52255c0ec811d05a2012417c897300de257c40e89590a722144012812f02c605d442c896112d61ba440f80a1047e096c05989df0f3e1c6c15c896d12ca25bc2f885991c2d207e555835f1b3a066c69c40a1844e099438c80a11ac11ca608f81230412214440f818912be1ca450d481f83021a34092811f0246082445f8851023a04cc166881d12b205e40c4895e8e53265c42c835e8413289c04281370612159c042811f024a23b440f88ff010e23dc330830d0412464441587290b8621040b68189076e23bc474481f810a207c0138136903f049408f8a2714c623a404388f71082021406188f1040a04dc0eb816314ba06241db8033103e177c4758a2511e5298e092811f144e21040c488ef8302049408f8085018623bc0bc88eb103e04ca40ec2f51039298619d8dd094bb049408f884100052206440800290fb21f40014a5b942e2dd40a68266944f00840428136944b0cec68c819b1ad1286e0bc8958943314b41e84a17829a097a4efc42d13bd28460b6813493bb192410c89dc93e70b4402481d713e5282e0eb83b693ff076409a49f383b200a23d5c1ef0f5627cc04580e301ca00cc05746c984fe1b223fac27b0fe927f62dd8631065127ee0d48b8a848f121c11c8be509f50836123820d03f127de0d886208d2b030c34a49f58c9207ea364c4d90d9127ce32a844893d7091410681f493cb19540fc49e38c9e194c3b349e1818602ca4efc1e100fd277622b81fa93b70bd40ea804893b30fd45ce42d38c5a17942f082d30a4e1cd23eec5bf0fb9275e5d2867e93ab0eec1d849cf84f60a0433e49cd844e269a291c2050692134c29149cb81be153407249c982ea1ae24e1c2991c9d03563b880d48c0b0c94302458d8b1a458a078c77301e1270632687cc838710340e140bb814602ec0f449b79a2604e24d7c6450b7a2a92383c72b0e0d26b62148276817707fc05d8090935705d409b46c18c861b024bdc97b04dd26a6395919e934708e461749a18c5a16c24cec487106109be1aa826f0285266e243833e83cb06744c8407383fe079403949919322264e0ff81ea932311fc09b498b89a61ab231ec259035e0542050c11f024602822dbc5b703be18f24c4c6430d9a19ea4c3c5bb0bcd26162448c5a93071cac2f04981843204e24b8c62d0b6905c633e817112e109be0a9826e92ff066c7e5497d85fe1db24bdc6130bf124ce39589330e2d25d6395868092e3137436e496987763c324b3c1a302fd257611b83e492b7454424b495189e644ca4a5c3290271251e2a8876a852b0a5441e4939875a24e24a0c6431281123e247883c92831b3433f493d88aa1fe249dc6cd0d5124e62b48a6b02c6065c0a78137039e0bd435d8048926f108c32e407380e6051249ac6bb0035242635686a9121203f2499c70705e61db2498c223027124b611b838c92530bf430384ea924f12b4491c3f501f9247e169870892330ee448a44318862032248bc3e90bf1245621b84791591244e1c8836292230bd40db490f8d6a122c13a490985f213aa34bc23b0d2d241e24e8362862318ec18881e103be00b2481c2810dbd1ede1dc83b1067e10cc3db4901853205fa47ec3d7131523ee1b3802e91eb1d4c38848cb83660ba2464c0290cf200ba45cc1db17a120be14a882e880310040a240a7892208ec05348b583360aba449c1910f25214e35985a690770fac0d189948ed31da4174483982c62c2a04bc36b012d20b6244833e90530a640be482786da0d52411c25d0d59208612e814e903b074c024481b84a61ab240ac48906ad204e2b8857b096d203e02491b10b0e12da404c4a906c5201e14386de8f9f0dac3e748058356052a401c259100306c40a847fd8b0612f23fac2ed00911fc60a88b1f0299) (ReplayFast.packedGroup 6 0x84c093812901c2004c1098075024e04ac00083db087e02c200cc013066604d400c81650ede0e0c1edc54d0af204b42c5832b063235941ed8cab047e33741ff8da71a2e06dc1f1819b00d2243200cc013027204d4199821300ea15340938321063204ac05980b108f2089c0f782ab1b6208fc4cb8d170aca1e4c1d68dc3195600646d386c31b5610c46da865b0fe636fa2b2c54d064e0cac6b2856502ed084e1c1854d024e04ac109805d1a2e166c05942138a9a084c6d1801309ce159c66e83b1026a0ccc2c5832b076a0f041a48db50b7a17942f385ad0dea0e9431f42138a9a049c095856d006602cc68b82130b3711e42a686c31526369a2b6c5810b160ce41e6801319ba049c09480df0ada0a3c37c859b0f96179c6da405d806601722cdc32106321c122b5c1290256119c0474565825a049c09580b10052089c521454d824e04ac2388227016111c668987d887db192c8c44331834617ea025c1650295004e009804b013306448bb404b88e2053200cc5870af2162c1a7837307fe0e9c02540138662153404c80131ae634fc00c8d99092200cc5498d108033167404c80130662060400c83ec81330e0c2a68001064e049c190832b063204ac05880b304c212ac45b85650acd004e0c080130b3a2cfc685401387060c9c18c825f0ad60cc42a68383002500661c1854d00020c8419587b10ace19342cd40138302161c096858b02561f64097802900260e9c6d38cab1b620dcc0aa8099003115ae2b587d88b3b00cc2a6456b87060c9c18c825f0a9a0cc40c085790642162c195812f0b3a17c4019880b07fe15aa2f8d12f1b7516762a6812f0302004e11b812b025a00a40078b3f00663282007c12d0256003c482800d12f1003e096812b0026003c46242978d6a0a5a2cdc3a5031d0fb62bc858b07fa0fb46c6456d80ba159a2b5c207031d15360c0817d051e049c09480de8987049c0948a47008a28aa1f6c3ed06560c640dc812d025215346348d11199e067452380391219116e328918886630e0c198818108b6130c59f8d8c89870c6419a812906420cac095856b031e16ec2ca86510556130c03a456b866a159c3d88567155a0c6422d80430f160cd42c385790642162c2c0832b07b6063c25c856b0ef230741e6456b87b611846b28d991af2364c69f890f1afd159e2bc83210b020c64155850500e9116e55c803307b6344468b892d1a150cc61c1856303020cc422d805c86630c84195818f0ac60cd40c0833108b700cc8978d10866315e409381290b020384282845b23110176093812906420c6402e83308acb16542de818e8ac7068c8bb454d87c20fa4690454187d60d6226fc64b0fb9130e220808e809704b4093804a88e304bc3ec42138672161c094858102561f64047822508ed012e10984711216012c4784471825a049c3cc445b8af2049c09485810a0a1c0c06f43ed87da37e43a48d2087db2f1c6878d2e870311ac2388058861f193c0fc430d85160c160eb8176858f171c15b8389100e04da13fc64922a907361c5838902ed070e0b0814e82f304dc09c815f098505ae2a784b882cf171c36e415d823a054417d804882b705b44ff8030816f137c05b4159826e0fe409c4121842e279208fc253023b053c0e88150815f16f43c740ad8c9e1f32052c165026d02860ee808280ef3e3c1f08f8680ab18fc3bd8bd080a315043b881cd0bda46f2012c53d0dca1d343e187248047015417b805104fe008c0928025024201dc41f823e80ef047401080770a2a012202ac02500aa008a02bc35107d90156090811f10ca08fa011c051004a15b41878121024a047c0058023119a1d0401089df143e28bc2ce805514561e7c02b81d91446288405087ad10222a0c31581a3030e3332050c30f061a057202ac59d024a047c09088cd0ada15ac187830d00aa28c417c80a103862a0c51185eb03a606f2050c2f904fe205c40c87db0fae0e040ad8351027628b405686a704cd01562ce811f024215b42b5830f061a048c11385ed0c52205c40c87db0fae0e040ad8351145a02b40528c2f1a11008e02880250ace0c3c1868309060a158c090812500160bdc05480af02361a242ba854d0aae056402a802311ae20fc46f88db11ce23840138003119e035c46a86e90cf202840b381d5037a24442f5813b0e9e056c3eb883c814315b418783050ac617b431485650e9d015602880a905ee046c057855701fa15d434480250242049402a802113be01fc3ca816703a6183c0b580a110de291c51e800302f2035c52a40a186a202820b5c873147e2924001817901ae295a050c1211a3e37dc05085ed149901561b3815900a202a417b811b015e155c07e80250242049446f88db06a237bc0168d1f004a0484092899702d60154469415980a202a417b811b015e155c07e854d0aea1a240128121024a165c0ac8021004e265c41f88df11b6239c47088d711a6000c1a885f301ae37dc46a860f075605e40ef88d911a217745e841598b2e014405482f7023615cc057855701fa15342ba8689004a15ac2b3830f061a0c2418285630242049400582c70be2008c41f88df11ae236c47388e1073e000c06b88d50dd219e422d816703aa18fc48885eb02761d3c41b87ad02b1116e19c85970b3617b4472874f04aa20d432c84752386116c46e467991aa09fc50b8a5b03c6))) (q (q (ReplayFast.packedGroup 6 0x152428e86870091055e16181568ecb152420d80488e9f1d942a5855108891d1e27086d88e8313744c547298352052a392c313063e06da38dc3c3030e174a382c68704091c0e19989f50312024a37dc1d1036e0c540bb41f183de07c43c7402f826e00bc04482048df3077403d46f5819602ac047430b86c203f41c384af0091056e1448176822f0d14061830b02b6109c03f8179095e030c4f0802b022e01e40bc40c786c6278405980c707510a1614285ee8dd3017c29180668857188412b82fb016100a6061802f005210ac1cf46c58e261992361c0d913c11ade1f08354893f127c489469388d2359a344c0fd0e3a016233cc3c10d7d03ce0ef827d007d016e079803700b518ae0ef813f0b560152314c7530b7e182a02bc40b00ad17c617881cf062606f2006c00d04fd16b6145803e8343191c0d0456f83be16b42b745a989920cec3da459d8b522a421ccc3990409166e21985330e8d163614684e522d5162e21387208597076c2ee82cb031d161e272828d0db1015e29d805688b3116439245818b5e0adc36e86430d0115e636f817703ae45322b6c2c305de00fa2b5c139026e07d43ef80748acf07ac21c86610dd90ac615881508acb05340a78137026a06fe17a81be8a9b18b407f4543833a05fa291c4210141130e377817f0e76064415944b9895a03f2251c23b046e3a2a238c45b1d1e3a441b58e9488b7150c1b9837720e5115e7f78ffb090e3fc221fc7870c11101627f844a87f3136c22343ef82f208121edc3ef00910eb6251804884e710cc6ea8ac6818309cc060439389ba02521c4c5030df61eac5554383866e193412e84ab0172274422543818a9203f21bfc0fd0e3a1524024435b80024582196c10901650cae15e89290d5d0c9e32585bf11e90c861ca83488307153c1a4841b03050c661c9802c84bf2ea40fe423189a612d2109c36b0685073644b8594838f0b0c01f400d801a27720dfc00d1269060e006852282f300341c0415d801a05e20acc00d13b5055e00687f4825b00340ac412b801a0572094c00d0d6d049e006835a820b00342c64103801a115a067c00d020901d600683f88037003400d4071801a071a034c00d02ad0176006810280b300341184049801a016201fc00d009100d609a83490bba16d2018c18b03be04d200cc0330222060a009c38b1011003e27983b0801b003402e832706420cac18c856b0706003c53780130692084c02e8205089a01a43fc8d0080270c64193805d0ad60c84195800f14de01a41c48ce506ce2052007c00f070601742b580690032161c2bc8005196a00c40098389037e32c425b8075091200fc0674031800a32d465580690032161c2bc83270632098c25c8cc7091608ec067401380ba0d241c1856b0425003e02e812d02560e740ba8030801b0034007805d00d200642c38579064e04b40938129063204ac2b583830026098c25c8034802700140df8012806b00fc067809b00e200d446241bf825604a404681ff070600641938319044e097c1d681e91955004e0958129011a023c33b838300ba15ac19984050025033e0968129149e00d448d403f80d204b409381290256027c06780350d25004e1c1805d0ad60ccc00c832706420cac18c823f0ace0af41968013037a203c1a4813502a20732007c05d066601a40968319025600fc672830b070615ac66e800f037e089c11d81511a0208fc2b387b106fd06fe1c187d903fe07a466e400f99ba32740348019064e0cac18c8cd704be05dc11b800e807f0174034832706420cac18c83830ad6337453781bf19de01a464e83731029003601f800d00ba08141a480690d8a32e42b5838308ea32d46558cc3121e331c109c32d0acd01d603480190b0e15e41a78489096e01d2006c1270256084c006801112c10cb6325805d0666162c2c0918907a100fe02e80690b0e0c9c094832106560c6409583db08f200fc19683830ad611d466e8a6f0dbe122c680808d03fe159c22782bc87b70f6c01fc05d025204ac0478345002600fa1edc05d064e04a4190832b063204ac2b58a6f055b2ba40474075825a049c09488f9006a28b202ec05d0b1616041e6405d80260f6c670843f00ba45346f1405d80ba19641568503173601d221fc3db00ba061c6ed89a9055a0cdc22d43db8012001c1c18c9d19ba01a40dfc3ad19ae08dc238403f837e04b40938129007e28a401b88f2807f04b40938129007e00ec46641bf825a049c0948a7b144200e4474405d870601a40df856700ba1f640ff83db0012001468d8cad075a22d46b543db9a0a0f1614c81ea837f368c0048cdc80d3006466980190fb201a468583831a8a0f6c147899280d301a400c812d025600240028d49194a0c2c1f18d4c80d30cb42268069003204b40958383001200146a48ca5078a0ccc233830b1a9e35343e28d5d037e10163d88566837f006469f80430af204b42c5832b0632355c0df8405034a2432034c01900d232940218579025a162c095843f061635341ff83e300d2010c00c832b063200d426183c5036d10fe00c80091a910f6e09381290066037a15ec64b0d59084e0968127025623c400a88be8033004c109854d0b0e04b409381290b16160400c83db057a0eb46558da319ba038401983cd0776345c1e58069075236c41bb892087b704b409583db005205d41c1856487b7) (ReplayFast.packedGroup 6 0x2fc5c389f101aa311205fc0bf170a30dc4f78bb1052a030205fc0bf170627b406ac0c1105e0b9205fc5370dc6456c41a88370ce2223439382e5060e2e044da8b6f013a02fa015c2d1007e0b642f585c3005630c461a8c3316fe143429b86e322b60aec3e1872680570b4401f82d9001617ac2e180d5020e00ac20484110f2a302c0298002820f041c62f8c5d18c228043b98537024626c2083c10718ca31ac5038bbb171a14cc3b9812304da02743be41078a7a00e48ad8123061220d45018a050ce21b8c39340d58a16145c6314087936a26cc24289bc808b05dc4008126807314f418f402b88221054492402593de10444f3402180aa164c0108681020d008e150870880431e24239828b03be18fc09c8bd109ba0cd41998d470dba00ac3c4865900aa0124046802300420282011c5dd0b76170c145808700460b1406a402383be00fc01182ef01a9008e16c875f0a621a142c985bb0bd6170c21a82b30a9e152435882ed04b205dc0118025114a211c447887f1146225402282de804b00e4434887510f221cc43d886b0576142c01240398822146408c803901e222c445d84c5063d04664258843109221341608024810f164c0e6886d04ea00e4422402b85a214a401f8049010e04643ca802b100605da08cc00107f604640da806684eb21b4078889c820f0954048410183b6176c5e840d58002272a04dc7550eb21b74192863e80ab015409b81df17a2176c09c405580aa0b3c14387910cee19d417382550dbe15ec26b84e11ff217642ed813509821a143708593066a16440ef863f007e17ac3a987a905b20bd413a825b05ee18440bb878b0046010c04d80d5116614fc44240d58ac2157406a853d1105026e00082eb020e026c4558881115a040443041078002226c43e889f0202217204dc5110666104419d831f11662214431809b1a96041a18fc77113610bae450885f10fe229c080c09b05d6123c08040c1899a0302173c2870cea1b5a146c4e5051a1b7216ac4110a2216a202ac66b00aa192c16a831f064a0b9c36f857b0baa1ce2173c0550cd61cac3d8863885ab015433587b10c7d0156335879100aa190c12a82e7063a0b541c986de890b1dc429e841113610b9e12a87910e6a149c2978094852b0a54173848480ab015431585d58baa1652315cbd1063e1cca02ac7910cd61b3c02a862b03b604ca335c7c70dba1b5c2bd866b0b2a17545e88639063e16fc3a647c7864a0a1c1458bd10bb604ca139c411067609ca3a6c7350e6e19ac1d242eb85d61d323d6c65504a21dac0fc47ab89aa135c4d044b78aea160c25b479f8c8a25d2383c6450b7a1c1a3ccc9e50ed704743d2430d844a45344d2830d0cfd1d9e1b58796823b0b0c3f7811d0ecd071610b84a680b7071402d47678d7600fa36ac6471ac515ae102842307a1128625084b10091137e38985bf0c961d4c26f870909ce0a3c55d843882d70d8c0b5836088bf19546b14447818602c2213d17d04a2085c2b543db90a61ab214fc3f507b5060e621818306c101f61a4842700f907f6294847683ab16fc36a861103aa2442069c21716e9027e14f8009013e001c721845501a607f40c28e45000200cc71b87671c8224541dc8e4707da161472740d38012001c04f80d3030a391472187bf1c99034e0c2800700123914720809f053e001c0048e431c9a034c0ff86e681a7001c0048e4d013e390c14f845501a6054c21b910d06d10fe61db917484eb1d8412c84f0813f0a7c0c280070012391404f864d0caa393471e827502a6159213ac36914e61ad41b4836706c611e425482751c71034e09980990299027e003800901a6085c71e81ff030a0ce422f8e39013e0fe43f48e4c813f001c004845f1c72034c10b8e3d044207fc8be81851c8a0ce41d18e4106d62f840f48479044e027404f8447025602244b0445f800e002406982171c7a08840ff917d030a391419c87c10f3239045f081e908f2089c09580b881a745f40fe8185000e0024722829f0cb20ce409c813702a6057c069845f0dbe1dac8ba87991c820dac5f0836908f2208c7264799895217ba3b5c18103fa001c0048001076e0e943b58e4881a7034c224429f83fa0a7c3cc822508d204c4069c0d301250a7e14f8799800e0024725429f800e00247218007001245340c0876b1c92003400380091c7a0614722914d03020a7c720817d155a270a3b5c1fd000e00240198c691c6d129e08181f887f31934253836307f217ba310c1af0c411d9e1b580bc8dff06c417482f902a11bce110803e83fb00240038ab91c820614722836b0006164c19b8e4309f6393414f81fd1c790a7e003800906d613ec7268be115ea1adc41684790532392471c8e4f04ba1ea20fbc40711fa263a0f8c16f0269073e133815f007d06ae18b824d02ed047e08f81f705fa070c0d5829d007d047e0e782fd13c6070c08f876b128e1d9c2b98253103603a44c086de823f07dc17e829f039e1bfc37981d1023e053c0f8813283ef0bf40fb89e315a1143e7d78fb508623eaa0fbc2fd038606ac01f821103ee05240fa41f7838606ac01f8211026d073e17e81c3039e00fc093850f0036278c0fb81490a290a7e14f803f0372070e12181c28f1f0f8c075c0eb22c51e2e2c187e2841b193c0fec20d015a094c08f81fd0ada05423bcc4a70896111c28ec0fd0e3a)) (q (ReplayFast.packedGroup 6 0x8141da836706d216840a981cb047e04dc76c81ff075e07a433281eb081a0f9c11682350569144e788850b1e1214247818585093611340a982050a1b0d9c1b445098a163c2478885091e2a085c09b815306d20d9c102844d0b0914262858f091e220ccc2cb8b03090e3c1c5f680030a120e7a285cf1108be3c0c6ad8f150936054c1b483671af9142678781a307d23c2c4ca8f0d075e31a41da81810e46141e309919489f319346b144eb8012001c71c44e58d46167a26ec009000e38da05dc44d0175135e09a8515099113465f88a7102aa1692266c1f1007d1326178818f03b61832170c15f02c200fa140c2e105021d1c1b144c18772174a05bc4d3016d104e20981e0897f1914397867c896f075c2d6449d902a2fbc30d449b826a0604414448f890e2a4a242d04b09e640fa232c71314d10f6e23c83da88c71a24354445983d207fc8bb8bca85cb0244046868703f900a624d80288437086c172445788f2263a216c29922851056233878e882311e4549440f8f8200a2205c72505e10a0e141856c87ef00cc03340418b7601021cfc0331db10e4e35a869087171cc42f1437d87c227e21a5c1550a690cee279822e86630e1c483432385121802091c1870245028e11b80a283b307641db431f8b6e16c2139c31f04e63e1218fc19b03464112187c3350c8a0e92184c67d0d0213741fb43078d6a188c3f941a5834a245a17ec1fb02060c3a17dc6890d6104961b5821308ca0d5a028c12500a10bae23689d6839f09f40e742e7870e1c12169c28b0af100662ba8018857b16ec1694287857a04e213dc575050d03ce13d80f283570c540d542e588ea1c0a16fc8390c3100862d5802085b3190c49d42c5844a040a161c5bf13b10b0628f8764857f0c8c0a642bd826a458c1a4834b0bd2179c2dd856e814708ec8244015802a028a15bc2fb05ea02c20acc54f0aa21842078c3f302b203c214ec54f0aa2182214ac41f0c210a363a984f0850f160c25b825b096909ce0ce8fb084db021405840f180c20fec0784209893a01220f7cfaf07763b9209fc53b027d078628b87770b8a0df439341d38192434a0b4c45702d2415c244906082d3122c248904c82b310b4304413f898a0d44205895b0fa103c61f9804880d73bec76b806b1ddd036e17e82ef0e11026e20d876500b21c1a00dc2ef0035016e2bd8583079900de0ed863e803b1e7c00e812f1349007639585bd1352178c212865b0666007439683cc803b026c4d4865b066e036c17f85590b7a1cac2f184bf0c8a19ec212833501e20ccc3cf82870b86196437082c30e0200fc31b863103be0784139897d0d9e01240668507006e007443a887110ce21e4436843309920afc22c401d8a362274454888b110e212c207801d00b500de44488b1109200dc43940db8b7a1cac322870901b61c1a04dc6450e5619ec4d485bd0bc6109432d8335066e03c43cf828702d2026c079870f0e12152c17c869f0eda098c318813e81e70b0c17681ef02b203cc50b4169884a02e405984e502d209b43834169850e0be434f859d07ee05a4316876c81e3135c07887070d3a1e32078c51f0a8e012204dc79f0c8a1cac33d8287135216f42f1865b03a603c404d41d383a61094199848c83a700043838717097e0b0c179806700c2074c01f40f1866e0cd425d84d70e7e1a74383409b935216f439585e3084a191433d809b01e2262431686d31266147c02440f18e56191433d879f050e0a34322872b0cf626a42de85e3084a196c19a833304e60824078428d935216f439585e3084a19140ef82230c7e00fc3ad827580d21c22139c4e1073d03c639586450cf6163432d872b0b32023a04dc9a90b7a1cac2f184250c8a19ec3cf8287013618dc28080f0813715cc04d86b10db9071e0cd889081e31c1c38b875d038d00de01b80f0813715cc04d426d8a3e097e280804882d3140414385730e0e1c5c17c875503de055c1fb82610c6e05a42da424b87d60cc210ac4ff0091083e4e082530ed5077627c8463088907361288033021213440e6825f054600fc39481a903ba017a0e6c0f5053a037a01cc77f04d612cc12e8793104202e42d782fb0d5e181c01c418384b2092c01f413f841e085401f4123878209c208cc1a31201041e30a85cc81ab08840c740c18c9a112a05fc38b0305027619980959fda021e0048eee80ab0894049404582ea0e7401a403984d612cc15e84eb0d5d00ae279913e804b0cdc32683a4804304e401081df0c7e2f44145802b004a130409f877b0db900ae145859d0ef60ada012c1df17a2008431f8055004a00ac33683a480571a04321828d012100960ef8bd10bba008431f85eb0b860a2c02a82550dae1b7c3c486850af615cc26b8347074a192c32686990d361414022800b012a0b4401f82d90056009428485130a2230ea012c0bf01aa009401c82e5104a20ac8dc888d0e96456c06086e30a7a282201cc039137226ec4d9843314c2021a01cc12300721584208915b16ee2db45bc8837086602743a240398ee200e44d88537171d0096083915b106e2234012812301820c7c2088b7a804b28340128a1313ce10cc5308038820f14dc29e8c6e81ab03546438a1d185231ec091827281ab1dcc06a89bd172e2e445be8b710246104404e859a81ab0b94330882b111a03045078a1513d210cc19d90b0817f) (q (ReplayFast.packedGroup 6 0x10242978703012a105c39c873704821d142518009225a3c82251d12d20f502561ba852f0e0602542518f7100123b5a251c4a3001224b476c44a3925a3e1204ac01306ea14bc381826500a610246e5869308f21894251809513461d32251c0530946002428184611e25140e11d8c2f1e221fcc78544a3837609cc0518b2d094630bc82444a3985e410435a904686eb1d2c00986510a06372c349837508f21cb439184a30e5208ec61783df030a12a40028ea315663aa2254cf3315663cb2251c007013e1c0439784a3185d0d1e7968215800a3a8a009c53100260d1c10a874b068e08542978335068e000c2548601030a0d8c2f7868709c6149406c80b28c030f7c39187270c0210b439446018c661cba1efc70103bb39f40028f0480270d1c25480fd09521eec00981dd07bd0d1e33486011ede3e047bf83470e061b3c7b643478cd218047288007068e3dc2300c3470cd21c5c3818601125a1d1676d80091f2d18067ca8f930c023e0a38bc6690e8a1c5c3af82370eaa132c7db475f9f2e001c72a4755846e001c2658e648e97137476e80051cad1d1604f8fb71f6a18047cb47179ca6001c7c246698cd21c5c3a284179de2002420b8ffc8e8b39a40028ef08e2f1c5c33487030e8a105c3a5474da022002477f474b8e9610b4809474b801210b47804745882e025238bc4610cd20d1c38b85d301291cb627586e39de6001473546698e5a1b8c3818737082e19a439cd07f00123c9239bcf030012105c817472d88c21cb2399ce9d000a3c92397c007001238f2396c6e30e020d1c394ce8f000a3c5a371c8b50dc51c9e3938ead0012393a393c005000e3cda391c7231d5600247264723800a001c79a471d9d1a001478a46e3868e1b8c38b871d1272412a38ec0090e063c5238bc7010e0f3ab40028f368e03001c38046e38dc618043818705a0920024789470382c618145358b29029d1b8e37187010ba639f2380c009013e38ea371c007000a174c78246d39efe3e04367c29922490c1609b830502711a562c086a88487024c108c137141604e2099c329026506665cc81988253090c1268b99025200fc10881fa84cf1a341334603830e31a2285c1b105c10eb63798138872305440a6822702a60c1a1a3c0bf068d07760ee80fd06c60e4414f434788ce44840f982db068e0eb428545818aaa180c20144c387ae130a295c695026910262048ab88703054c1b44053866a014c001411f84a6047a0e7c165039d07563a981d4818f1c7406341f38af607ca17ec64f05f90b3e29582ce8507151c1c041c5838a26920f0c33703c107460e8828281e3160c078428b8516160210ac4a9042a0d8a35bc0f901c50856254821522410f7e254871d080615cc08683df0bdd07ce07b81f28d4b124455945f9866a0e92283c5f9076a060428346a3844e07da34fc4790d3b030c196469b8066140408880e08d330a3c60f4689851e20ca340c4870912404233dcea508623aaa33bce630f62397a33acd5b1f8d19ce0ce867187c22242336c5bf0ea62a64193466b8b7e192c3a9891f0a4119a61208c2e8a2311fc4b8447b9eee3dfc3f98f7c852b16fc3a982950c511026328835a80e3119c03843df8952278216ac3b1076610e420483df0a220b541ab847b0f6917d636685f48cc30f8c1a645218ea6192c2df83270e12148439c463f8b7e30022cdc59b060518e6325856083fb02340fe80908c63402c4ae90be8c5711e4196446588ca178a313c8b90c51188e1eb91348c370dcc35b4071868e01c230cc3e120d60eca304c4910fe5181e1f08d850765180611d84ca8bd3122c4cf45d5841224221eac3d502fd174e48083d5099517361f083b28b8b0f8426745b78ea616fc0a28143044e06443d488fd0c2116b60ce85a987c2082a2cfc00f068216122cec19d07c225ea250c4a1134d166e35986628b33139c1d9458d8912267a2bcc00f17aa16122b6c3330749158619991888abf121c4cf455d8a6e00722acc47500391546093894a823f0544327811f0ce514fe112914d08ea189a29ec181008114de22687c4838b08943d78027033d03be35f8715076a03bc33440d38c9e071406941178abe045c6464319890e2c12029c1750d4a446418c805313bd0b2629583cc8333066401f4219842e086213fc1650d7108664f281030f45073e10c864904fe0c240d58251039e0b240fd45318c9a1de2297c4a91272269c4f082f70aee0982268c4870fe50e6e1eb84d0872f0e6c1cb4527876a343a292c4a90889072e78581cb1e250dde1b983771e5113163c283e907c6436a02bc4c500ad125e23486c10969015e29d835100ae1f9c24b451f8a9e0122272c55509c9146e35489030d6114668ca828680b3107402c45178b1e1832285c363042b142c2118345070e085422245138dee1422285c51f0a4a1112167c2a90e6e0b3c09c450988ce111227bd0ef21c61c5487544ad8b1e358a241c6151e75114e0eb8a9e882f119c64643e7a06a01221a3c38507ce0d1a104c4ad04110e5e1cb804887cf106c64542b5a1021cf483d42358ca213dc6c8422d878e0e5c1a441e18c8e0e920e5c50b1e1214247818f110d6a335428981cb086e2edc33187c508f211f424181ff04063c1c09b815306d2168c1b3841722be078456241cb8a163c242848f031e221ad41998cd919aa1134228845322c6) (ReplayFast.packedGroup 6 0x1dc62308e551f420d2c7ce476b866608fc08b8764861740d4173830a8ecb11843b6475588c23e9a36fc217026e0c1414482450f3627aa23fc33308fe08fc2bc84611f911a0e2308f9e88ff0ccc230823f1fc103fe1fd80fe81971184065439d832206d40d6803f08fe1452065c13b0b86032c0adc1c50d06056a017c175073a00ba065c5c30dbe1dac3b280cb0ea91dae065876b0af21dc23b5c6df0b861d9609d87648dbf032c3b586df0eab1d543bc840918ce3e6a3bcd0230e2a2b6477b4755a12624b481346df82e6170c10b89c902ab08448ba40cb81960ccc0aa823f1f9a1c5456c8ee082ab08fc7e840cb8af204ec2e1876b0eca032c199823f1f4e3f6c7e282471fd62b741c68fe7044e05543aa8e6482ab05541b98b0505921b7c2d3476581a6085c3b28267026d1dae2bc876a8eef07d410b82a30af91dae199823f123a1db2065c5c302760ccc06587771a861dac3bc823f0bed1de611f8f9a8eef032c6a185790276170c3b58771866608fc3b84773925a3dea3b8cfa7125a3e02065c5c302760ccc6a1876b0ee208fc7cd8fd105321f2c0654771866608fc08b833b0edb39940028eec84cf05b410b81390422114c0c7808d03ea0c4c06182668ed702fc3b2415ba29a26940cf81d702b51d9610b8139026e0c140eb831d031d0fbe1cb83ee8eab000c4d3844708f22ba437a46df88f2163c3d945c78b8e1b7a077c137026a07fc0c080ee8d0711d43d789a512ee08942d782cf0d0514be09c8181167d073e19c852e823f070c08f416b82c6073a01cc01302d5009e01380388e9b16f44c1457d82e604b2270c03315d9067e112819e82e705cc891449789a6125a078c57d01e10a2e270828a8e8b0a6427985668beb0f245a5459b8c8a1d4c2fa44df88aa10dc26f84790b35152e2a5854c873305e41cc8048852f0dcc14b4739866e1ec239bc49116091cbe2e68fb086ef0ddc7964729892239ba38bc61b1f8d1c0e24990168df718bc1d346e78532274a367c6dd097d1a5e0a987d48d270f8c54987a10765173662d87a10b99104601086aa834310440d0468789c60e9a185c29f0615008e2de80228a1b0eec850428582a6143201cc039050919e62dd856d0c16139430640df8212037a334c3670f2d074e0e990d68c4b43ec87f87e1216518061f08ab48bcb00fc03485228b9f048c79440af8e5619144e78069015d008e39880228a4703d407242b5856a41fa283c3bb001d130e49e8f40893f41cc0038e908033152400c43fd8a4605321bac3750b690afe09385e480df039c03780e083bf0afc0ef866680f301e41fe447d89221a5a0e3c3e3038d104e02b8436863f0e8418f40c189560302026c4670a4e458a008c01100990e7e14c87ca87371c542e742c986e60e6c1aa42858efe12cc12e8284808318b41648040860f1ba40a640cb98ce3b82023c0bf0196011c19a8003060e00cc1a0c00908c23b6a183c335000600cc121c4611f2d032e05f8047019624e40d2c0091e05032e49c902e808f02fc0658009008d014e1128242808f014c0658047066a000c23080330349082e19a83ec834b06941d783d7041609ac3198eea841724b476b41a5868210dc496838d08f2273476b40538026032c02383350006014c0048f51006610b4770405380120cd4009800300a63d1c0198ee113463d3c1f68f49034a1ec47a540cb808e032c19a820b060e102414c8335047e0e7c14c84cf224a11841eb826b1f690e7e7b8830f83362642183c23f08c23eda105c013216a04ec0098335047e050669e89008197011c19a80cb00a6050485d87b107da42e485b819d04160abc1eb826b201105064d189c48197011c19a830708c205043d884f50196048c7d84307866a05041f684f508c23eba0a0c33508c2050415dc23f1f69050609d83350472258c0ff813702a6050411f8273155a0c1c7d940cb847e3b72051c3c1001d011e49c80a3008e002424f80cb1e2a13cc15d852f07610aee24f80cb1e2a0a642798ab9073e126478784c3099d032e19a87b10c9616542de833500123c347878493047e3b62023c49f019600247898f1509e60a6402340cb8196002419a8f131e1610c43dd8f0d08f2196c4188f108197002419a8f1308623c34001839f01963c3c18782bb22223c42065c1a301950aee66a86e1066a196c788845510621ad489986e7067a14cc23e86630b420aec209449f802607f60048f08814724e40518335047e3e140fe8335047e3e147828013090a412c14c89670f964114300904283fb1ec432590450b2a124c2de904281970fa46348507075d028e49c80532092004c81f83350aee3c14065914d0c4a412c2658299044e028c3e58fed2086111c085812681972ae48208013207e411c4878fed093e030c0fe81ff176e07a4226822714f2032c22346258862196c821460189860eca27ec0f701c507b61f48c69007a0eba013c77f1042097401384fc808f07b402386ee8bf708dc0f641a58c2a06922fbc92d1ee914c61e083b08a5f328c4b445258c2617da281c1870cf106e619281b88947061c8974013832a004a1eac3d503d9105e20b85fb217626548614417a17a26548624323864645aa164c2c90bc504a609487988333070c0cc4409846e132a1bac7470b65025617886fb0269004e10c801280e31cbc39440138a62004c03883750026))))) (q (q (q (ReplayFast.packedGroup 6 0x1266325803d03ca0a3c0198499021208fc06f8591042209a404280b30d4e02c224cc19d0b5218c20e3c10914be038415380850af904fe3198fb480ff04ec0dd803d038201fc0e3813f073111764d190a6827f16f4342918f08ba3ee47d48fbf1a463f0468f819d08aa20c41579133112213a41d5813f068511760cd889107d2428c228c0091e7d071e01e807f0382071c230832108a23f3c57e8fca88a311444ce8add1fc911467f18afd1fd10c8609d82730d7a3ed20e3c5bd027606ec01e918f038e0c84339841380123b9a190c1bb04e619c47d8407f807a01fc185c2a908c22b747d88fe31fca26747e5407f807a0aa403f84610b3a3f8a03fc685125a11842ce8fb11f963f74022c45506f2104c607403d808a356c633807f027601140e28aaf007a0c84228820b0bea011c3b8830b08c23e8c7d28f9b1ede3e746c384ee88a30c840228aaf007a011c03f868308c21dc470d8eda8643350c01ec07f008a2abc01e832087a302ec3fc407f98ce0f4403f80bf085b18cc23084d487b3001477543d198ce01fc01e839988c20e5e3198fc28553118456e8fbe852f06744bf407f808a192c2b08c6700fd08c60ce82af1dea0014736407f866601143d8864b0276071401e823100fe0a4656e892d08c23dea118c4611dbe3ef42518fbe80ff0ccc2ca877f04d612cc16383850d2900f6633813b008a071401e8aaf08c23b6c0228aaf027607147d18f9b069e0ccc2168fa10f623e9424382311f3a1fcc18c82271b0e395422389a700fe000a118c045155e24740028e54838b191422e81c4807b0aa4022803d08c20e5c14882311f9e08e429381450527054c2954231869e0ccc365892d071a3dfc0018227018608c2148c4ff052d08c622380b500ff043411886f4807b011419987b1007a11842168ee7071a24b400282271ef601fc72f403d866601143d882a908c20c3401e8ee107323f1a01ec03d1faa3b9c7f18fdd1a5a34c43e583c10ee614c41488293075e0e3427684e907b2089c114861f134e1f4c23c8451086d00f60ce83e10b523b941d7803d225d0e667e481231f950aa6022891d0932118428485f505520e6427f8fcf085a08e41e8847f0322051a284c30d0b7e13fc7708fc91f9e0f0411c83af028a0f5c0a984d689ff1b2c26aceeb099b00147314499808a247419987b11fae0c3656e8734838b11d40e2830c88bb11d43d789a5044a1faa14bce5b052e3f3a1e8cfe50d963f2a1cbc6750d963f6214bc2971f990e5609384cc83130c4c110857c815706441804045808a06540228467002608141cb9121084602ac1d3855509aa1424047833310b102ae0228467224208142118397027606241e8852d0126088410c8513072a023c05586f701c60aac1798365095a004c1778499051e07fc1da83af03d6172a0c4c45d02e6119c10291210846086427c86d5095a0ccc2fa854b07321d3c0dd857b022613fc22284a503ce09940c483008af71544093856f02690e5e0228467040a0d9c8908423043213e4009857b0bea0e5c27f844508f212941ab8461064224b47b9457b88ce004c2bd85139afa448421185128af70d941e8857b0a5a29e425e45138a2644822aac0130d0e35f21cacd7d072a119c81c916308ba28640f3454b9afa0e542fa839908ce458c25680130c5a0a7428487810a9512663058611084a0ffa1f3d00309124222198c331124e0f9a23fc2070aaa1dd2068c2a90731032e55f86be808b032c2e180d1008a126423f852788c2319c2fb447f88fe0ccc11f87788933032c2e180d1008a11fc24c8527125a118463385791f01149e230849d18ce3dba23fc0cb0b86034429340cb819611fa2a9c19103ed14fe2a980fc8a4f085c09c813702a60604069804518ce149c59f8f7505ba3f3a293cb3f0af21b7a250c189011910b61f08ac086533b440028f64819b3c640028e9080ff17d42504045808a033424c8333047e01fa08bc115088d01fe293811708c20a2c09d8f9b1f8e0a64216817d0b76060409a8287027227f4194815322d20f1c03f861315422a8a293c4610a4e1b2c2fa8579071a3fac3b68227094308b425045278af21d5224cc333047e12642308fb8893311842bc8fc4864311847cc40cd808a085c09c80cd042e15dc093824f048b0a8c0fa40cd842e04ec1828245018a27ac04680cd01610aa61e38320822f11847e84045851605cc08b849905520114199853f047e149c14c81e5061e1cd672f80051dcd149e2e5873506aa0d9c29383488e6b11847d0453f86661d92154c3330b760e9431686570aa208f43b083d70eea0644137428b88ea45343d789a512ee089429f82a90515126608b804509323abc0028f38893317d40b98735008a0ccc3b58499047e0a6418787779cb2001476f4499866642242798499047e3e6239ac3330b760e9431685510cae0c4c3b087350eea02642f1476b808a3d14144c0051d75045e0b982170272049c127877681a3045c6a180d10ed6319c0238579051210243bcc4611f350a261448299061e3b5c0028e50851311847b7427d9dc6001472e40d18276085c09b80bf060a09f4144808d03ea034455c476b86661dac0238765847e1d923b5c333047e085c069813702a614bc36fcf8105ba3faa08bc3331a8645c408b847f0bea0c2c3b5823f02761b7c2bc8771085b0a6421685431f95) (ReplayFast.packedGroup 6 0x18a414a88b8802f010c022801700ae074c0308239224a0a3c03580ab01924392055c4550d6a44cc1c9866309ce1c32035c0091e75015e01e909d213e429485381c7121e258c892900503fe0a3c0e44043808a005c021805700d618cc0048f4e80d7266c035808106d62f840559107027b44cc22a80af8756084a055c37908664472035d101220a303c22a883106a20de202bc633007a11fa021c045002e010c02b803d00d602bc040836b07ae04f405590fe827b08e43cb814707ca37c481040afa1ee2bf487a406b801201ac040824707c23d8a035cf55154e3d6202bc03d015e08e41f290b9048e42ba021c03d0616005e00b804300ae01ac5da90d280d7137c8728e1b1e81015e01e90a11c363ca2021c03d008a005c02180091e763cf409e8f3e8087427c85085cf2145005e0358045002e16dc0a985bf09ae04d428a83f305e2189a00bc685002e010c00481e51e95010e021800903ca3d8402b8f5c80d7192c022813b00d616fc3a9809b0e4a148414782ef036e0c944c684f080d701ac154413d8772067464f409b8ea6192c14a86110f160ffc2a7851a80d704ec035809b02a616da04dc137026a035420581db0c5101ae04d814300d615dc0cd409b82a604d40c0838d027a05ea035c045007a24b404d864b0276050c0a28227033601ac0b681ad007e07563ab84f080d704ec295800900d5066e0cd830c835b192c11083050422024c046874108ee095406188130d59026e01e809b00c5036e11384f08137054c09a8181026e00f409d80d50816076c314813b04e605ea031c13b028616dc139406180123d0a022c173008a19148a689a5044a05d403081ad0b7a1cac00e81270cfa11b423980db0b56196c3a680010b16026c03141ad808a01844d2816f044a05cc03481ad039300cc10880de835b05d40b98154815f43242d690c280c301144d2816f02ea45340c082250c8a05cc01e80610b7a1cac00e81270cfa1b04226847301b616ac3a683cd04d215d424b8069015e1c2417f80b9035a08c459f8fbe835b07248a68181167e1f240d687c5052d072601e813b04e61f22030c03d008a01840ea839880c326940b78175044a19140b989410d9a01842368303097e1d4c01f86ab04b60b1439f81c883ab01144d2817502a645340c0803d03e2075413d861d167e001c731427b967e143a0eac5bf0c8a04ec3a986cd0b360b64355819102b2075414a83fe83e301144d2817502de054c8a68181044a05cc01e8061167e0c8430e81ad83ca3f92030c64512821b3423684bf007e1d5c16c86ab04f60c7a022c03d00c201140f884a308ae09bc31984a302e6439c88e84e70066303c1eb832d036a06b400d82be865b16fc30686110c6a1d6c2f242bf8a4600fa02bc455106224b402b8c0e84df18cc85341f1808a01840f88fb90336268c86b875308ae15343ba801b064e1e0429e817a83e301840b9803d027609bc134801b03e208f417a878b07420c9c3d484e714a109be022806108ae0e620e3c45d1f51011603082bf008a09bc2518173125a0e740e3832d0c3a054c09a8515075a0f5c1aa83670b6a18d40c743ad8b7e1322196d0fb204a312460741c7875a071a137c04500c217ac0b9803d027609bc196826903e208f43c583a18db21e744d08175083a0e82196c4611f92007c7e7426f8b7e192c3d8875308ae15343ba819100361c442a4868b0a2101160308045057e11443198173007a24b41c68227073a12641eb882706aa0d641b38479065a18d42fe826f00d2043c180426f82e609ba196c5b50b6205d42c3832d1ced12662df8173007a183430886350eb609be01f822113561c8a022c06102e604ec022862d04d206440f8823d07ae09ba0f8c12703e206da022c2bf00c217ac22b8633125a11847ef80451fd1015e02b8378857f018415f8499094705cc0e8875b024e04d409c816f0de5126601e84510c6611fe8618e1b1e6911460b9875303a21142160c5bf0eb61bc409385e2857f00f415f813f88c204fa15fc5bf02e61d4c22b862d04d2153400d83d70f160c9c1608359057e11e417a87a888af05cc228c1c700360eb6314863500d109a631685bf0eea11fc103875b07fe106c15f41d180fe1dd20e3c7530c9616fc134866b0271006e0b982ef0afa074400d813480ff05cc0da81ad024e0eb2030c07f00c2071c56e845080f3139c03c433fa2661a642a141c7807a428c0ce803d055e401408481c703b33a7c0028f28838f05d40d3844680f300cc0e3832c80c301fc03081d900f2079431990fe80f301e40f2c3e106aa0cf468741d9807a076431990c883b300f40ce81e5051e0f8415786bd18464042055cafd0c4901e6496838d0c6640b4113910908ae20c2030c07f00c201e4055859d125a4084084892d20420e341138007088e3afa055c59d067d01e601e864b0b7a165400081730b3a02ac8068237055e17ec4db8191051e3cc409380050eae043c753871100ce017c2808078815700f42ce8173021202ac113844701c33a9c0028f30815726dc0c0818b024e05ec034875704b602aa030c0170b3a24b419f90f920420ee40038c0f006604241d88ebf07ae0184273876f03b2038219fc92d071a089c004833f08f2263c77d426d8066037c084826c802f00f424c838d125a089c80681f70212263c223819108f23a9c0a1801706ad)) (q (ReplayFast.packedGroup 6 0x6447d9840707ae133a030c017007a01848409075048601ac2c68ffc80d7005c01e9075007a42044cf869f00e1010601e907500823ff44c2834d01ae41ea020c01700820a3c00c4041807a150c83d807f008101860398017007a118406f8061002e00f485a82990812264408a9006808316ec0b981d1040e0f5c1f983b30082139c09382f314bd018601e801708c2037c3a2803d002e0184496872700d6404a00dc1090066062400d82ab00ce017c18b82ed0842111c04140198032297a08ac1910d46132a06fcfb70e8a3eaa06bc3d700fe081a00cc0330212037c07b85050a8e278400c4073802e00f403990cd20fa43041cf8f3280e7005c01e807320f23c5c281908080e7005c01e80731e563cbc06b8f3680e700f400b8461022a01cc8568745218901ce01e8017030e24b40be839f051e01cc80981c9089e09b208acfb71f563ebc06bc4f30dcd015609783f8808b11a402a4017802e0112063c4610575005e7fa8016808b011400b801308c20cdc56e83f0815f0ee40924045802e0654022846115ba104a022c0170ca200f4230872e802f2abc01e8045002e02ae83a805780123c6a022caaf00ae011400b8335047e118400380471ca9015e5578045002e015c031c0091e31015e0318045002e04ec230800915ba02ac79080571e3a3c8c09e808081573b6c2518f2080f30f8c1d7833d0179018e02280170682018c8438033000616442c980af030e3c62031c045002e00243db8f1e80af02ac02b405992e21d1c3ce4045955e005c0228335047e00f41214045808a194c10b83bd051e07e4113817d03021002022c017007a04ec839804500b2018c83b807920f6031c83f805720fa134418c822704823a3c5368ffc818f005c01e90770b7a02ac2db82c902a63a3c09b81350aee062c1ce80b702ae19b2055c7530c9616f48a682250e56062c33e87090da201a203cc03d06960f841a68e8f1ffa030c3158c5a80c700f4251907b07c2316c1a683b308f201e47fe4059807a005c83990790b5a41ec70d8f16808b00f400b8aaf0485010e0238009000e390a00bc017066a08fc0218017008a078c023803d0e46268c26e4043802e0cd411f8017008a078c023804309d608dc61784dc8087192c19a803d04d61dfc2598003083a01648c785810d52010c3584045802e0cd411f8017008a00f409f83350f6200f409d8273055e11847b84045802e0cd400181e3008e00f4022842d00b309ac3bf84b3083a031c06c810d01ae0c9c2014045807a005c09f838f066a192c135877f09661ec42dc8059174e0bec021c5af034d005e01e8043028604ec0228017022a015c021803d00c609bc0a3892d203a02ac80d4147925a4052031c13b008a005c08a8057008600f40a3816d08c2001c0ce81ad016607fc0f4806303d506b675c80ab1d6d06767e18fc1015708e4892828f015505b686e90df08c2449489986991f75051e01e826e822b010c01e8115028742740048f38822b192c00b85bd022a45344d282250e56062c0c6867d0da212dc3ab8274822b010c01e8115028624b480d84df15ba40620a1c92d200904560218017007a05b42308143033a01ae2bb806b028e088408a819a833b001c75b84df000e0cfc75a41439f8220c40038479028639620cdc127142200fa0b8c997016d05b60228043007a427c00b84611f5204240a38e9f1b720d2c11390a30162031405b414780d6036c223414380d6269c06dc1ff089d02ce2bb80c30272023404881270a5211dc269810b016502de325828c80d704e42bb80c3024e0234048810b04b614a405b84768087005c022804300c201ac230892d03fe18cc0f581e900120a3c1138eff04da3baa035c5c3026e04e40a98181167e24b40a281430a6a089c11482390322051c040836b17c214ec2d385a5098e10342eb880d102245445848495027a1b1a030c03d00c224b423081ff007a18cc0f481eb20223ed4031c227051e09b2030c1370272054c0c08b3f00c5015e32289a5044a1cac00e867d08da05c41694043802e0114325804300ae07fc112821d125a118403086850b7a170c0a281430a6a16dc1138229032201ac040836b17c214ec2d385a508f21acc2638613081a175c357880d10221d5c8a88b09024e125423286c680af011409b81530272060459f892d028a050c29a85b7044e0644035836b17c2169c00384790d661abc3ab81270aee002472440438c96005c022803d0086089410e805700c3054c09a81270eae036c1c64043807a04dc0a98056802f018400b914d134a075c1128645008a010c175818f063a1b3a057c4c1223a1a240be4043934a054c8a68181044a2cfc4968535015e010c0a140af9f7e40645cd81c880c3005c02289a502a645340c082250c8a018459f80af028a24b40a18227047206440a3808106d62f842d3800708f21acc33f844d042605b476189a7204905b61d58438828f3f640fb902a815f45340c089a502a62cfc0578145125a050c29a82270b6e064481081f71f9502be8a68181134a054c59f82250c8a051449681430a6a089c2db819100d602041b585a70d6619fc22680af087101ae7ea81f72051010e0c8804280c326940a9914d030200f459f806100c718747da8145125a050c1138553202101864d28153007a015e0a2892d028614d403182270b6e06440fb900c8087) (q (ReplayFast.packedGroup 6 0x8a663883870aca05841c281470bea042c12b8049043f12bc05c4207837a18dc2d941f19ca2398c72c87671cb904c676c8131000a394a098c1f11f0a01147c882071f26004c7c3846720723e2c6be836702620a4c1b44213851e1e8c3d281ff044e1f943728392840f13e40fb41fb9cb2001c7d4406f9ab6004c0378fa900123b7a037c61903f601bc7fa893909f23ec40038e5e80df01bc6ad8ff50c323ec2037c1fb030a19440fd8ff51ab601bc2e68fd480df004c2cb808117c20f8404f806f02c6103a0fdc01700263e1c32881fb0c7e17347c741fb802e07de7c281f180123b620f5c24d048907966388387070a15940b085f5028e01243ae81b1053e0aca0e9c9f703a607220ebc9f703920c740e9c1470a2907265cc89f7007e09240e441d1828e04d20e4c9f705c2053a0e3c0bd1f2d06de0af8134835b1cc40c6822101ea0b5a062c68d043a03144e3808c834f06c41ae86fe82e305840b8419d9e2a0024825405982ca01620c4c1630d7105be152819882db1a3412b8126828f0b840938b6a828b070c0938196828345f4093813880b31e742e48058827f1ec474340198032087c2dd8c71206a0e1c5cc8049124605640d88127126200fa01ac165026e0ccc1d280350f3a17243378746827b001473f406d80da04da098cf930f2e3db2092ced9156a3e3208bc01300123b8208ac62d0b761eac14e84b482033e747d082711f3d03c6153819a81cb11e402040df9f861ec47df40d78cee3992063c3c10a1903060b7813503b60dd2059c6b521e102ae3a8845306260c7415c81f480bf043c02f409787920a1a03fca8f0a0901d61bb8e3e80df3dec2488fe480830d5c1ac84c506d62c140208e5680d706d41fd87630c1d00b629c802c80af45a409a4019879211bc8b140178032086401e801700d6006423081951f2d005e0358057003211840ca803d002e24b400c83371f6e3dc414c8097224a031a035c06b003206541a0406b80d601bc00c819500e901be00c806b00ae025c00c819508c20064009839680d700640ca807f003224b40378291004a01aa04bc3370006030425586c280ff015c00c81950a56054c0ba801908c205141138239134e11e42558be11fb101d600c8013125a11847b9406f802e1184369406b802e24b42308f791dae0e7c7c0405780ae065400c40618c7607042174057807a11843a54045866e04c442c804480ab0894108804480830f8c1f490a28043001c720401980320034010803d015600648a681811052005c010803d216a00247a84021808200644d28153229a060401e8b3f00aa13cc010911d105201c42bb804713aa3c7476d8f1f1e32049c3dc81451de2089c08b402180aa00644d28153229a060459f8041044a00f44148f971e2e028c83c80570aee011c09390730a6a1f2483d8191004241fc2f4913518923ff202bc03d00e1015600b803d016600648a68181167e010400b805500ae011c0048f5b1dda3d143dc806b17c1015600c89a502a645340c08b3f002e00f47db80550a6a1f24865819100ae018400b803d1bd637a432c82d4804316ec32187610566182c20f8101004219f2030c0190aee26948a681d7044a005c01e84e7047e00cc2c885930c66433c030812700ea0844072406180661d84087860b01e201bc2084057802e018202ac017007a01fc7db4041803208944d58173134a45340c08b3f012e13cc4148041223a141c76d8f1f0066049c3e4810f00ad010600c8225135600f48a68181012e20a44d28b3f02e6075c7cb84f520e6010402a40b39e4e00248404097802e006411289ab00c300f4393405783221ba202ac45303920152021c29915e9006e14c8566803300f409d801b042e034c09b815300ae00640048f4f000e0b7472180431ded006602b801b042e04dc0a980d3002e018400c809712a23d9c2f48efc812f3c0416e8f6a8033018402b801b042e005c01e813b0086025c4a8852f00323ba204bc0071c9d018600480578036085c09b815301a600f402b90b300c20b748034061807a015c00d8217002e14bc00c8faa80af00f400b801b042e034c02b8f371e6a14bc76e85e900323bca02bc01b00ae018200cc217047e00642c984a680c30014030803d01a6085c09b8153027214bc002813b012e02cc06b857704ce049c11f82a30b2607ea06bc03d09ea3a7a059c03d05ba3dc204bd0a709ea3ed2030c217007a04ec0218e9f0a5e13d43a540578036085c09b815301a6005c01e813b00ae010c340899f20260b748674057800a3ab42af87228087085c09b80d30166099a00dc01b00c2010c0048f228087005c02b895100123c9a00dc0610036037c00b80968037018400d80d7022a010c79c41158012018206bc01708aa00242c280071e8a011c727401b80c2006c06b80df80123d3206bc0170036018404bc0090b3e3da200dc061002e035c230892d00123d447708ef70032240400d81911e8e025c20340d7802e00f422a858508c224b400488310e4e3bb4035c69f1e01018601e806100d641cc023807080d7018401e806b01ae13d485240d7807a035c27a909c81af1d1403fc03d002e13d4854406b80c200f403590a51e66011c039c0051d5101ae0308017007a04ec0358141216901ae3a2803d002e42a4023872680c3005c01e8061219a41f485884f3053210ec4c8830f201e) (ReplayFast.packedGroup 6 0xed48b1834909b60e9c21485632329099e0028f3e84bf179c2f18425091909561c283c70691094e2e485b280370ccc11f86d5002640c47eb801a848f005c81842458b7e1832121ca8f04bd045e0ad8117208d08e6076916a82b7056c82a822398ce088a0adc0bf02b5088e7eb80a282b7056c74441b98926028a0aec1950145056e0028f10822f0024788406d889a08141b381ff0cbe01b206fc4f50145032e18a81b8815b037c065815b042e02b408b8939014a057208bc0df0196056c10b8939001a12240528231086e20c4226835706ce081408b41fb8b061b641ee415d9cb63f1c39b8fce82b70624213815b049a08340ae415b841a056c213815d81be032c7ba8e511efe053c0b283191eed056e06f80cb04a609447ba8f7f090e085c1298251044e070c09b815d02ca11ec324830881bf037c2b2815318e20d9c0068231127208340ad836909a9056e06f8d43127209f208fc5ef053600e2065c0cb155e3f12065c11f03f6026c00682311f7a03bc0a981651f76085c17e81391f8606040658368823f026c7de861702c608340068fbb1f8608c438a87bd0fc9026e08f823102b6090c111809b001a3e6204dc15b0486088c04d81250471090e08f80450461056e08f8231046e056a120c7ed0cba100c2b9851f0bdd08de4d7828a82b7056c3a541f1823e08c404d89af0249056e08f8b3b0461047e49c823700de037408f809b02b6397c7328e5503e2394423e8e630c9a358c3a541f1846e01bc0c2815b1cba399404d8e5f0706398c39e86b504821a3a0adc185023e056c0f88479160a09f2120c47903e307c412b814683e302e4085814682b7047c0c2823701361d2c03782410486056c39b84f903e1090e7bb861b1ef5090606e80051db508de08f8223869e026c092893901be06141118fcb0e2e396a111c5790ed9047e08f80de82e3035c1e9854f0ae617ba08fc11f02e1081e08980e2838b15940af816118e215bc16383850aa2049c2c78519037a0f242ea87f0823f061449c827d038a061432c856502a631c41b3801306d2081c111811f1fd615e47e742239f4e15e47cd42079272174c3b641f180863faa0e2c09b0cb216f419a918f038a077c49c81f1032245dc2f181390e2607fc332827d0d6a13520f8c939013619642de8335231e071413e839109a907460b085bd05c2049c1c541c582ca03a41ae828105ea081a0b8c9390eed05661b985a4828f45f409381d08137026c06f4117846e395a04dc117013624e4145856d22fa15940c281470362054433c825903560be431786570566119c3c583a70409045e2dd80df18e2159481a838702c217d40a3829f009206c40ac80fc81bf24e43a540d7926e0d8204dc18500de24e406b8fc71cb6045c06f809b06e63f3c0e28fab19ee08c439b83691eea054c0f8411780de061406b8fc7135e082c1188fcf02de045c7d5416f98e20a142b240d781ae079406b89af046205bc105818512721d7c0988fb51f5a243c0eb8f70826324e404f40d7813601bc06b80df030a24e4098809f1f69026e2dd818510062e640a086bb024e00fc09a822302e2026a098c1311cae1efc72e4131846e13ea06bc0df024a24e40c2816f06660fb406b8fa51f3a0c6472a40d7824a037c49c917d19ee08c419983ed030a17ac370813107b2035a098c13104f9056e0028ee28263121c582890f03a6394206fc125127206140b785eb1f723e647dd81fb066633dc06f8231121e075c7b9412592721ddc098815b038a04940048eea824b1f142268455024907167e781c51f8e0dac3cb8f7503e2086e0b1809e83e304d40c0816d0faa05ea0e2c617013d056e0ad81c51f9e06147e3861b06fa396c0fb8f74838b056c0e28fb503e23f6424e8f7f0c36398c0fbc1630a5507c67758617099907160c28487038a3eb42ae8231160a1fcc72b822702c6065c04c814a838b056c24385370e85056e7e58fe502b61b2c7d8415b8f7e06147ea41318b7a463c1998185127204c404f8fb082630ccc1d181c102b6395c11b813082b70ccc1d181c10f9e04c61f08898824b007411840a383ee006c03bc1c50516056a00dc23103e23e1c0988f8900ee3e5400d85c51f1d006e0988f8909e60d3c12180a30c9e006c7c140a382623e242b68f8d01463b6203bc34f04860ccc3d8834f0486192c03b8561024907c66a181f1043608c47c5824101a63e4a120c6850d6a090c1208f83048a169c1b381311f120d2455783b5001e3e52122c1530d71090e7c98f8702621b2c7c4407d818601f4551424183c607c60238e53000a3b6205dc23b01761f120a2c241028a010c0f84241828a03743af414581ba01bc0a286d51f4e08c42818eda828b0904256814483e7448423381f30ad5090606e80131f3201bc11cc0431f8907c60378e65000e3eda0a2c06f00863bb41e08601156a061c2408a771fcd048611081c881bb08e40c2845f0242090400b8131001a08c4113825104a603747d68f710c123ed206ec017026200340378253002609341288231000e07c40a280dd1fb63f4c38a871b1dc5037619b86550482000c5f08479089603743d34241802e04c400682310caa01bc00983371f8a3eec090822704a63f0c1c987f30e7a11e41098fbf08960e9427389d31f7908e600b8130846f0db41b98fac846308c400b89391f2108c677480051cc1)))) (q (q (ReplayFast.packedGroup 6 0xdc000801d030a005c0184037830a007600e801700020074018caaf0062008e0d2902e803b008c8a6818b02ce0072011c0391272019c8be809d031a008c01f803700fa0104270842100bd01f63178192806f027401185bd0106017c020918303260ffc2ee85db0a0200da01ccaaf006224e401c807080cf008c0b34041804601040b3809c8083019c09d807d013600c402080230302028423c8dcb0062027c3408c69215d02860c6803100f205b402084790172042c17081bd029501f60188aaf00fa127a04ec197013e019c01881970e4601cc1a38139028e1ad40ff86c50141019e01180310b7a192c03380d080f318840a34067831a1cc415080c48047062c0db4001804601f403380a307c600042cc80fb00fa00c41ef80090aee035c0d6819b02160bfc7f68719014e4122000c07d00ce028c1f1802300621b8403c83df001215dc06b8d691ada06b407380e30336000418b80ed208202f40f683af07662a4c1b78371208a0efc29987ff013a1fda076c17513560214464409d8f62123c824407980fa019c05183e30b31019e011800900f200cc03e803107be15dc0018067013a122406b81ad0336043c1af84e70766316c1eb9045036a0fda06bc2a101e1019e2bb80330212030c22389e108f20ab407a819b056e096c0338623209101e60188009032a40fa011c07d00463c246e5847915260572011c07d00623c141ef899b0aee3c4c0118f0f18b6261403c84791dde1a7405140238c9600c478285bd0ea6008c0cd82a70e120c9c39584e72266045a03ec07d007200c4557805b808e0f7a01cc0ed030a00c4105893901ae106c19a8003028e00cc189805b02e20ea40e4803881db082c49c89af0062051c0c280ed0302027c3918073068e26641c840ed830a465409c81df03fe06c4227815080e701cc799407d81da01f200ed17d028e16f4322801d0e56089423681850cfa1c243ab86dc81ff06bc270805f12720ff2076c0311272027c0ec40d18306053c0b082e10197192c12c81d4818b097c38740b1800a3a7a050c3170b7a179c2f1825f06361d6c385407d806201a681e806580123c1a018cd5b007600c40348065002e088a034c5f5045a0fba032c03b002e013c0924031809e00ec00b8333047e031400b803b066600c411f80a3021a013c050855902b614ac4f08153096201f41b38fd700af413c1b490568063140401d8aaf006215dc6338057037602c409c8a11044201a4032803e81631404557818b024e01a4032c75d02260c0438c826480af00ec0188c670aee0ccc55785bd0f621d6413280b100ae0ed48b180650302062c093806913320c02032c5770a0204e45088221011601a4103803e80af14042de803b18ce1d64058804f06661ec425d8056806314042b98575009e028401d83a7069208141da803101a200cc088869b01ce022c1538139025a1c84032875901fd01960658ac500c90346027803b002e03160518fd70249015e562855a806300c42ee8057027102c60898557087e10d2027c0a10076005c2ac85f5155e16f4023820b05ce13d412a81cb00920344058810d009e10d43c382c2816303442fa825505ce012400b803b0ab2028410581cb09ea2abc02380b10542031401f826100620b0c10f804f8146001402740c581620ccc10e80ed094102c600b803b09ea028c2fa825505ce01241218aaf0ab2082c02380a102b6039c058821d224615fc07680c50122054c0b48367068a00dc2ed82c3022900de2de870b0bc21d6401b4169841600e2058c25505ce090c07181ad01a2005c01d84f5014617d40248aaf0ab2082c02380a102b60c14093803f04c202140458135006202c4102815305860d9c08ac26d009d03462fa825505ce01241218aaf008e028401d8315062e0a9c3ae8207060a05dc385808b065e04d2050cd43002e00ec0b980a10bea03440d6839502261d7419983ed0ab215cc36c802f03a208f43ba811513420f5c17a8367017205a41a9812483a300ec0b980a1035a0e542fa80d10eba044c280835f0382156c23c8017014600bc5498125827a3c1a050c2a1054e0e52027ce7b024a399a01dc03b03ca028401d893906660fb401a814708d6013c0c986fb0691028601d81d7014105be845908d06d24212050d16307920f1c102803b12720ccc1f6803502de05840af806901420e9c121804905861d642ec870a814300ec0b781611272458c1e380a10ada0ccc1f68aaf03a207c40d9805f0fe107c616d878b056606c40a341d185821d6c2ff87f082df458c09a82cb0326051a0b3d17d00d1013e0a382a7078e05e428082070eba022c38585df027100ee01d83331fae09c201dc185009e24e419983ed155e07440b7823f03e215940b086f902ce08a47208eb91d6a3ac40e083e90d6a0ebc634803b125505be199816f04de09c611f809a84df049474c81ed1c7904960928e4303da3afa0b7ce6d1ce205bc73b4125824a3b3c0f68e4c83a3013c2b089390c8a0ccc1f68aaf1d6e3b047698e9b045239d4092c23b09160f42027c5611272191419983ed024a31c42b28d4306ce0e142b7815302be020c0e8805f03e208a413680051dfa013c7b0426d800a09b41b48ef9009e3d52136cf631dfe013e0d183e9009d09a679283691e39099e18982f70255017e01981af00bd04960c2833304ce24e411f81250e92) (ReplayFast.packedGroup 6 0x117c00d4059802e013c0ca80a30a82046423c8dcb0195013e02c86d500c2013c011805900c2018c00b9065002e119c6ad84f9040a032c8388367070203ba031c03d20d1018602c845f00b201840ca8fd71f41018600a802300c101660128023217e01640ca8fb080b31bf4798404b80da198a012c04b004a004c0ca84c5181d015638a829901d9012e004804b0caa194409880171e063c3c065811902b9012e05780258012008c7a98131002e008c05090688047086400e801300460094092801700864162012c0130096008c012806320e5009649c83370096007411f809b004a00d614c8726804b004c00e804b0046005457d81610e4e074c042402380460054012803500f2026a01ac04b0046009401a8015070624e400e805503ae038202ac055000a046479b40559d56092c75640358262009601180170069008e00b80250096008a012c939013e012c012907b003a0154074822700b219342e6405982ca41ec83f82b50d221acc0a685b30322149202ac04b20ee012c012907b1272186c74740258096007400985bb03c2009449c907d20fe3a3c02c907708b61cdc35a83691ffa16840a981c90c260634099404f807a045a025c04b02ae012c02a8015009e06140474055809e014600980cc809f24e4025c03d003600d600e8043019500862ba87fc8023005c0ca8011002a03443804011802a0cdc008823f01a100460108d5b030a005c0658195014600d40028f0f07d6068c0088354806b0a644b38e868043005c0c281dc802b078c0558021010e004c06b803500960154072809f00ea01cc328804f02a6057c06a80151ed63d647268f5f1ece4484233871509960a641e2837302b201b410082cf0b1224bc3758233040601441aa4015892208ec0b980150f2d035606b80350156078c010804b00aa039403a86510026021c04f8073000a119c10283670f2e3b541cf8eca809f013c09a81370a2a0354178831719f503960b18a6b029e1a3459440758156008406b8035009601540438013013e358c039c0730e461e5c352821500e9012e055804b14d606440b1814f044e1162025c4f90156012c060c5d30e4d012e01a802100260cdc7fa823f01ca372a01ac0d703c602ac30b8165006a0f2c02781370a2a035417889a50936076c060804b0e4e16cc3508dca81af008405580d70c9a0cdc11f86930135035e0558021010e035c0f082df013e05a4248817102ee064c6be84a882e739143528e4a82d302ac01080d705be1c8c0abcc67082a026a06bc0ab0042021c06b8617013e05c40b4800502ad05c60b28171026d035e0558021010e035c248817302ee027c0c98d7d008a12a20c9c0870cd200820bbc087004205dc3348d7c82ef00140048087015600840b98ea30d4a01147544173937e05c60ff87e881af02ac01080d702ae001449c81698e46013476741579e6a01347b140d780123d640508f62806b035c0b284f9079604dc01a8cfd01a900860ab802100263ca40098d5b02cf010c7a240c78026031c02190e881af1b5427c80d6818f004c021849321dd00860b38157002600840ab80131e7e0ce405583370c2e08fc0e08edf07d204647a2801d021a0c4406341678156055c0f1801302ce058c5358839029e06c411386050996098c39c8f4482cf027c05541578012055a0adc1a9035e00fa0abc0130156055c058c9390161035e06b83ca82af356c0ab85d30155055e055801312720a22055c0ab002e004c783800902b640f2055c0170156010c7fa80ca8157055c0558043019619442e687fb208902ae0b38d5b008602ac7434167802e181c02186510195055e0ab801702b5055e0028007002e3c12043c0870262055a043c017010e055e0ab80171fda056e0218d5b0195055e0ab89390dc5055e0ab8013066e010c80f8ff5047e007480c87031ee5055e19b823f127207cc097cfd70135021608c8eb5000e428a030c0610b820cdc2ca856502be04bc09c822105c2044c085842b023a02e4042844301c504be19b823f025e114c1db85f1011a024c0a880a90882038a030c939011e0cdc11f80130ca208d47fa81570f820124030815f0ac9023e00983372242119c1028423074e155436d8859011d055e25284048297004c00b903c828b005c81741258026091a06ec0dd1f2d047e00980dd1f3104560ab81028223004c08841138492095c01f41118482160c08f410f8aea2f4203dc07d05c901861e7807b07460182086cf3d09063cfa063c3cf1856031c5dc8f3c81af035c0b28375135a07ec13b40d781ae17244d683dc821305147cf40fb87c22cda078c0bf1c75020634981a107c619441d7913f152602041da83bb09ce11e42228f0b057a073a076c73d0dd5039e77080051cb5035e0b0825281a305d429540cb833a02ac38e407d80fa45aa062c315019502f618a8266815b037405640958e4a0252055c223017e4162053c3db06ad02861f08080813b156414540838412118a03ed16d09b20d8a033c12f029e06fc0a6405f84d23c8a027c325063a063c2bf40419272067c3d784e3064500e62ab853e806f170c10b813702720f7c1088b21015500060f1804700260cd40008e7d1a8615e47418e8d009e3a140648e8b0f623a1c0918e3a8003078c02380371d0a08bc27980011d1900de2e18919089a1154029811680631274734401d802e)) (q (ReplayFast.packedGroup 6 0x18e199823f0066018449c80631cb2124c70d8eb480c700cc002806180060ccc11f8edf09263cfc3d880c91e8500ce0018045030e00cc19983c100a608fc002805705be20a47e2874921dd014e001801700a6413202bc0031d5e15e475d40338006420c78c83c10066003c8474033802e40c40198185210900ce78c81231c36422200ac061002e165c00a8e7f2062003408b8069066600cc065800f0bd20ed47f783490a560d9c0a980568067000c32991890192414200ac06b00c6005c00a803300ca40ec63387bf028901960328c670e090196006811709a2089c11f82170b2607e2019c017002a319c034401580d6018c00a89391d22070c75c8597001a3adc36b86b5084e000c75c84bb1cda122c457823e802b01ac031893900da00540e680331cee45c43dc8eaa802b018c03681c300d624e45538c67039a01947538b99002a001a032c7b90abe0192036c06300d624e474e803322e21efc747406b80d624e4633801700d6018c034870500da40bc819899d02ea269408b406d801a045c4ce89c9208101ae031801700d639fc73d806d18ce39f2036ce8b133a003408b406b80c601ac0c28e9480d701ac0c28eb080d701ac13f8ec5161615140d58251033239c42c68ec880d72a9c0c28ec680cb000c73c801d019239ca031c003002e018c7408e931d5e01940c28ebc80cb000c761806b00ca3afa035c0031d862c2c2a2816b044e094476087290fe50196001837d084e39ba031c00318ce24e47848009207d018600b905680b3049c31c809680ab16fc3a9864b161615140d9871f0c7a232c170862902821cc4079870880a715e4065405193f600cc8be803f02b602f4183402583620092027cb9903060544285814e808f000c0e1800d084e085c03d4007807e088407a91748003011c0038001158500ee001803b1d750136001856d049a00ec32b404b88ea027402940459e7215e47a2403d98ce31c41c282e7009205e401180f704d6079a011c403009205e407b81e70242024a010c14702a9006e0028e82802b085c0f540139272070c2138011842e04dc09c917505a207ac17040038006065400b80111ab6032c10c80a30046004c00d8fd720a20e7c7834011802e000c0088013007a328c10c8015008a012c783839f0041012e00181950146020400840458006065400b80a300262f1c81e403d8006005c01190430006005c011802980123c3200ac003002a40ba010ce1b019500560d28003832a000c1c180150c9a0084014803d0d26037201ec02100060e0c00a803d00123b6c001864d0d2500a627c80028043008c0018383002a00f400990871e3201445d98a6a800706140088ff512720084047803d008a004401081c90a2a054c001847900260304238835702dd000e001844b088a00842b28029029202d40448099027100a62c780111732008c025810f00990086001803d0022008c0098029036627ec3f886ff0b1e112c224802109a62f4403584bc805300f40228023002a000c0098029211e42348459087210a1ad438a86650cc607fc22684450122136411c4029802a00f4009806308e2027c0e3400380222e6402780031072030c13c4003809e023c01e80710006054411384cb0e4d000e008804f03920cdc00180290366036405c89970a29013e02784e7007a00440118013002a03943f881b303e6127c1d8913f00a9013e01e801100461bfc4fb84ad002a03940384029807a10f40828029004611e42738013066e013c00a849f07622a4c11f805585c607ba027c43d0022072419b8859045500a601e801302c600a4072404d8022008c0d38768809700440a880230b1e145c27282e8807b004432a820f0f5a04a2012c2e1100a00fa008c219004a012c01e8011002e3c0c004801b205d012e0c28024807b00940c28013009e005c011801320a23c1c0c383c1189e05ea012c21900460094009803d210e013419b823f1f7a356c063403d8046004c012804d0daa015484490db21d6005401e813b0706016487690ef09ee1ad402583c4807b00f48294055866e015400b823f037101560098025009a1b54030908521ba00541c190df00aa356c87040618c2a01846ad86d5002600541c18065030204d409c815303fe168c1e280b321e50196009833718d205f414c823f1f89018630a86d50026422c6ad908f0e2a0e6c4aa8106809b013401280230026065408f80612142428c3018f2880c3004c012804d032a047c01180611e7e04340d1891680c3004c032802500460184871818707860e24877800d0d7e43aa030c01300c201940ca8025009a047c011860321b20e240118013041e439c874800d21ca084c4b34065804a01340ca811f0046004c8438f190c064222030c017004a004c032814a809b0654012804d002e016403780230026124c85080091e79016600a80250046004c87190530706007c876404d804a004c02690ef0ba6013e00b9052809b00940268023002604647de839f1dbd0136011801321d23f1463481871e8900960118025009e065402c86470c9a1944030804d009d018e0118fd702110166027819500b201bc766854080b301640ca804f004a008c6b1804500c6018603080dd04623ebc7db80551f69018e1c18015041e008c7cb9079107641da030c1a307d6105a02cc04f004a008c00b805901f6410a02cc059002e) (q (ReplayFast.packedGroup 6 0x6476d8f9d1f423e7c671869709010066001800906aa0d5c1f590911e42425c27d83e70902224c84d4015801a04bc004400d801645f40c285c70026001c49c814f18e200540a9836700be001400c400ba2fa001c005800902a206440bd818102720884095815b18e20e141c3800d127200940118179009203f408284fc804b45f40058009000e05440c8817b030204e4110812b18e20e1c0068571004a03f41bf83d701c6022c0754025a2fa001c0a8819102f6060409c822102b604ac0108901001a24e42a380e30116458c1da8365013600743a48328802b24e40038015097200f2005c00300420ccc7eb800b047e3b9c7e58005093a397c0fb8f7a80173f5c0038ae3000e05ec0c08139026a065c11082e10016042c83380b880170d3c199823f001500868be800702a20644012801182f60884578400b800600240058e5b093a3942005c00b000a3b5a005c003093a0014770400798ce24e400382510021001e010802d046e0084016801d005e002c01380070aca057c1138029006209640c182cd028100c6001801d1272195c2fc85d303d207fc09c818118d20ca2016c007005e15940a4815f044e00b4010856502c2061401885c7005e002c003815f18e20e141c3800d044e060c019864b0106090c35b403383d207fc108802880630104017c0210aca057c0898257001a24e41108147005d009e010856502be003449c809b004e044c110802f8422023404986c901521474071402d8fe20c4c0c789b68053000c00680e3050601fa013c09b000e15940b08939044e07a40ff8154800f00842b2814902be054c6388367030a0034003809b1f3e3e74320804b0462338c1b48fa11f4a0ac4198825d009e017407c800b01c5001e0138021000e15940a98c7106ce061401480051e3e338c78e4029804e0084003856518e217ac0a98367030a00741148237038a0964002805e804f0084003856518e217ac0a98367030a24e471e86031d2e00741148237038a096400c4007800e00a40038939005a00840c2856502be19040a48c71070a0e1c49c802680333a5474d83691d39001e00180210aca05840af8185003a00cc01780070cce00640188656806715940b0815318e20d9c0c28f210032017c018c33104b20162017c565029224e433c802d800a3a62014c021030a15940af8641029231c41c2838712723c84013c2b107ea008a010c93900420024014825104ba009c3658732805300840048011004e00c4002849d1de1009e0018e93000a3c6a008d17d002100860258009089e07fc09c80210302009c014849d0d9631a4016814702da0134816402d820626fc8be81550422024c046844d015210e427380e2805326fc04d8211012611343e284d4804f000c4df8fd701cd00864df917d04ba096401040078bf2077a000c001026200040148185005a001c0e1820d1272085c2139175004e002407a86811526014405640279272011a003c007005a41dc83c802f1e2e003c09190811c3641ea003c007014a036c0744007800624e4013802d0066002419d917d00fa00dc17281ff0442019c0f481b7044e00fc0a881af0362044401a8005000d00de1128154806b000c8be833b05ca088403381b7007e031479b403380860d1c3968489017626143308b051d4e395c75580551d59001e75680c5000d009e49c8027030a00b401990b7217610c42e990bc806700b4013803707aa00d401c800900660014797403986e6001427d8f34806f19ec2e98eac804f061441080270f2609740a9816302c200240c880370ba60d1c01c8ea51d5a16a405b8ea680730dcc00280a70c963cda01bc79303221f22016c003005a24e4750402d800600b2019c003004e03240028f34805f0b8c83c402980520002015c0fd001100a649c801d00521c9c001833b005d00a6014809b003a1c1c0018009005600be750802d800a3caa014c0ff028d00060008029005a005c0178145155e412c0018017005e0514147903f042e034c09c81f52092062c0c6868d0bd200fc1278fec805f0a6400e904a805b005c0168af5205d00b60018017155e412c2428003207e05f40bf800f07661bbc3768181076a17cc3898987208900a60008017208600a401b81448053000c0008017208600a40048f0519460ec42428d0f1c364112014c01703c6016a000c017005a032c00e8017039e00a40168033075e00e400b80cb005e06048a6811708aa0004418402f87ae05ec2e88191189e184c12287fa80030de4000802e8073005c55780ca8067000c00b81fc805f0d44004402d8006005c2cf81fc802b31c41c280cf06560542006c56502c2057c3f78115023a04b2005c039017a046a004c00900163c640b3803b0017000c004800b1e522abc022400b8006002400b8f07041a3d0c79c8427001a130c77a40098012005c019813d002e00cc0168247207a002c01780d30006005c8278015209900ce01980b1155e06240028056805b002403081e3005a005c81e801d00a501860f18033927200ca01dc01d005900ce0028003005a3abc0048e9f0af200ea016c02d1e7a005c828800512723aca016c033005a000c0a1402d8066005c0308f071e520ee40168f4104362692016c4550686027c1b381630ad200b40cb4061806600140048017207a24e474f40338066018400b806318ce028c2498e1b20a5) (ReplayFast.packedGroup 4 0x240008007002e13d40518001000e002400b800501e2003405f8003066615e406581ed027d0016004800d000600040038017066615e400280cb0c961ec48c484f51e1e06e478640038006002600580088007000c0008007002e02fc74080051e110036000800700ee0004003800b001202fc00b800d1a82003c00d8f0a801f005c00381171a820d241b39163089a003c00b8007017e3a2c00281ca801f2edc20c8368801b00048b883b5158a00040058009001e163c1da800d00060d841b380fd08f2350c1da8017000e045c1d88011019613cc8308adf20b500461b0836701fa11e46a18017000e045c0e58e1b003a41b456f9062801f000c000800b0012350c1da8017000e045c05f801108f2003c830905b075e1ad4347873b002641742f985ed02f61e0c2d140139a86001c19983a506c22f5c30784f50129003e0038017076a004c1ad800f0195004e1da800c8023002c015400d802e001c06f8007075e005c00683e9019641c400f801d20d1003600183af001e0fa482e400b8002005c11180078096002c8be800702a20644008815a801700540068009001606140098007004200641b38349076a008c012909506e624e474b4025804a3c7441d8f20804b1204002819103460dec74c40239db63e7c0c381008033)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35532 : (runProg 6 (evenMask 217) (s35532,get4 s35532 0) p35532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h70 h74 h77 h82 h85 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s35532 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z3759,Z7347,(R u65 Z30 65)⟩,⟨Z1311,Z5036,Z1311,Z1311⟩,⟨(R Z2026 u101 101),Z5752,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2823,Z6596,Z2823,Z2823⟩⟩,⟨⟨Z404,Z4228,Z7696,Z404⟩,⟨(R u96 Z1446 96),Z5231,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2197,Z5865,Z2197,Z2197⟩,⟨(R Z2997 u114 114),Z6811,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z746 u13 13),Z4783,Z7835,(R Z746 u13 13)⟩,⟨Z1624,Z5430,Z1624,Z1624⟩,⟨(R u77 Z2337 77),(R Z6094 u70 70),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3147,(R Z6931 u70 70),Z3147,Z3147⟩⟩,⟨⟨Z1095,Z4944,Z1095,Z1095⟩,⟨Z1843,Z5619,Z1843,Z1843⟩,⟨(R u112 Z2480 112),Z6427,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3331,Z7067,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z184,Z3862,Z7379,Z184⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5058,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u112 Z2065 112),Z5784,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2856,Z6676,Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4600,Z7736,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u77 Z1502 77),Z5311,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2225,Z5958,Z2225,Z2225⟩,⟨Z3035,Z6841,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4859,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z5508,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),Z6134,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3175,(R Z6988 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u21 Z1163 21),Z4971,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1866,Z5660,Z1866,Z1866⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6493,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3454,Z7124,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u134 134),Z3984,Z7591,(R (R Z271 u5 5) u134 134)⟩,⟨Z1380,Z5098,Z1380,Z1380⟩,⟨Z2115,Z5814,Z2115,Z2115⟩,⟨Z2892,(R Z6722 u70 70),Z2892,Z2892⟩⟩,⟨⟨(R Z591 u10 10),Z4736,Z7760,(R Z591 u10 10)⟩,⟨(R u32 Z1535 32),Z5357,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨Z3067,Z6866,Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4905,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u2 Z1730 2),Z5549,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2409 48),Z6243,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3225,(R Z7006 u70 70),Z3225,Z3225⟩⟩,⟨⟨(R Z1200 u85 85),Z4992,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1934 37),Z5700,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R (R Z2731 u85 85) u101 101),Z6524,(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,⟨Z3566,Z7142,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4096,Z7616,(R Z348 u67 67)⟩,⟨Z1408,Z5179,Z1408,Z1408⟩,⟨Z2167,Z5842,Z2167,Z2167⟩,⟨Z2965,Z6745,Z2965,Z2965⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4763,Z7786,(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1576 32),Z5388,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),(R Z6062 u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3105,(R Z6894 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u82 Z1017 82),Z4927,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5579,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),Z6289,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3255,(R Z7031 u70 70),Z3255,Z3255⟩⟩,⟨⟨(R u96 Z1247 96),Z5016,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u37 Z1989 37),Z5728,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R Z2781 u114 114),Z6556,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3675,Z7166,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3763,Z7356,(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z1333 u10 10) u18 18),Z5042,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u48 Z2032 48),Z5760,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2834 u115 115),Z6637,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u74 Z501 74),Z4348,Z7701,(R u74 Z501 74)⟩,⟨(R u96 Z1456 96),Z5258,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,Z5869,Z2204,Z2204⟩,⟨Z3006,Z6815,Z3006,Z3006⟩⟩,⟨⟨(R u77 Z761 77),Z4812,Z7849,(R u77 Z761 77)⟩,⟨(R u32 Z1634 32),Z5466,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2349 48),Z6105,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3153,(R Z6964 u70 70),Z3153,Z3153⟩⟩,⟨⟨(R Z1121 u18 18),Z4948,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1847,Z5628,Z1847,Z1847⟩,⟨(R u112 Z2484 112),Z6432,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3339,Z7100,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3875,Z7384,(R (R Z188 u66 66) u67 67)⟩,⟨Z1362,Z5064,Z1362,Z1362⟩,⟨(R u112 Z2073 112),Z5788,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,Z6689,Z2865,Z2865⟩⟩,⟨⟨Z544,Z4644,Z7740,Z544⟩,⟨(R u77 Z1511 77),Z5330,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2230,Z5980,Z2230,Z2230⟩,⟨(R Z3046 u115 115),Z6845,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4875,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z5526,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z6143,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3184,(R Z6992 u70 70),Z3184,Z3184⟩⟩,⟨⟨Z1180,Z4975,Z1180,Z1180⟩,⟨Z1870,Z5666,Z1870,Z1870⟩,⟨Z2671,Z6500,Z2671,Z2671⟩,⟨Z3462,Z7128,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z310,Z4028,Z7595,Z310⟩,⟨Z1394,Z5109,Z1394,Z1394⟩,⟨(R Z2134 u73 73),Z5827,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 Z2928 113),(R Z6727 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z616,Z4743,Z7764,Z616⟩,⟨(R u96 Z1549 96),Z5366,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),Z6024,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3077,Z6873,Z3077,Z3077⟩⟩,⟨⟨Z967,Z4910,Z967,Z967⟩,⟨(R (R Z1761 u66 66) u114 114),Z5557,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2429 112),Z6254,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3232,(R Z7017 u70 70),Z3232,Z3232⟩⟩,⟨⟨(R u32 Z1218 32),Z4996,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1967,Z5706,Z1967,Z1967⟩,⟨Z2750,Z6533,Z2750,Z2750⟩,⟨Z3614,Z7153,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z354,Z4140,Z7623,Z354⟩,⟨Z1412,Z5191,Z1412,Z1412⟩,⟨(R u74 Z2172 74),Z5851,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6768,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z671,Z4769,Z7790,Z671⟩,⟨(R u32 Z1581 32),Z5396,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u37 Z2300 37),(R Z6074 u70 70),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3121,(R Z6898 u70 70),Z3121,Z3121⟩⟩,⟨⟨Z1022,Z4931,Z1022,Z1022⟩,⟨Z1820,Z5585,Z1820,Z1820⟩,⟨(R u48 Z2465 48),Z6409,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3260,(R Z7035 u70 70),Z3260,Z3260⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5020,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u37 Z1993 37),Z5738,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R Z2786 u114 114),Z6565,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3708,Z7170,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z3828,Z7360,(R u2 Z154 2)⟩,⟨(R u82 Z1338 82),Z5047,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R u48 Z2041 48),Z5767,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2839 u115 115),Z6648,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4392,Z7714,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u21 Z1471 21),Z5272,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2209,Z5914,Z2209,Z2209⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z6830,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u77 Z765 77),Z4823,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1642 32),Z5478,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z6118,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3157,(R Z6968 u70 70),Z3157,Z3157⟩⟩,⟨⟨Z1148,Z4952,Z1148,Z1148⟩,⟨Z1853,Z5642,Z1853,Z1853⟩,⟨(R u113 Z2516 113),Z6437,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,Z7104,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3880,Z7579,(R Z192 u67 67)⟩,⟨Z1370,Z5072,Z1370,Z1370⟩,⟨Z2083,Z5797,Z2083,Z2083⟩,⟨Z2870,Z6704,Z2870,Z2870⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4688,Z7751,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),Z5339,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2234,Z5994,Z2234,Z2234⟩,⟨(R Z3051 u115 115),Z6850,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4888,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u96 Z1658 96),Z5538,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,Z6155,Z2401,Z2401⟩,⟨Z3193,(R Z6997 u70 70),Z3193,Z3193⟩⟩,⟨⟨Z1192,Z4979,Z1192,Z1192⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),Z5678,(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6510,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3514,Z7133,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z328,Z4056,Z7600,Z328⟩,⟨Z1400,Z5137,Z1400,Z1400⟩,⟨Z2139,Z5832,Z2139,Z2139⟩,⟨(R u113 Z2936 113),Z6732,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u77 Z652 77),Z4753,Z7776,(R u77 Z652 77)⟩,⟨(R u96 Z1559 96),Z5372,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2261 48),(R Z6032 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3082,Z6880,Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4915,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1770,Z5562,Z1770,Z1770⟩,⟨(R u112 Z2433 112),Z6270,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3236,(R Z7021 u70 70),Z3236,Z3236⟩⟩,⟨⟨(R u96 Z1232 96),Z5001,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5712,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6541,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z3618,Z7157,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z366,Z4164,Z7628,Z366⟩,⟨(R u32 Z1420 32),Z5196,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2180 74),Z5856,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2982,Z6773,Z2982,Z2982⟩⟩,⟨⟨(R Z695 u13 13),Z4774,Z7795,(R Z695 u13 13)⟩,⟨(R u96 Z1601 96),Z5414,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u37 Z2309 37),(R Z6079 u70 70),(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨Z3132,(R Z6921 u70 70),Z3132,Z3132⟩⟩,⟨⟨(R u82 Z1029 82),Z4935,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1826,Z5597,Z1826,Z1826⟩,⟨(R u112 Z2472 112),Z6413,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7058,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1284,Z5028,Z1284,Z1284⟩,⟨Z2010,Z5743,Z2010,Z2010⟩,⟨Z2797,Z6579,Z2797,Z2797⟩,⟨Z3719,Z7325,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3832,Z7366,Z158⟩,⟨(R u82 Z1342 82),Z5053,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u48 Z2050 48),Z5774,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2846,Z6660,Z2846,Z2846⟩⟩,⟨⟨Z518,Z4560,Z7727,Z518⟩,⟨(R u21 Z1484 21),Z5297,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2217,Z5946,Z2217,Z2217⟩,⟨Z3026,Z6835,Z3026,Z3026⟩⟩,⟨⟨Z770,Z4839,Z770,Z770⟩,⟨(R u96 Z1646 96),Z5487,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z6129,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3165,(R Z6983 u70 70),Z3165,Z3165⟩⟩,⟨⟨(R u21 Z1159 21),Z4967,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1858,Z5649,Z1858,Z1858⟩,⟨Z2645,Z6442,Z2645,Z2645⟩,⟨Z3437,Z7119,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z262,Z3884,Z7585,Z262⟩,⟨Z1375,Z5082,Z1375,Z1375⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5807,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2887,(R Z6715 u70 70),Z2887,Z2887⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4724,Z7755,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z5346,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2238,Z6006,Z2238,Z2238⟩,⟨Z3056,Z6854,Z3056,Z3056⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4900,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1712,Z5544,Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z6165,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3210,(R Z7002 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R Z1196 u85 85),Z4985,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1930 37),Z5685,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R Z2679 u115 115),Z6517,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3531,Z7138,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z341,Z4072,Z7604,Z341⟩,⟨Z1404,Z5144,Z1404,Z1404⟩,⟨(R Z2159 u10 10),Z5836,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2946,Z6739,Z2946,Z2946⟩⟩,⟨⟨(R u77 Z659 77),Z4759,Z7782,(R u77 Z659 77)⟩,⟨Z1572,Z5376,Z1572,Z1572⟩,⟨(R u112 Z2275 112),(R Z6051 u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,(R Z6888 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R Z1010 u18 18),Z4923,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5574,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2437 112),Z6280,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3251,(R Z7025 u70 70),Z3251,Z3251⟩⟩,⟨⟨(R u96 Z1241 96),Z5012,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u37 Z1978 37),Z5722,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2774,Z6548,Z2774,Z2774⟩,⟨Z3656,Z7161,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z386,Z4184,Z7692,Z386⟩,⟨(R u32 Z1432 32),Z5212,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,Z5861,Z2189,Z2189⟩,⟨Z2991,Z6778,Z2991,Z2991⟩⟩,⟨⟨(R u77 Z707 77),Z4778,Z7823,(R u77 Z707 77)⟩,⟨(R u96 Z1605 96),Z5422,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2328 77),(R Z6088 u70 70),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3141,(R Z6926 u70 70),Z3141,Z3141⟩⟩,⟨⟨(R u21 Z1044 21),Z4940,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1837,Z5612,Z1837,Z1837⟩,⟨(R u112 Z2476 112),Z6422,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7063,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5032,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2022,Z5748,Z2022,Z2022⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z6586,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z3738,Z7329,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3760,Z7349,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1314,Z5037,Z1314,Z1314⟩,⟨(R Z2027 u101 101),Z5757,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2827,Z6600,Z2827,Z2827⟩⟩,⟨⟨(R Z405 u70 70),Z4232,Z7698,(R Z405 u70 70)⟩,⟨(R u96 Z1450 96),Z5232,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2201,Z5866,Z2201,Z2201⟩,⟨(R Z2998 u114 114),Z6812,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z747 u13 13),Z4785,Z7837,(R Z747 u13 13)⟩,⟨(R u32 Z1628 32),Z5453,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2340 77),(R Z6096 u70 70),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3150,(R Z6960 u70 70),Z3150,Z3150⟩⟩,⟨⟨(R u21 Z1099 21),Z4945,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1844,Z5620,Z1844,Z1844⟩,⟨(R u112 Z2481 112),Z6428,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3333,Z7096,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z185,Z3863,Z7380,Z185⟩,⟨(R u82 Z1351 82),Z5059,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2067 112),Z5785,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2861,Z6680,Z2861,Z2861⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4604,Z7737,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u77 Z1504 77),Z5312,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2226,Z5960,Z2226,Z2226⟩,⟨Z3038,Z6842,Z3038,Z3038⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4860,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z5511,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),Z6135,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3180,(R Z6989 u70 70),Z3180,Z3180⟩⟩,⟨⟨(R u21 Z1164 21),Z4972,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1867,Z5661,Z1867,Z1867⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6494,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3455,Z7125,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z300,Z4008,Z7592,Z300⟩,⟨Z1388,Z5101,Z1388,Z1388⟩,⟨Z2121,Z5815,Z2121,Z2121⟩,⟨(R u113 Z2921 113),(R Z6724 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z593 74),Z4737,Z7761,(R u74 Z593 74)⟩,⟨(R u96 Z1546 96),Z5358,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2243 48),Z6018,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3068,Z6867,Z3068,Z3068⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z4906,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5550,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),Z6244,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3226,(R Z7007 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R u32 Z1210 32),Z4993,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1943,Z5701,Z1943,Z1943⟩,⟨Z2734,Z6526,Z2734,Z2734⟩,⟨Z3589,Z7143,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4120,Z7618,(R Z349 u67 67)⟩,⟨Z1409,Z5183,Z1409,Z1409⟩,⟨(R u74 Z2169 74),Z5845,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6746,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4764,Z7787,(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1577 32),Z5389,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),(R Z6064 u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3108,(R Z6895 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u82 Z1018 82),Z4928,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5580,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),Z6405,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3257,(R Z7032 u70 70),Z3257,Z3257⟩⟩,⟨⟨Z1254,Z5017,Z1254,Z1254⟩,⟨(R u37 Z1990 37),Z5730,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R Z2782 u114 114),Z6558,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3677,Z7167,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3764,Z7357,Z141⟩,⟨(R u82 Z1335 82),Z5044,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u48 Z2035 48),Z5761,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2835 u115 115),Z6638,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u74 Z504 74),Z4364,Z7702,(R u74 Z504 74)⟩,⟨(R u96 Z1457 96),Z5269,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2205,Z5870,Z2205,Z2205⟩,⟨Z3009,Z6816,Z3009,Z3009⟩⟩,⟨⟨(R u77 Z762 77),Z4816,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u32 Z1636 32),Z5467,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),Z6106,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3154,(R Z6965 u70 70),Z3154,Z3154⟩⟩,⟨⟨(R u82 Z1134 82),Z4949,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1848,Z5631,Z1848,Z1848⟩,⟨(R u112 Z2485 112),Z6433,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3341,Z7101,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3876,Z7386,(R (R Z189 u66 66) u67 67)⟩,⟨Z1363,Z5065,Z1363,Z1363⟩,⟨(R u112 Z2074 112),Z5792,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2866,Z6692,Z2866,Z2866⟩⟩,⟨⟨Z545,Z4652,Z7748,Z545⟩,⟨(R Z1514 u85 85),Z5332,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2231,Z5986,Z2231,Z2231⟩,⟨(R Z3047 u115 115),Z6846,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4880,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z5528,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z6148,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3189,(R Z6994 u70 70),Z3189,Z3189⟩⟩,⟨⟨Z1181,Z4976,Z1181,Z1181⟩,⟨(R u37 Z1873 37),Z5667,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2672,Z6506,Z2672,Z2672⟩,⟨Z3467,Z7130,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z320,Z4044,Z7596,Z320⟩,⟨Z1395,Z5111,Z1395,Z1395⟩,⟨(R Z2135 u73 73),Z5828,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2930 113),(R Z6728 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u77 Z646 77),Z4745,Z7765,(R u77 Z646 77)⟩,⟨(R u96 Z1556 96),Z5367,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),Z6028,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3078,Z6876,Z3078,Z3078⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4911,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5558,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2430 112),Z6255,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3233,(R Z7018 u70 70),Z3233,Z3233⟩⟩,⟨⟨(R u32 Z1219 32),Z4997,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1971 u101 101),Z5707,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2754,Z6534,Z2754,Z2754⟩,⟨Z3615,Z7154,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z357,Z4148,Z7624,Z357⟩,⟨Z1413,Z5192,Z1413,Z1413⟩,⟨(R u74 Z2177 74),Z5852,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2973,Z6769,Z2973,Z2973⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4770,Z7791,(R (R Z692 u10 10) u13 13)⟩,⟨(R u32 Z1582 32),Z5410,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u37 Z2303 37),(R Z6076 u70 70),(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6899 u70 70),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1025,Z4932,Z1025,Z1025⟩,⟨Z1821,Z5586,Z1821,Z1821⟩,⟨(R u48 Z2467 48),Z6410,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3261,(R Z7036 u70 70),Z3261,Z3261⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5021,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1996,Z5739,Z1996,Z1996⟩,⟨Z2787,Z6567,Z2787,Z2787⟩,⟨Z3710,Z7172,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z3829,Z7361,(R u2 Z155 2)⟩,⟨(R u74 Z1339 74),Z5049,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2044 48),Z5771,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2840,Z6652,Z2840,Z2840⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4512,Z7717,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u21 Z1477 21),Z5274,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2211,Z5930,Z2211,Z2211⟩,⟨(R (R Z3022 u57 57) u187 187),Z6832,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨(R u77 Z766 77),Z4824,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1643 96),Z5479,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z6119,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3158,(R Z6969 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u21 Z1149 21),Z4956,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1854,Z5643,Z1854,Z1854⟩,⟨(R u113 Z2518 113),Z6438,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3433,Z7105,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3881,Z7582,(R u77 (R u65 Z231 65) 77)⟩,⟨Z1372,Z5074,Z1372,Z1372⟩,⟨Z2084,Z5800,Z2084,Z2084⟩,⟨Z2872,Z6708,Z2872,Z2872⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4692,Z7752,(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1522 32),Z5342,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2235,Z5996,Z2235,Z2235⟩,⟨Z3052,Z6851,Z3052,Z3052⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4896,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5541,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2402 48),Z6156,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3206,(R Z6998 u70 70),Z3206,Z3206⟩⟩,⟨⟨Z1193,Z4981,Z1193,Z1193⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),Z5679,(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6512,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3515,Z7134,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z330,Z4060,Z7601,Z330⟩,⟨Z1401,Z5138,Z1401,Z1401⟩,⟨Z2142,Z5833,Z2142,Z2142⟩,⟨(R u113 Z2937 113),Z6735,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u77 Z653 77),Z4754,Z7777,(R u77 Z653 77)⟩,⟨(R u96 Z1560 96),Z5373,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2269 112),(R Z6038 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3092,Z6881,Z3092,Z3092⟩⟩,⟨⟨Z989,Z4916,Z989,Z989⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5563,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2434 112),Z6272,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3248,(R Z7022 u70 70),Z3248,Z3248⟩⟩,⟨⟨(R u96 Z1235 96),Z5002,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5714,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6542,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z3619,Z7158,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z378,Z4168,Z7688,Z378⟩,⟨(R u32 Z1425 32),Z5197,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2181 74),Z5858,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2984,Z6774,Z2984,Z2984⟩⟩,⟨⟨(R Z697 u10 10),Z4775,Z7796,(R Z697 u10 10)⟩,⟨(R u96 Z1602 96),Z5415,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u37 Z2312 37),(R Z6080 u70 70),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3135,(R Z6922 u70 70),Z3135,Z3135⟩⟩,⟨⟨(R u82 Z1030 82),Z4936,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1828,Z5608,Z1828,Z1828⟩,⟨(R u112 Z2473 112),Z6414,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7059,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1287,Z5029,Z1287,Z1287⟩,⟨Z2013,Z5744,Z2013,Z2013⟩,⟨Z2807,Z6580,Z2807,Z2807⟩,⟨Z3721,Z7326,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3859,Z7367,Z159⟩,⟨(R u74 Z1343 74),Z5055,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2058 112),Z5776,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2847,Z6664,Z2847,Z2847⟩⟩,⟨⟨Z519,Z4568,Z7728,Z519⟩,⟨(R Z1489 u13 13),Z5303,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2219,Z5950,Z2219,Z2219⟩,⟨Z3029,Z6836,Z3029,Z3029⟩⟩,⟨⟨Z775,Z4843,Z775,Z775⟩,⟨(R u96 Z1647 96),Z5501,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z6130,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3166,(R Z6985 u70 70),Z3166,Z3166⟩⟩,⟨⟨(R u21 Z1160 21),Z4968,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1859,Z5651,Z1859,Z1859⟩,⟨Z2646,Z6444,Z2646,Z2646⟩,⟨Z3439,Z7121,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z263,Z3885,Z7586,Z263⟩,⟨Z1376,Z5092,Z1376,Z1376⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5809,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2888,(R Z6718 u70 70),Z2888,Z2888⟩⟩,⟨⟨Z565,Z4732,Z7757,Z565⟩,⟨(R u32 Z1532 32),Z5347,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2239,Z6008,Z2239,Z2239⟩,⟨Z3060,Z6855,Z3060,Z3060⟩⟩,⟨⟨Z936,Z4902,Z936,Z936⟩,⟨Z1723,Z5545,Z1723,Z1723⟩,⟨(R u48 Z2406 48),Z6168,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3211,(R Z7003 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R Z1197 u85 85),Z4986,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1931 37),Z5692,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u113 Z2708 113),Z6518,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3533,Z7139,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z342,Z4080,Z7612,Z342⟩,⟨Z1405,Z5156,Z1405,Z1405⟩,⟨(R Z2162 u10 10),Z5837,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2958,Z6741,Z2958,Z2958⟩⟩,⟨⟨(R u77 Z660 77),Z4760,Z7783,(R u77 Z660 77)⟩,⟨(R u32 Z1573 32),Z5379,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),(R Z6052 u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3102,(R Z6890 u70 70),Z3102,Z3102⟩⟩,⟨⟨Z1014,Z4924,Z1014,Z1014⟩,⟨Z1796,Z5576,Z1796,Z1796⟩,⟨Z2453,Z6284,Z2453,Z2453⟩,⟨Z3252,(R Z7026 u70 70),Z3252,Z3252⟩⟩,⟨⟨(R u96 Z1242 96),Z5013,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u37 Z1980 37),Z5723,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z2775,Z6550,Z2775,Z2775⟩,⟨Z3658,Z7162,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z400 u70 70),Z4188,Z7693,(R Z400 u70 70)⟩,⟨(R u96 Z1440 96),Z5213,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2191,Z5862,Z2191,Z2191⟩,⟨(R Z2993 u114 114),Z6807,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z724,Z4780,Z7825,Z724⟩,⟨(R u96 Z1606 96),Z5423,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2331 77),(R Z6089 u70 70),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3143,(R Z6928 u70 70),Z3143,Z3143⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z4941,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1838,Z5615,Z1838,Z1838⟩,⟨(R u112 Z2477 112),Z6424,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7064,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5033,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2023,Z5749,Z2023,Z2023⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z6587,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z3739,Z7330,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3761,Z7353,(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R Z1328 u10 10) u18 18),Z5040,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2028,Z5758,Z2028,Z2028⟩,⟨Z2829,Z6632,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z497 74),Z4252,Z7699,(R u74 Z497 74)⟩,⟨(R u96 Z1451 96),Z5234,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2202,Z5867,Z2202,Z2202⟩,⟨Z2999,Z6813,Z2999,Z2999⟩⟩,⟨⟨(R Z748 u13 13),Z4787,Z7840,(R Z748 u13 13)⟩,⟨(R u32 Z1630 32),Z5454,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2342 u101 101),(R Z6098 u70 70),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3151,(R Z6961 u70 70),Z3151,Z3151⟩⟩,⟨⟨(R u21 Z1104 21),Z4946,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1845,Z5623,Z1845,Z1845⟩,⟨(R u112 Z2482 112),Z6429,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3335,Z7097,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z186,Z3873,Z7381,Z186⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5061,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u112 Z2070 112),Z5786,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2862,Z6684,Z2862,Z2862⟩⟩,⟨⟨(R (R Z537 u3 3) u139 139),Z4616,Z7738,(R (R Z537 u3 3) u139 139)⟩,⟨Z1505,Z5327,Z1505,Z1505⟩,⟨Z2228,Z5966,Z2228,Z2228⟩,⟨Z3041,Z6843,Z3041,Z3041⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4861,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z5520,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z6136,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3181,(R Z6990 u70 70),Z3181,Z3181⟩⟩,⟨⟨Z1167,Z4973,Z1167,Z1167⟩,⟨Z1868,Z5662,Z1868,Z1868⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6496,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3456,Z7126,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z308,Z4012,Z7593,Z308⟩,⟨Z1389,Z5105,Z1389,Z1389⟩,⟨(R Z2131 u73 73),Z5816,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 Z2924 113),(R Z6725 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z594 74),Z4739,Z7762,(R u74 Z594 74)⟩,⟨(R u96 Z1547 96),Z5362,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2247 48),Z6020,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3074,Z6870,Z3074,Z3074⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z4907,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1749,Z5554,Z1749,Z1749⟩,⟨(R u48 Z2411 48),Z6250,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3228,(R Z7008 u70 70),Z3228,Z3228⟩⟩,⟨⟨(R u32 Z1215 32),Z4994,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1950,Z5703,Z1950,Z1950⟩,⟨Z2748,Z6528,Z2748,Z2748⟩,⟨Z3591,Z7144,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4124,Z7619,(R Z351 u67 67)⟩,⟨Z1410,Z5188,Z1410,Z1410⟩,⟨Z2170,Z5846,Z2170,Z2170⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z6747,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4765,Z7788,(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1578 32),Z5393,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),(R Z6066 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3109,(R Z6896 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u82 Z1019 82),Z4929,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5581,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),Z6406,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3258,(R Z7033 u70 70),Z3258,Z3258⟩⟩,⟨⟨Z1255,Z5018,Z1255,Z1255⟩,⟨(R u37 Z1991 37),Z5731,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨(R Z2783 u114 114),Z6560,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3680,Z7168,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3826,Z7358,(R u2 Z152 2)⟩,⟨(R u74 Z1336 74),Z5045,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2038 48),Z5764,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2836 u115 115),Z6639,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4384,Z7703,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5270,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2206,Z5871,Z2206,Z2206⟩,⟨Z3018,Z6817,Z3018,Z3018⟩⟩,⟨⟨(R u77 Z763 77),Z4818,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u32 Z1637 32),Z5470,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2351 48),Z6108,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3155,(R Z6966 u70 70),Z3155,Z3155⟩⟩,⟨⟨(R u82 Z1139 82),Z4950,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1850,Z5637,Z1850,Z1850⟩,⟨(R u112 Z2487 112),Z6434,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3394,Z7102,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3878,Z7393,(R (R Z190 u66 66) u67 67)⟩,⟨Z1364,Z5067,Z1364,Z1364⟩,⟨(R u112 Z2076 112),Z5794,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2867,Z6696,Z2867,Z2867⟩⟩,⟨⟨Z548,Z4672,Z7749,Z548⟩,⟨Z1519,Z5336,Z1519,Z1519⟩,⟨Z2232,Z5990,Z2232,Z2232⟩,⟨(R Z3049 u115 115),Z6847,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4882,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),Z5529,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),Z6153,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3190,(R Z6995 u70 70),Z3190,Z3190⟩⟩,⟨⟨Z1184,Z4977,Z1184,Z1184⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),Z5669,(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨Z2673,Z6508,Z2673,Z2673⟩,⟨Z3510,Z7131,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4048,Z7598,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1397,Z5114,Z1397,Z1397⟩,⟨Z2136,Z5830,Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R Z6729 u70 70),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u77 Z647 77),Z4751,Z7767,(R u77 Z647 77)⟩,⟨(R u96 Z1557 96),Z5368,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),(R Z6029 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3080,Z6878,Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4912,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5560,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2431 112),Z6258,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3234,(R Z7019 u70 70),Z3234,Z3234⟩⟩,⟨⟨(R u32 Z1221 32),Z4999,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5710,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6535,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z3616,Z7155,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z359,Z4152,Z7625,Z359⟩,⟨(R u32 Z1414 32),Z5194,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2178 74),Z5853,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2975,Z6770,Z2975,Z2975⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4771,Z7792,(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1599 96),Z5411,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u37 Z2306 37),(R Z6077 u70 70),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6900 u70 70),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 Z1027 82),Z4933,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1822,Z5588,Z1822,Z1822⟩,⟨(R u48 Z2469 48),Z6411,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3262,Z7055,Z3262,Z3262⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5024,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2002,Z5741,Z2002,Z2002⟩,⟨Z2795,Z6568,Z2795,Z2795⟩,⟨Z3716,Z7322,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z156 2),Z3830,Z7364,(R u2 Z156 2)⟩,⟨Z1340,Z5050,Z1340,Z1340⟩,⟨(R u48 Z2045 48),Z5772,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2841,Z6656,Z2841,Z2841⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4520,Z7718,(R u74 (R Z511 u66 66) 74)⟩,⟨Z1479,Z5283,Z1479,Z1479⟩,⟨Z2212,Z5934,Z2212,Z2212⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6833,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z767,Z4825,Z767,Z767⟩,⟨(R u96 Z1644 96),Z5480,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z6120,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3163,(R Z6970 u70 70),Z3163,Z3163⟩⟩,⟨⟨(R u21 Z1151 21),Z4958,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1856,Z5645,Z1856,Z1856⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6439,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3434,Z7106,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3882,Z7583,(R u2 Z258 2)⟩,⟨Z1373,Z5078,Z1373,Z1373⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z5801,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2873,Z6712,Z2873,Z2873⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4716,Z7753,(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1523 32),Z5344,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2236,Z6002,Z2236,Z2236⟩,⟨Z3054,Z6852,Z3054,Z3054⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4897,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2403 48),Z6160,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3207,(R Z6999 u70 70),Z3207,Z3207⟩⟩,⟨⟨Z1194,Z4982,Z1194,Z1194⟩,⟨Z1924,Z5681,Z1924,Z1924⟩,⟨(R (R Z2677 u114 114) u115 115),Z6514,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3528,Z7135,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z334,Z4064,Z7602,Z334⟩,⟨Z1402,Z5140,Z1402,Z1402⟩,⟨Z2144,Z5834,Z2144,Z2144⟩,⟨(R u113 Z2939 113),Z6737,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u77 Z654 77),Z4757,Z7778,(R u77 Z654 77)⟩,⟨(R u96 Z1561 96),Z5374,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2273 112),(R Z6049 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3099,Z6883,Z3099,Z3099⟩⟩,⟨⟨Z999,Z4921,Z999,Z999⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5564,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2435 112),Z6276,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3249,(R Z7023 u70 70),Z3249,Z3249⟩⟩,⟨⟨(R u96 Z1236 96),Z5004,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1976 u70 70),Z5716,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2762,Z6543,Z2762,Z2762⟩,⟨Z3620,Z7159,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z379,Z4172,Z7690,Z379⟩,⟨(R u32 Z1426 32),Z5198,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2182 74),Z5859,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2985,Z6776,Z2985,Z2985⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4776,Z7819,(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1603 96),Z5416,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2318 u13 13),(R Z6084 u70 70),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3137,(R Z6923 u70 70),Z3137,Z3137⟩⟩,⟨⟨(R u82 Z1031 82),Z4938,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1832,Z5610,Z1832,Z1832⟩,⟨(R u112 Z2474 112),Z6415,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7061,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5030,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2020,Z5746,Z2020,Z2020⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z6584,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨Z3733,Z7327,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3860,Z7368,Z160⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5056,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u112 Z2061 112),Z5777,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2852,Z6668,Z2852,Z2852⟩⟩,⟨⟨Z522,Z4584,Z7734,Z522⟩,⟨(R u77 Z1498 77),Z5308,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2223,(R Z5954 u70 70),Z2223,Z2223⟩,⟨Z3031,Z6837,Z3031,Z3031⟩⟩,⟨⟨Z777,Z4848,Z777,Z777⟩,⟨(R u96 Z1648 96),Z5504,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z6132,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3167,(R Z6986 u70 70),Z3167,Z3167⟩⟩,⟨⟨(R u21 Z1161 21),Z4969,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1860,Z5653,Z1860,Z1860⟩,⟨Z2647,Z6445,Z2647,Z2647⟩,⟨Z3451,Z7122,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u2 Z266 2),Z3886,Z7588,(R u2 Z266 2)⟩,⟨Z1378,Z5094,Z1378,Z1378⟩,⟨Z2110,Z5812,Z2110,Z2110⟩,⟨Z2890,(R Z6720 u70 70),Z2890,Z2890⟩⟩,⟨⟨(R Z588 u10 10),Z4733,Z7758,(R Z588 u10 10)⟩,⟨(R u32 Z1533 32),Z5353,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2240,Z6012,Z2240,Z2240⟩,⟨Z3061,Z6863,Z3061,Z3061⟩⟩,⟨⟨Z941,Z4903,Z941,Z941⟩,⟨(R u2 Z1725 2),Z5547,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2407 48),Z6241,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3222,(R Z7004 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R Z1198 u85 85),Z4990,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1932 37),Z5697,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R u113 Z2712 113),Z6520,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3539,Z7140,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z346,Z4084,Z7614,Z346⟩,⟨Z1406,Z5164,Z1406,Z1406⟩,⟨Z2164,Z5838,Z2164,Z2164⟩,⟨Z2959,Z6742,Z2959,Z2959⟩⟩,⟨⟨(R u77 Z664 77),Z4761,Z7784,(R u77 Z664 77)⟩,⟨(R u32 Z1574 32),Z5380,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),(R Z6058 u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3103,(R Z6891 u70 70),Z3103,Z3103⟩⟩,⟨⟨(R Z1015 u18 18),Z4925,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R Z1812 u115 115),Z5577,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2456 48),Z6286,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3253,(R Z7027 u70 70),Z3253,Z3253⟩⟩,⟨⟨(R u96 Z1244 96),Z5014,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u37 Z1981 37),Z5724,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨Z2776,Z6552,Z2776,Z2776⟩,⟨Z3671,Z7163,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z401 u70 70),Z4216,Z7694,(R Z401 u70 70)⟩,⟨(R u96 Z1444 96),Z5225,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2192,Z5863,Z2192,Z2192⟩,⟨(R Z2994 u114 114),Z6808,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z741,Z4781,Z7827,Z741⟩,⟨(R u96 Z1607 96),Z5427,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2333,(R Z6090 u70 70),Z2333,Z2333⟩,⟨Z3144,(R Z6929 u70 70),Z3144,Z3144⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z4942,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1839,Z5616,Z1839,Z1839⟩,⟨(R u112 Z2478 112),Z6425,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7065,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5034,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2024 u101 101),Z5750,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2821,Z6588,Z2821,Z2821⟩,⟨Z3741,Z7343,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3762,Z7355,(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1330 u10 10),Z5041,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2029 u101 101),Z5759,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2833,Z6636,Z2833,Z2833⟩⟩,⟨⟨(R u74 Z498 74),Z4308,Z7700,(R u74 Z498 74)⟩,⟨(R u96 Z1452 96),Z5237,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,Z5868,Z2203,Z2203⟩,⟨Z3005,Z6814,Z3005,Z3005⟩⟩,⟨⟨Z749,Z4804,Z7846,Z749⟩,⟨(R u32 Z1632 32),Z5464,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2348,(R Z6100 u70 70),Z2348,Z2348⟩,⟨Z3152,(R Z6962 u70 70),Z3152,Z3152⟩⟩,⟨⟨(R u21 Z1105 21),Z4947,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1846,Z5624,Z1846,Z1846⟩,⟨(R u112 Z2483 112),Z6431,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3337,Z7098,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z187,Z3874,Z7382,Z187⟩,⟨Z1360,Z5063,Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z5787,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2864,Z6688,Z2864,Z2864⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4620,Z7739,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u77 Z1508 77),Z5328,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2229,Z5977,Z2229,Z2229⟩,⟨Z3044,Z6844,Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4867,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z5524,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z6141,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3182,(R Z6991 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z1173,Z4974,Z1173,Z1173⟩,⟨Z1869,Z5665,Z1869,Z1869⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6498,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3460,Z7127,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z309,Z4016,Z7594,Z309⟩,⟨Z1390,Z5107,Z1390,Z1390⟩,⟨(R Z2133 u73 73),Z5824,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 Z2927 113),(R Z6726 u70 70),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z595 74),Z4740,Z7763,(R u74 Z595 74)⟩,⟨(R u96 Z1548 96),Z5363,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2248 48),Z6022,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3075,Z6872,Z3075,Z3075⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z4909,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1759 u114 114),Z5555,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2428 112),Z6252,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3229,(R Z7016 u70 70),Z3229,Z3229⟩⟩,⟨⟨(R u32 Z1216 32),Z4995,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1962,Z5704,Z1962,Z1962⟩,⟨Z2749,Z6532,Z2749,Z2749⟩,⟨Z3595,Z7152,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4132,Z7620,(R Z352 u67 67)⟩,⟨Z1411,Z5189,Z1411,Z1411⟩,⟨(R u74 Z2171 74),Z5849,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6766,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4767,Z7789,(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1579 32),Z5394,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,(R Z6068 u70 70),Z2295,Z2295⟩,⟨Z3115,(R Z6897 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z1021,Z4930,Z1021,Z1021⟩,⟨Z1818,Z5582,Z1818,Z1818⟩,⟨(R u48 Z2464 48),Z6408,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3259,(R Z7034 u70 70),Z3259,Z3259⟩⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5019,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u37 Z1992 37),Z5734,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R Z2785 u114 114),Z6564,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3684,Z7169,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z3827,Z7359,(R u2 Z153 2)⟩,⟨Z1337,Z5046,Z1337,Z1337⟩,⟨(R u48 Z2039 48),Z5765,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2838 u115 115),Z6640,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4388,Z7704,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1466,Z5271,Z1466,Z1466⟩,⟨Z2208,Z5872,Z2208,Z2208⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z6829,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u77 Z764 77),Z4822,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u32 Z1639 32),Z5473,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2352 48),Z6117,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3156,(R Z6967 u70 70),Z3156,Z3156⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4951,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1852,Z5638,Z1852,Z1852⟩,⟨(R u113 Z2515 113),Z6436,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,Z7103,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3879,Z7578,(R (R Z191 u66 66) u67 67)⟩,⟨Z1369,Z5069,Z1369,Z1369⟩,⟨Z2079,Z5795,Z2079,Z2079⟩,⟨Z2869,Z6700,Z2869,Z2869⟩⟩,⟨⟨Z557,Z4684,Z7750,Z557⟩,⟨(R u32 Z1520 32),Z5337,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2233,Z5992,Z2233,Z2233⟩,⟨(R Z3050 u115 115),Z6849,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u82 Z920 82),Z4887,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u96 Z1657 96),Z5534,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),Z6154,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3191,(R Z6996 u70 70),Z3191,Z3191⟩⟩,⟨⟨Z1191,Z4978,Z1191,Z1191⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z5671,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2674,Z6509,Z2674,Z2674⟩,⟨Z3512,Z7132,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4052,Z7599,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1398,Z5132,Z1398,Z1398⟩,⟨Z2138,Z5831,Z2138,Z2138⟩,⟨(R u113 Z2934 113),(R Z6730 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u77 Z648 77),Z4752,Z7768,(R u77 Z648 77)⟩,⟨(R u96 Z1558 96),Z5371,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),(R Z6030 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3081,Z6879,Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4913,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1765,Z5561,Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z6266,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3235,(R Z7020 u70 70),Z3235,Z3235⟩⟩,⟨⟨(R u96 Z1229 96),Z5000,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5711,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6536,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z3617,Z7156,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z360,Z4160,Z7627,Z360⟩,⟨(R u32 Z1418 32),Z5195,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2179,Z5855,Z2179,Z2179⟩,⟨Z2976,Z6772,Z2976,Z2976⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4773,Z7793,(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1600 96),Z5413,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2307,(R Z6078 u70 70),Z2307,Z2307⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6919 u70 70),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 Z1028 82),Z4934,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1824,Z5589,Z1824,Z1824⟩,⟨(R u48 Z2471 48),Z6412,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3264,Z7057,Z3264,Z3264⟩⟩,⟨⟨Z1281,Z5027,Z1281,Z1281⟩,⟨Z2009,Z5742,Z2009,Z2009⟩,⟨Z2796,Z6577,Z2796,Z2796⟩,⟨Z3718,Z7323,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z157 2),Z3831,Z7365,(R u2 Z157 2)⟩,⟨(R u82 (R u74 Z1341 74) 82),Z5052,(R u82 (R u74 Z1341 74) 82),(R u82 (R u74 Z1341 74) 82)⟩,⟨(R u48 Z2047 48),Z5773,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2843,Z6657,Z2843,Z2843⟩⟩,⟨⟨Z512,Z4556,Z7723,Z512⟩,⟨(R u21 Z1481 21),Z5291,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2214,Z5938,Z2214,Z2214⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6834,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z768,Z4837,Z768,Z768⟩,⟨(R u96 Z1645 96),Z5484,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z6126,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3164,(R Z6982 u70 70),Z3164,Z3164⟩⟩,⟨⟨(R u21 Z1152 21),Z4966,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1857,Z5646,Z1857,Z1857⟩,⟨Z2628,Z6440,Z2628,Z2628⟩,⟨Z3436,Z7118,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z261,Z3883,Z7584,Z261⟩,⟨Z1374,Z5080,Z1374,Z1374⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5805,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2879,(R Z6713 u70 70),Z2879,Z2879⟩⟩,⟨⟨(R Z563 u67 67),Z4720,Z7754,(R Z563 u67 67)⟩,⟨(R u32 Z1530 32),Z5345,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2237,Z6004,Z2237,Z2237⟩,⟨Z3055,Z6853,Z3055,Z3055⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4899,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5543,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),Z6164,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3208,(R Z7000 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R Z1195 u85 85),Z4983,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1927 37),Z5682,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6516,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3530,Z7136,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z336,Z4068,Z7603,Z336⟩,⟨Z1403,Z5142,Z1403,Z1403⟩,⟨(R Z2158 u10 10),Z5835,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2942,Z6738,Z2942,Z2942⟩⟩,⟨⟨(R u77 Z658 77),Z4758,Z7780,(R u77 Z658 77)⟩,⟨Z1570,Z5375,Z1570,Z1570⟩,⟨(R u112 Z2274 112),(R Z6050 u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3100,(R Z6885 u70 70),Z3100,Z3100⟩⟩,⟨⟨Z1009,Z4922,Z1009,Z1009⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5565,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),Z6278,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3250,(R Z7024 u70 70),Z3250,Z3250⟩⟩,⟨⟨(R u96 Z1238 96),Z5006,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨Z2770,Z6544,Z2770,Z2770⟩,⟨Z3653,Z7160,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z385,Z4176,Z7691,Z385⟩,⟨(R u32 Z1431 32),Z5205,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2183,Z5860,Z2183,Z2183⟩,⟨Z2988,Z6777,Z2988,Z2988⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4777,Z7821,(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1604 96),Z5417,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,(R Z6085 u70 70),Z2327,Z2327⟩,⟨Z3138,(R Z6925 u70 70),Z3138,Z3138⟩⟩,⟨⟨Z1040,Z4939,Z1040,Z1040⟩,⟨Z1834,Z5611,Z1834,Z1834⟩,⟨(R u112 Z2475 112),Z6416,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7062,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1302 u81 81),Z5031,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2021,Z5747,Z2021,Z2021⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z6585,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z3735,Z7328,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u132 132),Z3861,Z7369,(R (R Z166 u3 3) u132 132)⟩,⟨(R u82 Z1348 82),Z5057,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2064 112),Z5778,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2853,Z6672,Z2853,Z2853⟩⟩,⟨⟨Z531,Z4588,Z7735,Z531⟩,⟨Z1499,Z5309,Z1499,Z1499⟩,⟨Z2224,(R Z5956 u70 70),Z2224,Z2224⟩,⟨Z3032,Z6839,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4857,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z5505,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z6133,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3168,(R Z6987 u70 70),Z3168,Z3168⟩⟩,⟨⟨(R u21 Z1162 21),Z4970,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1865,Z5658,Z1865,Z1865⟩,⟨Z2648,Z6448,Z2648,Z2648⟩,⟨Z3452,Z7123,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z267,Z3980,Z7590,Z267⟩,⟨Z1379,Z5096,Z1379,Z1379⟩,⟨Z2112,Z5813,Z2112,Z2112⟩,⟨Z2891,(R Z6721 u70 70),Z2891,Z2891⟩⟩,⟨⟨Z590,Z4734,Z7759,Z590⟩,⟨(R u32 Z1534 32),Z5356,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2241,Z6013,Z2241,Z2241⟩,⟨Z3066,Z6865,Z3066,Z3066⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z4904,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u2 Z1727 2),Z5548,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2408 48),Z6242,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3224,(R Z7005 u70 70),Z3224,Z3224⟩⟩,⟨⟨Z1199,Z4991,Z1199,Z1199⟩,⟨(R u37 Z1933 37),Z5699,(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨(R u113 Z2718 113),Z6522,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3564,Z7141,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4088,Z7615,(R Z347 u67 67)⟩,⟨Z1407,Z5177,Z1407,Z1407⟩,⟨(R u74 Z2166 74),Z5841,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2962,Z6744,Z2962,Z2962⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4762,Z7785,(R u77 (R Z665 u73 73) 77)⟩,⟨(R u32 Z1575 32),Z5381,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),(R Z6060 u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3104,(R Z6892 u70 70),Z3104,Z3104⟩⟩,⟨⟨(R u82 Z1016 82),Z4926,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1813 u67 67),Z5578,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2457 48),Z6288,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3254,(R Z7029 u70 70),Z3254,Z3254⟩⟩,⟨⟨(R u96 Z1245 96),Z5015,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u37 Z1988 37),Z5727,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2780,Z6554,Z2780,Z2780⟩,⟨Z3672,Z7165,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4220,Z7695,(R Z403 u70 70)⟩,⟨(R u96 Z1445 96),Z5227,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,Z5864,Z2193,Z2193⟩,⟨(R Z2996 u114 114),Z6809,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z742,Z4782,Z7828,Z742⟩,⟨(R u96 Z1608 96),Z5429,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2334 77),(R Z6092 u70 70),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3146,(R Z6930 u70 70),Z3146,Z3146⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z4943,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1840,Z5618,Z1840,Z1840⟩,⟨(R u112 Z2479 112),Z6426,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7066,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1307,Z5035,Z1307,Z1307⟩,⟨(R Z2025 u101 101),Z5751,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2822,Z6592,Z2822,Z2822⟩,⟨Z3758,Z7344,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35532 ok35532)
