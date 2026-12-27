import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s16642 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1107962482066227212) (lf 1204363) (lf 1204363)) (lf 137451705688218) (lf 16846250187) (lf 7527109346167288709164)) (node (node (lf 82209907429036952849072136) (lf 111055640870932) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 110514274869385) (lf 69827377979483) (lf 88519813005320)) (node (node (lf 85837127663781805736280084) (lf 9076743924857162055706) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 14027448521) (lf 3326251) (lf 115459526115364)) (node (node (lf 12819226767) (lf 1098987168514752562) (lf 12819226767) (lf 12819226767)) (lf 52232909905995) (lf 3277179) (lf 7453178234893030866952))) (node (node (node (lf 110511187435657) (lf 7453376395475658784780) (lf 110511187435657) (lf 110511187435657)) (lf 4228341791) (lf 16108044494) (lf 1135001672554086444)) (node (node (lf 46732801155093) (lf 945866977925742612) (lf 46732801155093) (lf 46732801155093)) (lf 129207314784459) (lf 114852675792889672658288700) (lf 1157507577001721868)) (node (node (lf 8191075032088930599054) (lf 891820483057057828) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1744981) (lf 3547567) (lf 141303753916466)) (node (node (lf 168228903354419) (lf 9076897070334237114436) (lf 168228903354419) (lf 168228903354419)) (lf 8389369947) (lf 131954482593904) (lf 1062924286098227208))) (node (node (node (lf 42333143965709) (lf 82465788182548) (lf 42333143965709) (lf 42333143965709)) (lf 1548465) (lf 16846315731) (lf 1116992771602710582)) (node (node (lf 100615985488019) (lf 1062931982679572502) (lf 100615985488019) (lf 100615985488019)) (lf 100344827939109294114897932) (lf 3416479) (lf 10804871188)) (node (node (lf 1491112) (lf 1126010965704917028) (lf 1491112) (lf 1491112)) (lf 65426781003847) (lf 3293523) (lf 630578715964833800)) (node (lf 11437512784544570728470) (lf 14967038111) (lf 837753102030815256) (lf 8707754990291166740488))) (node (node (node (lf 43433863667727) (lf 3355738132) (lf 43433863667727) (lf 43433863667727)) (lf 117111747322053) (lf 8523800663) (lf 1135020364251758670)) (node (node (lf 32437673631771) (lf 1107970178647621658) (lf 32437673631771) (lf 32437673631771)) (lf 14027448519) (lf 3326235) (lf 141297579278362)) (node (node (lf 24741897609229) (lf 945864778902454314) (lf 24741897609229) (lf 24741897609229)) (lf 9076798002144061571222) (lf 3441009) (lf 882780298318872584)) (node (lf 12416622761) (lf 1990851) (lf 981870489130188828) (lf 76969169551372)))) (node (node (node (node (lf 172041) (lf 891789696731267084) (lf 172041) (lf 172041)) (lf 4094074909) (lf 62129722466349) (lf 8043699245025388494892)) (node (node (lf 114908697043081) (lf 891820483057057812) (lf 114908697043081) (lf 114908697043081)) (lf 14564270277) (lf 1702428837122097210) (lf 141296371318792)) (node (node (lf 103364831715482) (lf 111055640805412) (lf 103364831715482) (lf 103364831715482)) (lf 1728595) (lf 3195187) (lf 137449758998564)) (node (node (lf 7583703087) (lf 1108015258624950322) (lf 7583703087) (lf 7583703087)) (lf 50033349713947) (lf 3391869) (lf 74769609555976))) (node (node (node (lf 109961364504713) (lf 8707773006888699510796) (lf 109961364504713) (lf 109961364504713)) (lf 4228243487) (lf 15705161902) (lf 1135002772065714222)) (node (node (lf 1237015) (lf 1062964968028782612) (lf 1237015) (lf 1237015)) (lf 8634004080183119200394) (lf 139105067180221) (lf 141296639754252)) (node (node (lf 270367) (lf 1098986069003108388) (lf 270367) (lf 270367)) (lf 64327135158293) (lf 3162443) (lf 1157554859894734918)) (node (node (lf 29140480991253) (lf 9002920943954426413126) (lf 29140480991253) (lf 29140480991253)) (lf 6241755165) (lf 774698309201002512) (lf 882780298319118344))) (node (node (node (lf 95118293049483) (lf 909809593067159572) (lf 95118293049483) (lf 95118293049483)) (lf 2105529) (lf 66528305913909) (lf 8043744288718243676218)) (node (node (lf 963870386017198226) (lf 891795194289405974) (lf 963870386017198226) (lf 963870386017198226)) (lf 130305886871693) (lf 3547567) (lf 141301337702420)) (node (node (lf 11879653513) (lf 1108015258624950308) (lf 11879653513) (lf 11879653513)) (lf 65426780905495) (lf 3178841) (lf 7453115184498247565320)) (node (lf 16577454263) (lf 729169) (lf 1134990677437808664) (lf 9002920909869565952008))) (node (node (node (lf 113810124955787) (lf 115454224138260) (lf 113810124955787) (lf 113810124955787)) (lf 1630279) (lf 135805995245751) (lf 9298140915524447191126)) (node (node (lf 1270064576834273307) (lf 945840589646413850) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 13893197967) (lf 3473693) (lf 1157554856941944858)) (node (node (lf 130304007577741) (lf 1107996566926999594) (lf 130304007577741) (lf 130304007577741)) (lf 8120901657) (lf 3178869) (lf 1062924286098046984)) (node (lf 16711622809) (lf 16174882985) (lf 774706005782396958) (lf 675616912335618060)))) (node (node (node (node (lf 303117) (lf 909804095509250060) (lf 303117) (lf 303117)) (lf 8389107741) (lf 139104127639757) (lf 9298086849239174463532)) (node (node (lf 10403111059) (lf 1107993268392067092) (lf 10403111059) (lf 10403111059)) (lf 1663051) (lf 1135045111048913114) (lf 1157536164036034568)) (node (node (lf 17044242358287) (lf 137447141097508) (lf 17044242358287) (lf 17044242358287)) (lf 185823505596499) (lf 3326259) (lf 141300532297770)) (node (node (lf 11879702697) (lf 9002902928456405270596) (lf 11879702697) (lf 11879702697)) (lf 138003676356763) (lf 3506557) (lf 909801896485879816))) (node (node (node (lf 10403029131) (lf 882783596853755918) (lf 10403029131) (lf 10403029131)) (lf 12819226783) (lf 13577380161132188794928) (lf 1080962875072053300)) (node (node (lf 47832447049751) (lf 693636808403271702) (lf 47832447049751) (lf 47832447049751)) (lf 44535388921925) (lf 2105473) (lf 1157562552583929868)) (node (node (lf 1319071) (lf 945864778902454308) (lf 1319071) (lf 1319071)) (lf 134704470319301) (lf 3342667) (lf 1157562556744679498)) (node (node (lf 93091568025198314593222676) (lf 9224434997425697816650) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6376087583) (lf 900799098767605776) (lf 7305793433487435923464))) (node (node (node (lf 112711552966797) (lf 882790193923571732) (lf 112711552966797) (lf 112711552966797)) (lf 9445588753034933305504) (lf 1135043461982863540) (lf 981886981804605498)) (node (node (lf 13745439023113) (lf 9224281846451064619030) (lf 13745439023113) (lf 13745439023113)) (lf 8707800064226900869260) (lf 3440913) (lf 82465788272662)) (node (node (lf 1384585) (lf 108856349179946) (lf 1384585) (lf 1384585)) (lf 122609976631495) (lf 3408225) (lf 639585915219591176)) (node (lf 8120639543) (lf 1826977) (lf 774704906270769180) (lf 9002956938666584981512))) (node (node (node (lf 927828394321764490) (lf 107756703268884) (lf 927828394321764490) (lf 927828394321764490)) (lf 113263121064130) (lf 135805928128694) (lf 1135024762298269782)) (node (node (lf 120407060603027) (lf 7748515301152875118618) (lf 120407060603027) (lf 120407060603027)) (lf 5436465229) (lf 3522847) (lf 17247387684)) (node (node (lf 129754184654988) (lf 891820483057057842) (lf 129754184654988) (lf 129754184654988)) (lf 16711885015) (lf 3424633) (lf 5682272789415183171592)) (node (lf 67623924949019) (lf 16107765928) (lf 837756400565698590) (lf 76968632811532)))) (node (node (node (node (lf 565285) (lf 7453367388276404027404) (lf 565285) (lf 565285)) (lf 12684992669) (lf 1135037413930401964) (lf 9298140892434703007788)) (node (node (lf 29139004497941) (lf 1062958370958917652) (lf 29139004497941) (lf 29139004497941)) (lf 181425459019851) (lf 1130536563082215610) (lf 1157559253780561928)) (node (node (lf 86441664369572614550798350) (lf 115454224252964) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 133604958691475) (lf 3350935) (lf 141303753916458)) (node (node (lf 11879686289) (lf 9224281871739832057924) (lf 11879686289) (lf 11879686289)) (lf 999919527894007962) (lf 3539327) (lf 1107960283042971656))) (node (node (node (lf 13624369291) (lf 891790796242845710) (lf 13624369291) (lf 13624369291)) (lf 96718788214909369626001440) (lf 16846332147) (lf 918834387998048310)) (node (node (lf 100615582834835) (lf 882787994900398102) (lf 100615582834835) (lf 100615582834835)) (lf 59929625469003) (lf 2105593) (lf 141297310679060)) (node (node (lf 3557138469) (lf 1126008766681628708) (lf 3557138469) (lf 3557138469)) (lf 1761367) (lf 3162451) (lf 1157559260491448428)) (node (lf 134153036562613) (lf 14967070935) (lf 702645113209454616) (lf 9002893888271801679880))) (node (node (node (lf 918828892453707914) (lf 1098962979258581012) (lf 918828892453707914) (lf 918828892453707914)) (lf 1728707) (lf 2023543) (lf 1135017065716875336)) (node (node (lf 972878685320454294) (lf 891797393312612378) (lf 972878685320454294) (lf 972878685320454294)) (lf 43435743043599) (lf 3490073) (lf 1157554856673509398)) (node (node (lf 163831125229611) (lf 945863679390810154) (lf 163831125229611) (lf 163831125229611)) (lf 135804653068487) (lf 3178861) (lf 693629111150739464)) (node (lf 12416639157) (lf 2105553) (lf 9297996768450533867548) (lf 9076897037348888281096))) (node (node (node (lf 26939175854093) (lf 135247849406484) (lf 26939175854093) (lf 26939175854093)) (lf 40136939708425) (lf 16712130777) (lf 1135039055949430896)) (node (node (lf 8043492070650799079562) (lf 9002902905366661087258) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 7583965261) (lf 3195179) (lf 108860308766756)) (node (node (lf 26941189349391) (lf 1107993268392067122) (lf 26941189349391) (lf 26941189349391)) (lf 16711885001) (lf 3539321) (lf 693629112224530440)) (node (lf 104466222637210) (lf 16846266603) (lf 819747499614322728) (lf 909804095509135372))))) (node (node (node (node (node (lf 1597587) (lf 1125976880844144652) (lf 1597587) (lf 1597587)) (lf 4094124077) (lf 1941613) (lf 8043618180232095678508)) (node (node (lf 82209907429036952849055752) (lf 115454224252948) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 14027399367) (lf 69827377979451) (lf 141296371138568)) (node (node (lf 85837127663781805736280076) (lf 3355787300) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 14027448465) (lf 3457327) (lf 141301337702436)) (node (node (lf 1564847) (lf 1126008766681628722) (lf 1564847) (lf 1564847)) (lf 52232909905947) (lf 3309947) (lf 7748326140072920563720))) (node (node (node (lf 110512261177481) (lf 8707754992490189996044) (lf 110512261177481) (lf 110512261177481)) (lf 4228309039) (lf 16108044462) (lf 8043618181331607306286)) (node (node (lf 5704491029) (lf 1098989367538040852) (lf 5704491029) (lf 5704491029)) (lf 129206375243915) (lf 114852675792886373586534460) (lf 1157509776025010188)) (node (node (lf 8191210140627843104918) (lf 909834881834975268) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 51132995625029) (lf 3178821) (lf 141304022384690)) (node (node (lf 168229171789875) (lf 9224480030123436720196) (lf 168229171789875) (lf 168229171789875)) (lf 8389369941) (lf 138551552360572) (lf 1098953083654062088))) (node (node (node (lf 42334217707533) (lf 82466190835732) (lf 42334217707533) (lf 42334217707533)) (lf 1548449) (lf 2007157) (lf 1135007170112225334)) (node (node (lf 118208171532435) (lf 1107967979624366102) (lf 118208171532435) (lf 118208171532435)) (lf 114912724082829) (lf 3449251) (lf 17247322132)) (node (node (lf 1491118) (lf 1062964968028782628) (lf 1491118) (lf 1491118)) (lf 47834326425623) (lf 3342675) (lf 630578717038575624)) (node (lf 12416639127) (lf 14966972575) (lf 963853891597418520) (lf 9002902895471056437256))) (node (node (node (lf 96216999387275) (lf 107756703219732) (lf 96216999387275) (lf 96216999387275)) (lf 112163609419970) (lf 69826975031351) (lf 1080980467258097748)) (node (node (lf 50029859676187) (lf 1125984577425539098) (lf 50029859676187) (lf 50029859676187)) (lf 122609439695047) (lf 3375389) (lf 141297579343898)) (node (node (lf 59926403964965) (lf 1062958370958917674) (lf 59926403964965) (lf 59926403964965)) (lf 8120901719) (lf 3457393) (lf 891787497707831304)) (node (lf 16711622837) (lf 16242262210) (lf 1080949680932519964) (lf 882782497342128140)))) (node (node (node (node (lf 303113) (lf 945832893065019404) (lf 303113) (lf 303113)) (lf 8389107765) (lf 68726792233005) (lf 9150503889449974857772)) (node (node (lf 7674638256168252850316) (lf 909834881834975252) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 13490495625) (lf 1702429936633724986) (lf 141296371384328)) (node (node (lf 846764701413228684) (lf 115454224187428) (lf 846764701413228684) (lf 846764701413228684)) (lf 50033618231379) (lf 3227955) (lf 141304022384676)) (node (node (lf 3288670225) (lf 7453376426261984362564) (lf 3288670225) (lf 3288670225)) (lf 67626072694811) (lf 3416479) (lf 74770146426888))) (node (node (node (lf 109962438246537) (lf 9224281840953506480140) (lf 109962438246537) (lf 109962438246537)) (lf 8523341871) (lf 1974385) (lf 819754096684089396)) (node (node (lf 30238650343447) (lf 1108000964973576212) (lf 30238650343447) (lf 30238650343447)) (lf 8634058123378647646346) (lf 1153060609606910140) (lf 1157536164304470028)) (node (node (lf 270365) (lf 1107993268392067108) (lf 270365) (lf 270365)) (lf 102762974726248130400632852) (lf 3244363) (lf 1157560357452955718)) (node (node (lf 64324987412517) (lf 9076743951245441122378) (lf 64324987412517) (lf 64324987412517)) (lf 8389369885) (lf 819734305474789392) (lf 891787497708077064))) (node (node (node (lf 112710479093899) (lf 84664811470868) (lf 112710479093899) (lf 112710479093899)) (lf 1450145) (lf 68727329169461) (lf 9298122885732774887482)) (node (node (lf 963870386419859607) (lf 909809593067323414) (lf 963870386419859607) (lf 963870386419859607)) (lf 130305886822541) (lf 3383707) (lf 141303082745876)) (node (node (lf 1450153) (lf 1108019656671526948) (lf 1450153) (lf 1450153)) (lf 119311441748167) (lf 3359067) (lf 7748263089678137262088)) (node (lf 16577388695) (lf 106390194915959185433296928) (lf 711654511487467548) (lf 9076707886164538376200))) (node (node (node (lf 113811198697611) (lf 134148203511828) (lf 113811198697611) (lf 113811198697611)) (lf 5839118407) (lf 136356019716310) (lf 981902374967394390)) (node (node (lf 1270064576834289691) (lf 882790193923768346) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 14966972615) (lf 3490077) (lf 1157560354500165658)) (node (node (lf 130304812884109) (lf 1108000964973576234) (lf 130304812884109) (lf 130304812884109)) (lf 103972048106303450790821912) (lf 3252619) (lf 1098953083653881864)) (node (lf 1531963) (lf 16711753897) (lf 6863008537417445982238) (lf 693631311247785996)))) (node (node (node (node (lf 565261) (lf 1107962482066341900) (lf 565261) (lf 565261)) (lf 16980091067) (lf 1135039063399416012) (lf 927836089694666796)) (node (node (lf 14161207443) (lf 1126007667169984532) (lf 14161207443) (lf 14161207443)) (lf 1486237360290627659) (lf 1135045111048913082) (lf 945844441561317384)) (node (node (lf 52228882915351) (lf 107756703334436) (lf 52228882915351) (lf 52228882915351)) (lf 120410953392339) (lf 3424565) (lf 141301337702442)) (node (node (lf 11879702673) (lf 9076689904751377694788) (lf 11879702673) (lf 11879702673)) (lf 120410684874907) (lf 3539325) (lf 945830694041714696))) (node (node (node (lf 13624254603) (lf 693632410356760590) (lf 13624254603) (lf 13624254603)) (lf 516145) (lf 1974509) (lf 1135006070600597556)) (node (node (lf 1252047979033067543) (lf 7231817313704694988822) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 51132458688581) (lf 1056895) (lf 141296773791758)) (node (node (lf 1319069) (lf 1062958370958917668) (lf 1319069) (lf 1319069)) (lf 118761551708356) (lf 3391821) (lf 1157554860700041298)) (node (node (lf 12617973941) (lf 9076861049233799479378) (lf 12617973941) (lf 12617973941)) (lf 8523604055) (lf 1080943083862753296) (lf 7453367386077380771848))) (node (node (node (lf 774704907479523466) (lf 891797393312530452) (lf 774704907479523466) (lf 774704907479523466)) (lf 1614019) (lf 1117027414004367540) (lf 1080966173606936634)) (node (node (lf 84628054252200188107210772) (lf 84665214205978) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1062963875027697804) (lf 3490065) (lf 141297310842902)) (node (node (lf 32438747504683) (lf 135247849472042) (lf 32438747504683) (lf 32438747504683)) (lf 135804116164807) (lf 3440993) (lf 5682236760618164142088)) (node (lf 8120639541) (lf 1777873) (lf 783712105525526556) (lf 9076743914961557405704))) (node (node (node (lf 927837190414786698) (lf 108856349114388) (lf 927837190414786698) (lf 927837190414786698)) (lf 117661167575234) (lf 113643749955258445950812216) (lf 1080983765792981082)) (node (node (lf 102814874558603) (lf 8707745992987516633114) (lf 102814874558603) (lf 102814874558603)) (lf 5436465225) (lf 3178789) (lf 107762944606244)) (node (node (lf 1062952877965025420) (lf 909834881834975282) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14564384921) (lf 3449251) (lf 675614713312362504)) (node (lf 67623924883483) (lf 16644636840) (lf 981871588641816606) (lf 76969169682444)))) (node (node (node (node (lf 1122313) (lf 8707745985290935238668) (lf 1122313) (lf 1122313)) (lf 16980091053) (lf 1135039063399170220) (lf 981879285223211052)) (node (node (lf 46731190542357) (lf 1098987168514752532) (lf 46731190542357) (lf 46731190542357)) (lf 120410416455883) (lf 2072701) (lf 1157560353292206088)) (node (node (lf 86441664369572614550765582) (lf 129749620244516) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8929188018558074372242) (lf 3375425) (lf 141304022384682)) (node (node (lf 11879653521) (lf 9002956971651933814852) (lf 11879653521) (lf 11879653521)) (lf 1126021967331868826) (lf 878300894926897196) (lf 1125974681820889096))) (node (node (node (lf 909811796654784651) (lf 909805195020812302) (lf 909811796654784651) (lf 909811796654784651)) (lf 1564861) (lf 16443662547) (lf 954863185017077814)) (node (node (lf 118207768879251) (lf 891795194289356822) (lf 118207768879251) (lf 118207768879251)) (lf 59928551710733) (lf 2105585) (lf 141297579147284)) (node (node (lf 1315079681447624741) (lf 945866977925742628) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 65426915254355) (lf 3195219) (lf 1157560360003092588)) (node (lf 1499191) (lf 14967070927) (lf 774702707247513624) (lf 9224254817156718952456))) (node (node (node (lf 1171471) (lf 1107970178647539732) (lf 1171471) (lf 1171471)) (lf 1613893) (lf 69827109511255) (lf 1080976069211586636)) (node (node (lf 7969822190145161576584) (lf 909811792090529818) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100948774286038799349235726) (lf 3244315) (lf 1157559254720086038)) (node (node (lf 1417261) (lf 1107993268392067114) (lf 1417261) (lf 1417261)) (lf 135804116066455) (lf 3244397) (lf 74769206771720)) (node (lf 12416639145) (lf 1153043564894748832) (lf 837755301054070812) (lf 9224470989938833129480))) (node (node (node (lf 26939175854089) (lf 137447141097492) (lf 26939175854089) (lf 26939175854089)) (lf 114912455614661) (lf 16712114361) (lf 1135043453995942008)) (node (node (lf 8043618171440365453450) (lf 9224263834251578359834) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 7583965257) (lf 3244331) (lf 141300532297764)) (node (node (lf 1360121175547961358) (lf 1126007667169984562) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 14564270233) (lf 3187075) (lf 693629112761401352)) (node (lf 137451705696443) (lf 15906726091) (lf 1080956278002286632) (lf 945832893064970252))))) (node (node (node (node (node (lf 13020315786) (lf 76969169731596) (lf 13020315786) (lf 13020315786)) (lf 8389107771) (lf 68727060930637) (lf 9297996777246626889772)) (node (node (lf 79724190736521) (lf 135247849472020) (lf 79724190736521) (lf 79724190736521)) (lf 14564270279) (lf 68727731871803) (lf 88519813136392)) (node (node (lf 85837127663781805736230924) (lf 107756703268900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 14027432137) (lf 3522863) (lf 141303082745892)) (node (node (lf 1433743) (lf 1098989367538040882) (lf 1433743) (lf 1433743)) (lf 52232909840411) (lf 3342715) (lf 9076491713382424199176))) (node (node (node (lf 110512261243017) (lf 9002902897670079692812) (lf 110512261243017) (lf 110512261243017)) (lf 4228309023) (lf 131957100495022) (lf 837765196658720814)) (node (node (lf 46732801187861) (lf 1107996566926999572) (lf 46732801187861) (lf 46732801187861)) (lf 129207314800843) (lf 139105067245805) (lf 88520081571852)) (node (node (lf 8191210140627843104910) (lf 945863679390810148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 64327135158341) (lf 3227973) (lf 1157554859760517188)) (node (node (lf 168229171806259) (lf 7748542346939895201862) (lf 168229171806259) (lf 168229171806259)) (lf 6241820701) (lf 684626316653428752) (lf 1107960283043020808))) (node (node (node (lf 42334217805837) (lf 82466727706644) (lf 42334217805837) (lf 42334217805837)) (lf 2105533) (lf 68727597867093) (lf 8043708259921224646714)) (node (node (lf 118209782145171) (lf 1125982378402283542) (lf 118209782145171) (lf 118209782145171)) (lf 130305886871749) (lf 3482023) (lf 17247387668)) (node (node (lf 1384489) (lf 1108000964973576228) (lf 1384489) (lf 1384489)) (lf 65426781003799) (lf 3391829) (lf 7231754255613330292744)) (node (lf 16577405111) (lf 778329) (lf 1080947481909264408) (lf 7748542312855034740744))) (node (node (node (lf 113809185431691) (lf 108856349065236) (lf 113809185431691) (lf 113809185431691)) (lf 116561655931074) (lf 7986667575) (lf 1117009264277127252)) (node (node (lf 50031738724379) (lf 882790193923702810) (lf 50031738724379) (lf 50031738724379)) (lf 13893198023) (lf 3391773) (lf 1157536165243994138)) (node (node (lf 59926403964941) (lf 1126008766681628714) (lf 59926403964941) (lf 59926403964941)) (lf 8120901717) (lf 3482023) (lf 909801896485748744)) (node (lf 12416524441) (lf 974919) (lf 1116978477951549468) (lf 1107962482066096140)))) (node (node (node (node (lf 565257) (lf 1125976880844193804) (lf 565257) (lf 565257)) (lf 4094009373) (lf 1639378441600868396) (lf 918828890439909420)) (node (node (lf 7674638256168252850312) (lf 945863679390810132) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 14027399305) (lf 139105067229403) (lf 1157532865501102088)) (node (node (lf 103364831715468) (lf 129749620178980) (lf 103364831715468) (lf 103364831715468)) (lf 185823237144659) (lf 3277107) (lf 10804936746)) (node (node (lf 7583703081) (lf 7748524331441874059332) (lf 7583703081) (lf 7583703081)) (lf 67626072629275) (lf 3441021) (lf 882780298319003656))) (node (node (node (lf 109962438312073) (lf 8707809035685718540300) (lf 109962438312073) (lf 109962438312073)) (lf 12819292335) (lf 1657395039200706608) (lf 9297996781644673400884)) (node (node (lf 47830836387863) (lf 1126015363751493652) (lf 47830836387863) (lf 47830836387863)) (lf 8634058124478159274122) (lf 1153060609204256956) (lf 1157540562351046668)) (node (node (lf 270361) (lf 1126007667169984548) (lf 270361) (lf 270361)) (lf 102762974726248130400518164) (lf 3260747) (lf 1157540566511796298)) (node (node (lf 64324987412501) (lf 9224317903835385970762) (lf 64324987412501) (lf 64324987412501)) (lf 6376087639) (lf 8043618164838932889616) (lf 909801896485994504))) (node (node (node (lf 112710479126669) (lf 84665214124052) (lf 112710479126669) (lf 112710479126669)) (lf 2105521) (lf 1675407238955171892) (lf 963872583295090746)) (node (node (lf 963870386419851410) (lf 891795194289471510) (lf 963870386419851410) (lf 963870386419851410)) (lf 1062963875027697860) (lf 3375377) (lf 141303619682324)) (node (node (lf 12416524425) (lf 1126035154961088548) (lf 12416524425) (lf 12416524425)) (lf 135804250415303) (lf 3318163) (lf 8707493781512778776584)) (node (lf 1107989974287310998) (lf 1827025) (lf 6862963500321660567580) (lf 9224281838754483224584))) (node (node (node (lf 113811198828687) (lf 135247849357332) (lf 113811198828687) (lf 113811198828687)) (lf 1468220762757857351) (lf 136356019716278) (lf 1080981566769725526)) (node (node (lf 87421711769747) (lf 891797393312727066) (lf 87421711769747) (lf 87421711769747)) (lf 13893165199) (lf 3359007) (lf 1157562553523453978)) (node (node (lf 103365905588364) (lf 1126015363751493674) (lf 103365905588364) (lf 103365905588364)) (lf 14564384981) (lf 3375481) (lf 1107960283042840584)) (node (lf 32439015923739) (lf 16644964552) (lf 819742002056183838) (lf 693631311784656908)))) (node (node (node (node (lf 303125) (lf 1125976880844259340) (lf 303125) (lf 303125)) (lf 12685058221) (lf 1135039063399415980) (lf 954857687458938924)) (node (node (lf 14161240211) (lf 909835981346619412) (lf 14161240211) (lf 14161240211)) (lf 181424653697099) (lf 1135045111048782010) (lf 1157540562082611208)) (node (node (lf 52228882915343) (lf 108856349179940) (lf 52228882915343) (lf 52228882915343)) (lf 118211795902611) (lf 3359031) (lf 141303082745898)) (node (node (lf 16174686383) (lf 9224263857341322543172) (lf 16174686383) (lf 16174686383)) (lf 138003407790235) (lf 3359103) (lf 1062924286098178056))) (node (node (node (lf 10403045515) (lf 78068144439310) (lf 10403045515) (lf 10403045515)) (lf 499761) (lf 1974481) (lf 837769594705231926)) (node (node (lf 1252047979033116695) (lf 82466190950422) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 59928551710789) (lf 1056893) (lf 141296773922830)) (node (node (lf 1319065) (lf 1098987168514752548) (lf 1319065) (lf 1319065)) (lf 134154915848402) (lf 3457357) (lf 1157560358258262098)) (node (node (lf 134153036562613) (lf 9224435001823744327762) (lf 134153036562613) (lf 134153036562613)) (lf 6376054815) (lf 1116971880881782800) (lf 7748515291257270468616))) (node (node (node (lf 918820095555379338) (lf 909811792090447892) (lf 918820095555379338) (lf 918820095555379338)) (lf 1630403) (lf 1135041812513849524) (lf 1135009369135480890)) (node (node (lf 84628054252200188107210760) (lf 84665751076890) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1062963875027648652) (lf 3211543) (lf 1157533965952270358)) (node (node (lf 163830319906859) (lf 891820483057057834) (lf 163830319906859) (lf 163830319906859)) (lf 118211661586583) (lf 3514795) (lf 639585916293333000)) (node (lf 8120639529) (lf 2105561) (lf 810733703289798684) (lf 9224317867551502254088))) (node (node (node (lf 927837191354310794) (lf 111055640805396) (lf 927837191354310794) (lf 927837191354310794)) (lf 117661570228418) (lf 13872528070710125068344) (lf 1135026961321525338)) (node (node (lf 120407194820755) (lf 9076680874462378754074) (lf 120407194820755) (lf 120407194820755)) (lf 7583965263) (lf 3260709) (lf 141300398063652)) (node (node (lf 1062952877965025420) (lf 945863679390810162) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14564368585) (lf 3473785) (lf 7231799291609604079624)) (node (lf 138001394393243) (lf 136355549610152) (lf 1080950780444147742) (lf 882782497342259212)))) (node (node (node (node (lf 22541666230281) (lf 9076680866765797359628) (lf 22541666230281) (lf 22541666230281)) (lf 16980091037) (lf 16174932143) (lf 1080958477025542188)) (node (node (lf 3556974613) (lf 1107994367903711252) (lf 3556974613) (lf 3556974613)) (lf 129206509478091) (lf 68727732084845) (lf 1157562552315494408)) (node (node (lf 87421577519247) (lf 135247849472036) (lf 87421577519247) (lf 87421577519247)) (lf 8929206032956583854226) (lf 3408193) (lf 141303082745906)) (node (node (lf 16174686377) (lf 9224317900536851087428) (lf 16174686377) (lf 16174686377)) (lf 1126021967331803290) (lf 107214598553654) (lf 74770146476040))) (node (node (node (lf 1155085) (lf 9002902898769591320590) (lf 1155085) (lf 1155085)) (lf 1564833) (lf 16846348531) (lf 963870384271835190)) (node (node (lf 118208171548823) (lf 909809593067274262) (lf 118208171548823) (lf 118208171548823)) (lf 44535388872717) (lf 3285391) (lf 10804822036)) (node (node (lf 12282355881) (lf 1062960569982205988) (lf 12282355881) (lf 12282355881)) (lf 52232641470535) (lf 3227987) (lf 1157562559026380908)) (node (lf 65425170161715) (lf 14967070879) (lf 819738703521300504) (lf 7453376393276635529224))) (node (node (node (lf 25840603766799) (lf 1125984577425457172) (lf 25840603766799) (lf 25840603766799)) (lf 5167980613) (lf 8121147479) (lf 1135019264740130892)) (node (node (lf 972878685320454280) (lf 945840589646364698) (lf 972878685320454280) (lf 972878685320454280)) (lf 114912858300615) (lf 3277083) (lf 1157560354231730198)) (node (node (lf 26941055131685) (lf 1126007667169984554) (lf 26941055131685) (lf 26941055131685)) (lf 9076798002144061571270) (lf 3285391) (lf 74769609424904)) (node (lf 12416639129) (lf 1990891) (lf 954848891365916700) (lf 639588115316588556))) (node (node (node (lf 44531361882121) (lf 107756703334420) (lf 44531361882121) (lf 44531361882121)) (lf 119310502125765) (lf 9445854497302812229816) (lf 1157502079175065608)) (node (node (lf 1286173) (lf 7748542322750639390746) (lf 1286173) (lf 1286173)) (lf 7583965201) (lf 3260715) (lf 111061479538724)) (node (node (lf 11879702671) (lf 945864778902454322) (lf 11879702671) (lf 11879702671)) (lf 16711884953) (lf 3219847) (lf 7231817306008113594376)) (node (lf 1126004373065261210) (lf 2056427) (lf 1134999473530830888) (lf 1062926485121433612))))) (node (node (node (node (node (lf 106505) (lf 882782497342308364) (lf 106505) (lf 106505)) (lf 4094074925) (lf 68727060930605) (lf 837764097147093036)) (node (node (lf 97316510998665) (lf 137447141163028) (lf 97316510998665) (lf 97316510998665)) (lf 13490512009) (lf 69827243499579) (lf 141296371269640)) (node (node (lf 103914386186381) (lf 108856349114404) (lf 103914386186381) (lf 103914386186381)) (lf 14027432081) (lf 3162419) (lf 141303753916452)) (node (node (lf 3288719405) (lf 1108000964973576242) (lf 3288719405) (lf 3288719405)) (lf 67626072694859) (lf 3375485) (lf 9224065665972369047560))) (node (node (node (lf 92369178460297) (lf 9224263826554996965388) (lf 92369178460297) (lf 92369178460297)) (lf 8523341879) (lf 16107815086) (lf 981880384734838830)) (node (node (lf 5704687637) (lf 1126010965704917012) (lf 5704687637) (lf 5704687637)) (lf 8043708269824413548682) (lf 139105067245757) (lf 141296639705100)) (node (node (lf 8191210140627843072142) (lf 1062957271447273508) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 46734814781461) (lf 3211591) (lf 1157540566243360838)) (node (node (lf 1482805) (lf 8707773038774536716358) (lf 1482805) (lf 1482805)) (lf 8389369933) (lf 702640715162943504) (lf 1125974681820938248))) (node (node (node (lf 112709673787531) (lf 882787994900283412) (lf 112709673787531) (lf 112709673787531)) (lf 1515681) (lf 68727597867061) (lf 927843786276061242)) (node (node (lf 963857191877664914) (lf 882787994900447254) (lf 963857191877664914) (lf 963857191877664914)) (lf 112713566560397) (lf 3514795) (lf 107762944606228)) (node (node (lf 1333096279248805896) (lf 1126015363751493668) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 65427317907479) (lf 3424597) (lf 7305541231908302716936)) (node (lf 12819292311) (lf 761937) (lf 1116976278928293912) (lf 8707773004689676255240))) (node (node (node (lf 113811198713999) (lf 111055640756244) (lf 113811198713999) (lf 113811198713999)) (lf 116561924366530) (lf 136905775308983) (lf 1135023662786642004)) (node (node (lf 50031738740763) (lf 891797393312661530) (lf 50031738740763) (lf 50031738740763)) (lf 113813078204559) (lf 3440925) (lf 1157540563290570778)) (node (node (lf 59926403915789) (lf 945866977925742634) (lf 59926403915789) (lf 59926403915789)) (lf 8120901705) (lf 3506545) (lf 945830694041583624)) (node (lf 16711622825) (lf 24025940038) (lf 1134992876461064220) (lf 1125976880844013580)))) (node (node (node (node (lf 172045) (lf 891789696731332620) (lf 172045) (lf 172045)) (lf 8389107757) (lf 1639371844329504812) (lf 8855364991469339918380)) (node (node (lf 7674638256168252833928) (lf 1062957271447273492) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7969930299079227113608) (lf 138004481663163) (lf 1157533965012746248)) (node (node (lf 1302559) (lf 135247849406500) (lf 1302559) (lf 1302559)) (lf 185823505580115) (lf 3309875) (lf 17247387690)) (node (node (lf 7583703057) (lf 8707755023276515573828) (lf 7583703057) (lf 7583703057)) (lf 104576584825608357357895706) (lf 3473789) (lf 891787497707962376))) (node (node (node (lf 9597722763) (lf 78067741655054) (lf 9597722763) (lf 9597722763)) (lf 12819292319) (lf 1657395039200477232) (lf 918833288486420532)) (node (node (lf 47832447000599) (lf 1108015258624950292) (lf 47832447000599) (lf 47832447000599)) (lf 1679437) (lf 14093889002893308837950) (lf 1157554856002420748)) (node (node (lf 270353) (lf 909835981346619428) (lf 270353) (lf 270353)) (lf 119311307530437) (lf 3293515) (lf 1157554860163170378)) (node (node (lf 64324987297813) (lf 9076861044835752968266) (lf 64324987297813) (lf 64324987297813)) (lf 6376087631) (lf 837748703984304144) (lf 1098953083654127624))) (node (node (node (lf 112711552868493) (lf 84665750994964) (lf 112711552868493) (lf 112711552868493)) (lf 2105505) (lf 1135043461982863572) (lf 9150566947541339553850)) (node (node (lf 1253401) (lf 9002902903167637831702) (lf 1253401) (lf 1253401)) (lf 936861435992506508) (lf 3408145) (lf 1157509776696098838)) (node (node (lf 1515689) (lf 107756703334442) (lf 1515689) (lf 1515689)) (lf 119311441649815) (lf 3375457) (lf 9076428662987640897544)) (node (lf 3825655861) (lf 2105567) (lf 9297933718055750565916) (lf 8707809033486695284744))) (node (node (node (lf 783713206245908618) (lf 137447141048340) (lf 783713206245908618) (lf 783713206245908618)) (lf 118211393167559) (lf 136356019486902) (lf 1117010363788755030)) (node (node (lf 102814874558611) (lf 7305793443383040573466) (lf 102814874558611) (lf 102814874558611)) (lf 8191291231262545068174) (lf 3408159) (lf 17247322148)) (node (node (lf 129754989985965) (lf 1126035154961088554) (lf 129754989985965) (lf 129754989985965)) (lf 14564384969) (lf 3408249) (lf 1125974681820758024)) (node (lf 67623924949035) (lf 16644964520) (lf 9150422816960100646942) (lf 9224065668171392303116)))) (node (node (node (node (lf 565269) (lf 7305793435686459179020) (lf 565269) (lf 565269)) (lf 16980091061) (lf 1080994218401956012) (lf 963864886713696300)) (node (node (lf 115459056910483) (lf 945864778902454292) (lf 115459056910483) (lf 115459056910483)) (lf 181425459003467) (lf 1135045110511911098) (lf 1157554855733985288)) (node (node (lf 86441664369572614550798358) (lf 111055640870948) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 120410819158163) (lf 3522871) (lf 141303619682346)) (node (node (lf 11879686313) (lf 7748542345840383574084) (lf 11879686313) (lf 11879686313)) (lf 1126021967331868874) (lf 3383707) (lf 1098953083654012936))) (node (node (node (lf 13624270987) (lf 882783596853886990) (lf 13624270987) (lf 13624270987)) (lf 466993) (lf 16577896691) (lf 900819989488533558)) (node (node (lf 87421443301523) (lf 82466727821334) (lf 87421443301523) (lf 87421443301523)) (lf 42336231399437) (lf 2105597) (lf 1157554856136638478)) (node (node (lf 1319057) (lf 1107994367903711268) (lf 1319057) (lf 1319057)) (lf 134154915848388) (lf 3359055) (lf 1157562557281550418)) (node (lf 134153036562613) (lf 8523604047) (lf 1134986279391297552) (lf 8707745983091911983112))) (node (node (node (lf 918828891648401546) (lf 1062934181702746132) (lf 918828891648401546) (lf 918828891648401546)) (lf 1663171) (lf 1135043461982617780) (lf 1080973870188331080)) (node (node (lf 84628054252200188107194376) (lf 882790193923653658) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1695823) (lf 3408153) (lf 1157540563022135318)) (node (node (lf 163831125213227) (lf 909834881834975274) (lf 163831125213227) (lf 163831125213227)) (lf 135804116164759) (lf 3424615) (lf 675614712372822024)) (node (lf 8120639513) (lf 1777825) (lf 819740902544556060) (lf 9003074032256896827400))) (node (node (node (lf 9346855575561) (lf 115454224187412) (lf 9346855575561) (lf 9346855575561)) (lf 1646665) (lf 16712130805) (lf 1117024657439916144)) (node (node (lf 6862900449933387776138) (lf 9224254827052323602458) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 5436465169) (lf 3424553) (lf 108862456250404)) (node (node (lf 1433647) (lf 1062957271447273522) (lf 1433647) (lf 1433647)) (lf 14564368537) (lf 3506553) (lf 693629111821877256)) (node (lf 138001528610971) (lf 1941739) (lf 1134993975972691998) (lf 891789696731217932)))) (node (node (node (node (lf 40133852274697) (lf 9224254819355742208012) (lf 40133852274697) (lf 40133852274697)) (lf 4228341815) (lf 15772278959) (lf 1116987274044571692)) (node (node (lf 5704458261) (lf 1126008766681628692) (lf 5704458261) (lf 5704458261)) (lf 113813212455051) (lf 114852675792889672658419772) (lf 141296639574028)) (node (node (lf 105014032031887) (lf 137447141163044) (lf 105014032031887) (lf 105014032031887)) (lf 8929206034056095482002) (lf 3506497) (lf 141303619682354)) (node (node (lf 1378133375436881971) (lf 9076861041537218084932) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1126020317460381850) (lf 918844288233209928) (lf 909801896485928968))) (node (node (node (lf 24740957921293) (lf 8707809036785230168078) (lf 24740957921293) (lf 24740957921293)) (lf 2105535) (lf 16577880275) (lf 1080963974583681078)) (node (node (lf 118209782161559) (lf 945838390623109142) (lf 118209782161559) (lf 118209782161559)) (lf 100344237589254090412032012) (lf 3350935) (lf 17247272980)) (node (node (lf 1425576) (lf 1107996566926999588) (lf 1425576) (lf 1425576)) (lf 65427317907539) (lf 3277139) (lf 1157562559563251828)) (node (lf 65424633258007) (lf 14967038159) (lf 8043618169236979400728) (lf 7748524298456525225992))) (node (node (node (lf 43432789811215) (lf 2818867220) (lf 43432789811215) (lf 43432789811215)) (lf 1459212463857270853) (lf 66528440148023) (lf 1080977168723214414)) (node (node (lf 1269787) (lf 1062934181702828058) (lf 1269787) (lf 1269787)) (lf 14027448523) (lf 3293467) (lf 141297579229210)) (node (node (lf 33538124898341) (lf 909835981346619434) (lf 33538124898341) (lf 33538124898341)) (lf 8191327264458147414166) (lf 3408241) (lf 74770146295816)) (node (lf 16711622839) (lf 1925315) (lf 963856090620674076) (lf 76968230027276))) (node (node (node (lf 82209907429036952849072140) (lf 108856349179924) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 13490512069) (lf 2056315) (lf 1157503178686709768)) (node (node (lf 15944730714125) (lf 8707809043382299934746) (lf 15944730714125) (lf 15944730714125)) (lf 14027448525) (lf 3309867) (lf 141300800765988)) (node (node (lf 1450159) (lf 1062958370958917682) (lf 1450159) (lf 1450159)) (lf 1794139) (lf 3244411) (lf 7305604282303086018568)) (node (lf 137451571470490) (lf 1925323) (lf 819749698637578284) (lf 1098955282677268492))))))
set_option maxRecDepth 524288 in
private def p16642 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c94227843b0e660c9c36540c98192096c25d863f00a218e417c84b70c8610141d384b90c8212c41248245028e00f416085330a6a1304262855f0b1e10c411a84a30886111c0dc862a828f014431c814700360f64127824d011e133c2d540c9828e006c1ea83d9051e12ec31f84b70c86014431c8405046e093c12486cb01ba0ccc2de80d10db2024c1aa80c885f70244002405180a208dc17d87390746051c11b84b9096e0f541e7844f086e10ec39d8733001a1c9413f872906ba0d0431e43a3846e014417d8739028e006c2ce83d907aa093c124826114320b3436580dd066616f421d80d107c61b6414e85d885f712e432084b70c860f5422184450c76098419b411580660012028c147003608dc25d863f096e190c1ec83d5080e18d42ff89fb0b560bec16a803d00a2175c1d1863b09ee28e408a44f7828e006c25c864107aa093c12483690bf1045625b864304220eac25d863f05fa063c09784b90c8212c41278114874712dc3218211075612ec31f82fd031e04bc25c86410962093c2228365022b11d42b785710982130c27284d10aa6040c03f83cb01be045402d80f30bd90bee25d863f096e190c20385ff0c6a051c00d84b90c8212c41ea824f0492091412d82610c7611141b283a308ea15bc2608545065a03742de809b05f5133e25d863f096e190c20282370d5e010451285d6885b00e40024147846e12e432084bb0c7e12dc321859d07b20f540a38407080a17fc31c863509ee28d416682d5006600f402780510b56175c097818f0756084421684cf09821394081810514660ccc1b1863d062a001231ac4b90c820f54127824903ae28f42fcc0dd0b7913de25c86410c760d9425b8643088a12ec31f8147080a18e420385ff046e12c4126824508ea15c426184d109ee27ec2d5818f085a05d227bc4b90c8218ec1b284b70c86111425884750ae2130c26884bb0c7e051c2028639080e17fc11b83d9146e10b414582d4885b00f402785ab025e18d20a3c2370972190425d863f096e190c2588697146e10b42b084c30ae228f40a3863b088a0d9423a41478972190411b8697147a12ec31f8a37085a158426184f714760da42de8025028e17e251ec1d503ae17e401285bc947708dc34b828b097618fc51b842d0ac2130c2b884b90c8212c41ea84751473110c19b442d897618fc258842c946f06340c785f9004616aa51ac237097618fc25b864304c218e4202828b0d2d28ce06f82370972190425d863f096e190c25883d907aa093c12283370212110c2eb8475145a03fc2b88407080a130c2ff863909a20b5402785ab0c6f063c31ac2fd010508de1fb84b90c8212ec25b83d5082618d411b836506ce18ec31b826106651cb61c6872c9463063c17e8430945f082c25142378c6a12ec25b83f7082610541278245145e08dc17dc5d700a2043211bc4030972190425d863f096e190c25883d5049e09241d58211094628b42c4823703aa075c26085f90b7a157c06e8431004a0bec31b4a2f8972190425b864307aa110c22283350c7528b610883ab08ea128c515c56f0b1616224fdc3d9049e0934027808e8e3f12e425d83ee8c6b12ec25b83f7082a12e432086430b3a0924122823f14560f8c22089fb0c56111c38f8634945710ec1f1463583f618d2514c0e50e7f1214376471f8e7e1c5c0f7871e93c7278c2b74a278e2a1abc0b08704944b093c122810c94470ff424b4a2183de273250fc4bb096e0fdc20945d986aa09d22e7c0950b9b00d40024205870e0c3a101c5cd040a080c2e745cd8b9a083c2ec4a19860a28624e4c3cf139127d6180800513ea094c14740f3847e0f3c09240ef81e603bc0024a1d8266042250dc43907c52866130828e942f00c40024a1586ea0cd2509c25306020eec50483db05360dd413343d1879e0f441284a11887a0732507c261059d279621e89e48d7f1afc35e825094130c0450483da941b094c1324a0b886e11b2504c27d05dd272617783ff0845014e01880528b2b10f4235446383de0692113c22708c513564e484d48a370e3425e4463839e118c11c84af0a36165c2ca457d8afa1352503c94707122502502c30f140703ac29e84db8ad6136a500c1f1129d1c261fc84188d4b1a9c3528250832f065c10a816c8a271c24385825089cf04d406d83d504a106c608281b109ce15cc28949ff90da27f621e83e293f708540da49f987f20f8a28fc4c70a3d27de12989e48e1b1c3c386825093eb095400249f38622276e4ed84d48d87157427e46c18d821b0c12849f1852a27064e0815681b704d406d49ef84a600124f6c30f13d70a5c4f4c52b0a79160e2a6858293cf094c1f149e587fa0f8a257c4b3095d278e2c584e4897b03ac26e84bd0a5a0a624f0c53d0aff15ac2bf427584aa09d22acc57b0ab114061e7824f047e03d41cd8093024512fe25f850093bf0a644e0815893bb0d5406649db8afa14ea295c56b0a55276612b82c704cd275e25d84b7049a091401982c7082605bc02c49d5888e11144e9c1a313a3272c18745418a9a150229fc55d0a7d273e13f83ec939b0c440d289cb8a82153428749c98afa14224e3c0a10d9913ce2bd84f2938b06ac0d149c38aba14324e0c4ff137f153429749bd856a0a5a291c57b0a4526ee017808500e526e601780048a4f15f429344fb8ad613ea4dbc355063d) (q (ReplayFast.packedGroup 6 0x8fc23f84851469062e03c80a909760f541278249044a082c25d823f079e01e4054824f024617d425b83d5015a02ac336805103160a6c331831307360d8420084690925062e25d820b03a6062c331829b81361aea105c4bb047e0f3c03c80a9049e048c2fa824502260384329829b0cc60af42e2809b041611fc0fe42bd80f202a4320429b897608fc1e780790152093c09185f501c2194c0e983d5049208ce0c5822581b217120c5c4bb047e0f3c03c80a9049e048c2fa85a107aa02b4055866d00a20c4c0c58360843f28ac239420b896e12ec33c8211075604ac05b84b90cee12c41ec824f049a11141b284a10b1216342c884c10986131c26b85510a8e13ac1e5832d0c760af4267829b0cbe0bdc17985b30cae023c1d38021003617ec2e281d501ad074e122823f080207f20c5c46907c501e625b84bb0cf208441d584b90cee12c4124824500f213042c4818b080618e42518631088606e20c5c0b7097609341248245047e05d430e818b03a61a940b186a883a7062c25d80b7048a09340ba861d02ca059c377418b897601e42608589096e19e410883ab097219dc2588639094618c422184c4828f1364263857708e902f620183d9049a091401c817305a616ac160407b806a0bea03cc4bb00f2145c31840798a3a13bc26b84b7097619e4108812b016e12e433b84b107b2093c12681d3018617140a383c506c60d9c33686570c8202f405f85f500a2089411c811b00b6022c2d9807b09760f541248233031601e42fd811b004a17d405e80da80f712ec25c8677028e0d9c32b83630cda0f1426b80c30b8a074c28e84ef096e19e4108812b016e12c435080bd017e17d402882250472046c0c5807b0bf6009433e4147897612e433b81d3096e19e4223856f022f12c423a40c383a604ac1b4809901a502de25b84bb0cf212e433b803d016e1714096836903ae145c318821f028e087c25d80c30bea02dc2e2812d0b42093c122810901be00c4077820b000a194c2c380f10442132c33984ed0762045a105c4b7097619e425c86770a2e18c4223820b0b4212c401880ef000a194c078867307421214250421f896e12ec33c84b90cee145c3188447018617d405b85c503ae0da401e85a10962092411f80a9015a02ac3368051039a116423484730ade130427286350bc6175c0188005012a114410f4635825a0eac04c863a8baf093c12281088b3b038c39f4579825a18d22b6c3530399145e12482450365145625c8a0a89c712e425b83310876113a1dac091142d030e0e084bb0b42092411f80c3076a07340608004876b070425d85a1000a12ec11f83cf049e030c0e5812301be116425c8677016e17140eb8369025a00f425b8679096203b404a85e3043e0eac10884430206278c23940c3897602dc2e284b9018611b421b843f043f12dc25d8679097219dc1ea8249048a06dc19a83b4818701440e084bb0b42030c00241478bc60eac04c863b0746034a061c4b9097619dc1ea83cf049e08fc0a3845f0cda030c1b0809502450706127802f0bad051e25d80b70b8a0f541e781470122025436e836109c5051e1e7824f047e051c09140ed849e09140768108828f02a425c84bb0cee02dc2e281d706d212dc33c84b1049e091411f81470212110c2f18473075608442b6856f0996130428a85890382128410f8a36828f12dc25d8679097219dc1ea824f049209140498091036e0cd408486310cc6051c22386cc89c702bc33644c5849209140dc43b58cc6167431840bb89760f644e48426816f19041da80a9097612dc33c84b90cee12c405b865b017602e404980910bea178c336805108de0d8c22f81d1044a1bac39a872101c603844ea84730af207042648516876b1904054803d097616841278245047e001401780310066131407985e30bea28845198051017e19b41da8a2f096e12ec33c8211075604ac2588245047e040c27184eb0996131c2768591022e12841108a3788fe28d60fe8652946712dc25d867904220eac09584b1079e0894519810309c613ac26584c709da164408b84a1076211fc1ce8672946712ec122823f145f03840fc8652944312ec25b8679097219dc124824513f7110c4e3c447036e18c232dc24f048a19040488108898b093c12284c48c83093c12483d501b118fe01b80048c7b12ec0c284228c7708440824639888e28ba2a7c54f0b2e13b231ac0d707460412317c30d13960682315c6d90e3a092411f81cd0e7606fc02845d7806203ca2d5c4bb096e16ac2eb86788c1b0e1c51045ff8b8e117c2e145f986be11aa2f6c4b9096e19ec22f86708baf102431045d5897612dc126824502da106a2d5c4bb0b5516f60eb8a2c8b571014205861c8a8b12ec25c83d907aa0a3c1f642c1943e12ec32d84b70cba151420382c10c19167622389c68b1f072c2374545943e1c1400a86ca8a6b0a2c13144f7897612e40a883ee899f287c25d865b096e1974122824d02ea1834203870504921b2c38e81b3035218ba22bc4b9096e0f54228845708760cca0d8c12b036113160188108874f0f64127824d0046023a1d1c4e50b16135a1aec36914590b06126824502dd08de25d84b907de00941f64235812a00120a3c0a101361752028c051019312ec25c83ec80a308dc25c8641097618fc25b86430b3a014431c8405019218ec222873904ce) (ReplayFast.packedGroup 6 0x12e425b83cf0872124c200844f073201ae18b800480d301a425b8439092901a6122824f02160f64126806900ca1944035808b01e616bc2f880e30d4600fc0b6822280d701943288245049e042c034803b07aa0f3c124823f00f21bb405e86e5070e1b9c03580d902461b3c2e085f1015602b4028856d0c9902f612a84b9096e0f6417382a7055a0f741fd8271089e098416a407980b612dc32a821107561944221826900e212c41e7824f047e038c2f8812300d601e439b84a107120e0c2c3873109960b9c29b864705ea0b6a03cc38b0d5a03fc364406b84aa024c21d89b680cb039403281f103e61c3a034c4b70bce17842ed848501ca019638d81ed0e4500ee221824f049a091405e810b007600dc03281730466091411f81f9006e054c03c805b096e01a403580d701c2179c2e585e10bb6121407386ec80f312dc03c4153896e0f3c1ce839907f2110424940e1848a08fc0fc8403096e054c03c80e082a704ac25b84b10caa19442f883ab0422128c1d8822901c6164c08c84c909e1038607080e58dc21bb40f786e280cb00ec01b805b048a093c05e810b0886095425d84b9096e0f641e7823f04060f74227829b0806106c1fc82cf141e0e740fe84e304e209cc032806900d6035c072822303121aac35486a30d5a054c1c48650831312e425b84b107aa093c124818901ba00fc2da85b70b6216941b385bc844712dc31085e90c3616743034189825601c40c484b9096e12c41ea824f0492006c01480d9017e014414f82fd007e0204310861f09a6084428f8222853f12e425b84b10b6a16dc2d881d106ce28b214dc03704aa0f64127824d05a60b0408185ab011e019439786af04e20adc1408724840700dc122824f02160f640e982d30206019408b41d3897612dc20a403b848a093c05e810b07b2093404581d30076040c14f82a3022d040e25d84b70582106c2d5810281cb01c425b84b10bce169c2e8820305fa063c20380e50b1213042af843081cb12dc2f384b1079e128c24f83a108fe0e742f040e181ca03842f9423384aa09c413f823284cb07c44e6423387b20b3c12682450baa05d20e9c0bd097612dc1268245007605cc1fd8413053e045a06bc0d70ba5062e0f98156822f12ec21040d7896e18a43138a290c4902f61ec824f049a091405e80350116043406b82c1143e040e12682450d5e05cc02185a7008a16a2021c0410086174206bc03907b212ec25c80d7141e0fb206bc3d9059e02de12a827f04c901c625d824f048a02dc038810d0bc501e61fc849680e302dc25d83d9049e09341248245047e01e405480d7011e139c2d985c500e20b04020867d01a21a7a03ec41b0b561aba038c4b9097619dc1228249096e19e403e89c707b202dc03882d3080612e425d8677049a08fc122824900f202a406b84e70b8a075c1b484b70cf212c4516407d87b202dc03882cf05a6100c25c84bb0cee093411f8245049201e405480d709ce17140eb8369049e023c2d984b70cf208441d5812b09620f541e7844309c6128c2c484c10aa215bc239845906c219b41a283470d5a1a5403e83ca81af01c403c80a9096e12ec33c8211075602dc2d084b90cee12c41ec83d5079e006c0c58663057a17141b481d701ae110c08184cf141e0b4c16784030662128c2c484c10ade11cc22c83610cda0d141a482730e4d040e09584b7097619e41d582110036062c33181d3022e040c05b824d048a011430e8175016e0abc2ea40d7896e12ec33c83ab0422006c0c5866303a60af42e284b90cee0da40eb823301ad045e25b84bb0cf20eac108801b0316198c0e982bd0b8a12e433b836903ae035c08b8443046702642628630822f1394260856f09760af42e284b90cee0da40eb8116844b1b9415d86a281af04ac06b41d380e201e405484bb07aa0f3c1278249047e037c09185f501c2038c3298673073a123c119418b80e201e405484b7097619e410883ab097219dc25883d5079e093c124823f088a0d940c580df024617d40718673073a0e6423f83090942163426185470656026c112418b897212ec33b84b70cf201e4054821107560f541278249053501c603c80a9096e12ec33c8211075612e433b83d5049e09240c580df00e2006c0e98663053708941b2812b03ae026c06bc0d7074604020e9c071031612ec0e98673007201e414d8393072a02a425d85a107aa0f3c1278249047e140406c83330bea171405580ad00a219b40e6835f08d20f8c14082a104c501c60c584bb03a619cc1ca803900f202a405b85a107b2093c1268249048a08fc04784e70b66171417985010bea02ac05680510cda073423483e307f60a9415081730cbe01c416085ab05ef017c35b420b87aa0f3c138835e83a7062c01c8079015212ec2d083d5079e093c11f81d3075e0ec41d6865f0bea19b409382e7046a0d7a0e9c4b7097619e40e98653090a082a0e9c1d304710bce0c58039053712ec2d080048473091411f81fa8447074411182388417062c06f8291096e12ec33c8211075612e433b84b1049209141c7854b0996161c4fd84a083a70dfc03c80a9096e12ec1ea83cf049e092411f8401092210f422081cd06c2014433680af0449062e03c80a9097612dc1e7824f049208fc09185f5031619cc07182bd0b8a02ac02881d30dda1004508849083a712dc25d8679048a))) (q (q (ReplayFast.packedGroup 6 0x10625b8a25003e179a01fc43d0925007e00e803b096e0f541248245066e199c00f80a50099007e25b803b07aa007419b8667097219ec124824500921b3200ec02100b612dc03884bb097212c412783d907aa09341248245009e010c0178035006e042c2f3812b007e023c2db818f05fa012c2018a310ace15542698081008a010432e801d01ba172400f809b0cb22864333404b87b20934122817305a6040a01fc28b07d900760108043005e1a7c01d86cd096e00d4122824f0216179c02784b90cf60f641ea824d0492023c06e86830b6e172400e801f008200fc2fe86590cba188450c81970105010e25b85a3000a017c01d84b7097219ec12783d50492091406486cd051603742e480430095017e25b824f07aa092412280c9051603742e480430cce026c2f3807d0219010e01d83d5066a0c6418a809300f2010a027c4bb0972273a010c02101920a1c13f803b096e093c1ea8249048a06e406e80ad066e18cc2e486cd0142199a025c667009311240264021807612dc12783d907aa09341248245004202342db804901ba04342e485e7009e1a7c34180770d65012625b85a3049e0f3c11f8049013217da024c4b70092179c1ec824d049e008404685b707aa0f3c12480dd0b92012c03486b300ba017c314866105de107c4eb404b896e093c12483d501ba172401d83d9051e0cdc32c8667003e026c3414049896e168c02580af0bee012400240af896e168c12783cf047e026609383b50249012e25b80990cb20f64126824f004202342db803b096e168c12783d5079e092412280dd021217241da809501e2007c19a835f0cea1a54333830b0ce1012625b83d9049a093c010808d0b6e01c425d83cf0066012402582ef0c42106c32e866108120bda04cc02107aa0f6403e84b7049a093c04685b70b460f3c1248245047e037434181090b9200741da85fd024e1ae405d85f7015604f4321407d807612dc2d1824f07aa092412280dd021217240188005012a28540db8667014218ca034c03b096e092412285e7009f0264026c1b90c65008625b84b90cf6032403480c9015e0a2c01084b7009e158c2b28575097219ec258804d0bfa00942e48369015a11d2027c071096210ba026c1450e3d008600d803b096e12e433d8071049e0f641ea824d07920f1c17e82f90b6e197404580230042013c026803d0bfa172431085e703aa08342bc809b00f902be03884b7031a063c2fe80230b6d02b601d84b7097219ec1ea8249048a06e419b80838c661124333407f8e721c140d786ca80fb0cdc333406b858e015a022c18f05fa01fa01dc443096e12e433d84bb0962093c122803b019201ac08685e700fa17240eb836908ea15c42b984d10ac201141d383ee808b04ac00d8071096e12c412682450b6e063c17e8a31008a020a03ec237007501ae01d84b700d608dc2e4406b807a00ec00d8443096e12e433d8071096204b40eb836908ea15c42b984d100d618dc2db406b897200ec06484bb00460fba022c03f080605d4310403b888612dc25c867b0962093c1ec83d5049203742e480c900d602a40698045051e00ec25b85c90b46093c1ea8245076a04242f3809b0cce0ccc0498355000a07040634045896e12e433d824f04920f5406e85c906d2075c22184b108ea15dc2aa84d9025a01ac05480d5019215c42b985530ade162c29983d9049a091412d84e300fa098432e80ad021a023c2f385b70186007402086330bfa065c02240ad80e20be425b85a30962093c1e78245007a0ed408485e707520f2c15f8291073219d41c083850dcd01f625b85a30962110c127824907aa03742e484b90cf601ac05480d3048a199c133809b0bce0424086804b05f501ae064806b04fe145c22b406b819212dc127824907aa03742e483d9051e138c0354079897211aa035c3d5079e0d7c25c8043086e11aa021c4b7049208fc021406983aa075c2fe80250b91010e0e6804280a300c411a404381ce190a01dc0690076095417d8042808b12ec25b807d0581010e1ec80e5048a093c0868079008609540358051049208fc05681cd086e0f8c25c846b096e113c130820b053a0fdc1694043849e09241ea80d9048a043425d84b707b20934160841b0b561b2c36c86af00860114057808f0d2e03442d240af84aa0a0413140458b561ccc36583d506661c9419385dd008a185203cc0e500d200ec25d84b7079e093c11f809509c602b4160841b0b561abc39282b70e5e0e4c07c80bd024d01ae07281bb0a2a01ac27180ad058216ac03c80ad87b20b3c16a83fb03a501e625d84b7083618aa035c1bb0a2a093c12483d501b2091408680e5088601c425c83cf06c202b407380af080e01e42f2806b0bbd02be25c861f0c2e01ae22f806a80f306ec28a83d5079e0d8422180e5048a093c086824901b202b4073812d00d2037c12a84bb097212dc25880e101c619bc04d80af0cca1b6419980790835039e25b85ed00d619c2070c4b101c102b603884b9096e12c42dd85b90b8e17242e180ad041e0eac0e8840706c6087c25140e5849a09140b640d3825a075c1b4814701a5038e1d58211094604042c8855509d503860eb835c81af10dc1f140ad897217fa03cc26104e501ae05786dc80d301a4122823f03f101a601d8255097212dc1e7806900f20e6c21d806b089d01e6034803b04aa) (ReplayFast.packedGroup 6 0xb320a5c13b0672008405f827502120b5c1438465029607440ebc913001a1e2a0a5c33904ea0b5c14a8531097e04241438301068a11740a5823703ae235c0b8c00d0eed052e2018291007a0594168815502ee04fc0a583eb02e2182a0ebc109050e074c3fa800d0e8504ee05f802106820ad44908339021209d416b834511720aec3fa8287050a244c09d88d708ca074209dc031012227d2064c29913d20c3a010c0c9004202fc0b2813b07ca0b6c3fb8915041a09a446c4021817e03240b2813b04a60d0419d8345067e08d437c87f7076a245446c838903da008414b852d08ca270c0d2402187120abc15c811906420c3c29e854309b613ec295818d00420a6209dc27f0542040419c821081930a9c09d80bf07ca0ff40eb8915126a083446c82690fee0aec064853d061a0ca4432426984a60ed445d826910c90b6e49a82bf87fa075a153c13b04fe0404108c2d7024a283415782a6827702fc19c834105420ff40eb8915126a0ce415082350682094c232821111b2024450b87f70576032428581a1035a219205fc13b07ca02fc15f42c182fe0a6e0a5813e817f04ec14d84590582058c00c800b002202fc12a830907fa032450d853d061a0b3c16d42c182760a6c16042db8f720ca43b042d582a20a1c09f8141020210740e180e707e90b0615a82bb0612116400580bf05820b3e0a882870202042401682eb06e60d82160c00b002a0ad43b040bf85820b3c0a88287028202fc01642cf84aa1d141da877d041a1ea2160c25504ea042416b82870e8a0ed43be821f8712087a14dc34105360afe00c82bc8537006414d42bd802a222214dc33902120a1c139c01500161d8209dc13b057a0ff414d83e502c60054005827305161d8a15ec3fd03ae058c064850b0a7a004419c82a106820d1423282bd057e0b04108830f00160c843d581bd8516283209dc163057604ec15782cf09fe15040de830c8583094c16042cf87fa058c0aa8177027e108c1f482728537058c14d413b87fa075c19c82a1068a0d041578465027605dc0aa84ff09fa15044e182bd057e0464190830e857f094c1c482c082770ff419c82a1055e04ec16b8425027e0fa4092413b88ca0d141a082bf05320e240eb8253027613d44e182bd05830b041da88ed04e223e2160c80f04e2209215fc52909e604ea15ec8cd04e2233a156c4bf02a90aae13d8100855309fc08042a7852a0c84296853f06190a962be80b485470b5c0878074854309fc084429f941a0db41ed429d86e2039a14dc27f04e728340928321055e0c34064853c84e306ac0d041bd86420462010c1ed034a03ac0ac81bd0041098e127826284d306fc107411f828604fc08f826783b60732127c1f5049d098e21c826187fa1262127c1f704a104ce0998506846f1dcc00688b8846b0d041a288ba846707b448a413b827e051409d8019002a222400f81d7113508960dd814284470b5c13a42218712040408482d70672087e14c89e9036d08460f6820d08ca034a053c389014d051e0c2813e819313ec295814702aa0a5420781770191083e19481ad0c5d08361c481b703da14f44e684fb037605640bb8142841709dc16b8100815f14a429685310ab214fc25f831102aa0dfc0bb80ae841307b40694203806227ba0ebc2531435075616b8294814f27ac0db409f814e027c0d084d50165074e12a83b483a30e240f68299038306940dcc18d0a6106de1c48310836326fc14c419786fe1262095c209036104160958104831f1484282418d8a3214420c4c51909c105d62a684de82e7159428141318ae604c20a9c55d09b9051e2b5855a825b15ec09641338af615a2098c55707cd04be2a983ca825b15241b5412784a626e204cc4010131023e09b808e811b04dc046412584a6098a045c1370115042e099810a8247095c15441218262049a08dc131024504661298266821b096418d410984aa09ca080c25504e103fe12c831c81f3096418f40f384ae0ab206ec13501b9036609a80d881e3095c15340ef84ae0aaa076c4b70959039e25c847c81cb04c409040e382620492070c4b7095503561298534803b04d400e40d3834a02f40ab40c988560b5c21240c3834a056405ec6c30a1902ee017808500ad02be1fe8497093610342158422815b13dc2a240a583760692050c46d039617e204dc48b0b0614ba01fc4b7007d026625b8395087a1242041c1ab027502062ae858080fb1c6438983410e2101e603c872d0dcd01e61c583870dc901de1e7839d012a0e5a026c4b7009a006c32684810c9501c61c68298809b12dc026864880d30184038872a80c301a403040718e4e0d1436a406986820d2436b40618e6a0d0c36e405f890612044ef404d8cd2120c335401b890e121400d404989021812021c29100920e34021404b8c02121c3044049844a1ba2022c60309061862021c6b105761cf2020c30507b5007605f81dd003900ee1fb8428804304a417880610796153c08d401f835606bc43f401d86e6036200dc041004200bc02d84b70b4601c41278245003a006c04280050b6e007c097818f05fa02042f384cd021203bc07680f10b2e037c32a85f70cea13b411083b10231007601d8249048a12dc1ea801d066e199c25c867b009212dc127824907aa03742e4803b003a0cdc33385a3048a1a64366809b01a2179c36d83b50211)) (q (ReplayFast.packedGroup 6 0x12e4021805f07ba0d2408b82d700c2006c032871100d21c6421f871300d60c4429d83ed0a4e01de13b826c80d7019402f80690e3210fc38983dd00460d24388833906860e6436940698046017c1ee806506920f94388406589ee018402181ef06c9018602f83dd0976108c0bb8023069205b403087150e520f9439d8159086e019427e87390e3a270c4e240618046017c1ee8349008612dc1268249048a08fc030871107ca1bbc38c84370e2e06d40fd870d093a06ac31640618046017c1ee84bb022e0ba41a4816d0972093412283ef07da13dc056806102de0194008800b0cfa00cc0354065897612e41f682770046017c1ee842307de04f40bb811705ae0d2437d83e502b21c1c27c846f0a4e0ce4136406187b2093419f405f8046013e12b83ff07c501360bb80a4804712e425d83ed00460a1c0278361097212ec1f68023050e0cca025c29905ae0d7413a40498afe13ec0ab840b091101160f9815880470f641e7805f05de008c1fe863c8047008c021c4f70d3a002c38540238092013425d84b907da0fbc1ec83cf00be0bbc0b6824d048a02b4011816f04a6049c2e6816d07b20b4c23f828f096e0f3c122823f03fa0e7408581030096010c022404987b20f3c02f82ef049a0924122823f09ee18f41fe80490d3a002c289404987b20f3c02f82ef0c7a0ff411c807707ba0914126816d02de013425b806100d20c5c03286030092181a034c3d5079e0d7c050806880c308e403b800300f6024c03c80650c0501361ec83cf00be0bbc15684f7015a18f40c283dd07fa050c1b38077047201fc0308093018a072c03e804c80c31a24388823900ee0a3c1ea824d0492091411f86d301b6018418b86e100ca1b041c680d10b7d01861ea83cf06be0284030804c80d301a4026407f82da0d8c1ec83cf05de18f41fe818502860d9c11c837703760f7416b828f0972092411f81cd08d6028418b84e3062a0dac08c82af052a067c296807f1386058c19b437780ee000c25c83b5012603140e5807906d601341bb865108b6193a156c3d9079e017c177816d015a049c1b1405f897612e41f784f7084e045c1fe8177030a04f41ee846d00be0e04388405f82da017c1bb82ad02c60f9439442ad87ca1bea02fc245049a05b40b7828f00be0e8433f82d90d1d017e0b684bb096e0ab430786130c22101402f43a1851e002c37d82d90d690e6625c858e86ef05b41bb428f89ee1a4400586fe80470f641ea8023074e049c147439783de030a1c9c35501f10e3e1c681f313bd017e02f873c870b0e24187438393820a5a1c0c3e50e31028625c83d5079e02821bbc73b02c61c1a132c38b04c90dce01b807486d705b41b381f30dd2058c36f436980660b1c091436782da09341248245047e1cf428981630e35067e14a852d1386067c1b2c6c500121a2a1b1ca2706c61bbc0b286a686c7058c0b386a886bb0ce4188416d897612dc126824506ba0fdc20a8413059605b21aec0ad097212ec1f6828706ba0d8637a800b0d190d7625c84bb07da0a1c00c800d0d0d0ab6156829483f30fdc1f1403f848a08fc01f409986820c4201fc03f013207e21a4c4bb05ca10821a3c0c102350cfe011808c836306c427f433b870e0c4219bc1a50de10cce12d801905e50cb64e881a086570b5c149431f870e03ea18ec1ef01a508c61fd812283cb08c40714025804a079406e431b82ee089218cc1770376030a028c25900a10c5e12c85ce84bf0ff40c184228297097c292852b052a0b5c0a5827486170ddc06c425f84be09dc084814b8672052a17ec2af02310ab61568530814b02940a142fb83da030a17cc921002e219217bc17702b10bce179800d05eb002443142f38f1a005c3ad42138932124410980ec85e3054401642e780161ec2139c01904e50b8620e83f480430a0c01042d583be039a141c25907fa082e22083e283870b841418100820f06fc0d240218042070c0108107124a0f94498801d85aa082c08481510282007401642d5850e082a168c13f04d30544105410780421c0438183e5020e24c20e1c45904d20b441f282db0886006400581c30f6a0424167834f05a90b4613483e505a20b6e00c898c85a30ff412a8a1b0032266a134c3e504d20ae600a889684d3058c150827f009e040416b82e105d60a9c1348294854f0abc09242698a6212fc0058155141a05dc1b6813f07b605443494107820e0a82119c157017a068a108c01710c1082e0068792838709fc14387b4820f09fc08083bf05c20a7a05fc3310231014e0a7813e804302fc029810700420f9400b886504aa005c0a58325015e21aa0a5c30d0a7a14e42958523052a082c12f40fb93d60c42057c3fd1435008605f80210296008405f8053020e029c46b845901f61fd40b280af05ae040414380070f1902be14a89f103d602ba083c021017e0ad4083814b87ca248209dc14f03860502083c0bf00420ad415d87f500a6116407d88d7041a244a07dc30910c6074c00482cf0f19014e09d8341004202fc0a5823500a60e2411982970a5a270c23281a51229014e490801311b2024416089210df61bdc3fb803100a60a5c1bf800d0f1e054409f81410306070c128824f020e03ea029c8d90fee00c416086fb0dee248420182910a6212fc006878f02a204fc0a081770306070c0aa825102b6041c02c80530112) (ReplayFast.packedGroup 6 0x64247449d91b2024445d4181839206040a1446b87ca21e222ac017113d05ce1f2896e820b05cc0824451886e11dc2274443886e270c04081a308a2122220cc4190032219211fc1bf047d10661848418885712942094419805a08421f8c177008909a621983f0805b005c01640a585921062016c019005a242c22181ed04d20c62016c017014a0064054800d0059029600b80a48737150402640cb9182024446f40a58196006405240cb873610ac1ad80ca873700641e8437b894a1152195c0d1016503ae08880ea809b143c27f804c86470d6c3d0402d805a1d6a18ac38703de277a182c32504f50bb60e58096855b22ac04a885a8413058c104401d80320072036c2ed028e01b41f48100803b005c052801c829713ec0ad83d881e30f34182839b01e103ee1a2837b020d007600e800301f6005c430886707a20ad423e847f029621ac296832302a6270c00982ad03e202bc43742ad87120c5419540fb803a000c12d801709560ad4430814b064a217c235886f070e127407d81bb037e0ab44368339086e11c2235c02108d512ae00b88668947231404888e2894310dc24fc47708a512761c381ef0655029614880a4865706944e6850f067226fc195827488d70ff44f283e30872252a158c43708ee11aa00ec2b10039107610c828702a204fc20e83f0892f00343b3444388862372213c38d052d00b6143802c8563096c17982870561029600086bd01e6219a036c2ed030a109a012c025065201b405283c303c903ce1ff80f288a3126c228449583da07c4488420b8802082a228c1a708a906b60d6893480db0294012806d06510d6e0f68389041a0ce413a82d703a20c6c4ef431581d211440d1404d83da0132012c1cb06b6009418a40cb8032219a012c141004a032a247c01710bd121e004878e87e7058c0aa4189852e0624075435987e60692175c04306b20bac13a4485872a03ba137c26f06e905ce0b984e889070444502448183e2259223fc389137911f615a842488eb00544234473802a222a237c46f012a024c458446f91ba024445f4467855e02ea232c8b90122235a22fc8bd0122236a135c1b704d60a62151c17705450a9615281a488bb0d0c0db445783da0f6405e89c488a3073c095444d9276025446d444983de0562222c8a1012a2152221c09510d110c6454809510ad10be42a8091109110ae00c885e884b0e244f58385864a0e1220dc01900261fe2202c0130809105e0a88146881f00543f0411b8786046a206c0151105102e20387f48813004400a87e2880f00440078862880b005c3ef43fb8fe2004c48243f591ae005442843f381d605d428743a7874e24921f6c1bb033d0fae00a887c84230064108404d809a05621f3c95d11ee07b44bd42a5854a1422128c1f104a10a3e0f689c5017a0a3a1eec8450122213a1edc16307b307b40ab43cf82a20f3a1ebc1ed07ab054418cc141063204fa1e8c8410122212a1e7c1cb02810f2e0c6858487931ec400b8762878f002c00c87b0878b005444a43c1802a22821d8c01500161d921d7c00910810eb6004886687570d0c10f43a980320e9e00a888c87470c94193889a87430054418439d807e0f441eb835e84df08640a8813f02820364137439986aa04221c9c33906e903f607e80e887030e244f6437b93960c32146c1c90306050a044c15101120a3401542678286099c09f40db82a2050202bc0db00ad0b860a68140850b064c046426f84de0b820b5c34b050a04220b4c16b02d200fa099c13308990dde1c481ed13a50d3e4ed80b285bf0a141a7810885870e2414c412380660b7c161812286eb0a1c08443718032005c417436b83760ce41b04367834a06ec23843658686099213dc1ab036b07c41c589d281e70b9409181b501e5089e2598226822f09ec08b433f85fe0cfa14fc3fb053d0d8e049839286c310f423840d986e20362056c1e9015900961bd802486bb09541f1434988660fba19fc30102490cde1988a0c8653072c0a1431586b60422177c3f701ad0b4e01980ee85670fdc2198422849b0ba4126413787f600cc16480ee826b11dc1f74029826e04d401442b1812600b60a88141005a0fcc0ee80ac855b0ab4435832712510ab6192832910c50a7e16280ee851f058c0ab42638396067a10ac109060209d20d9c21503650946118838b1405093e0b282bb0705084e2008212849b0ffc0794249861e2784244424584fe0fc211fc345139908e623b845083c311dc1f941d983c207640a0423187160c4210cc287020106460c8819507dd04be15882b3025d08061c5830e83ff0dd41b6810883fb10044fe41c7838e050a0fdc343061903b65118499087203b20dac10104ea01061dc804081930e1c0644189831214c20cfc185028506661c3813c82df0d0410f416d82a204fa020c36f008104f614c89e90621045e13e804282170f0c21441038782039202ac02f010a02ec02a80db8432287206cc46705a903161628230815b0df406c40a586b609d2050c2cb024901fe02c80550332023203ec433082d01e60a7806b838a050200dc01b04c501a600d829e80cb006c127404180360102030c01b1425017e00d8a088087006c1ed403f80360942011c1ff0476080200dc023003610041a484f7007e0f9437d800b0d1d00fe011801b080213dc01f870700161a6a00dc0230976)))) (q (q (q (ReplayFast.packedGroup 6 0x843ca41ad835a06a40d5889a835b06b4432419b8336072421c84a5089e078c0d941c987f2129411c41338266068a0e2c1c9038a00fa07cc43f01f10bc6017808500e501a613f806885d7129420a42df84b210fc0fc42d583ea124a070c41101c10b3e1e683d306bd066e21c837a80cf0234033819b027d04061a8804280d30424034810080cf0c0c033426b871226fc2a0826a853b044428d428b87ca1f2a142c1ef046508560e5836083ff0f943a7411584ae04520f2c1e5002e004c006874083cb07943b080070fc5079600780090e8906f600b8496821b240447f802111f9039e1f2896a8057054401540d5877a079205cc353011703e40868275042a0eec0ff804280c70de4073404786ea06f410c836d077e0cfc021402b827e094c14581bd01aa02e40158307000a018c023808a84c30b2c06a406780ce0a12109c3950425076e0ce81db007d064e1fe8422828712bc0a1817a8117064c04542458fd609843f741e7939e09140f3829d05410b161b78042855326540f7895483d30df40f480e6853f0a7c113896302ce202214fc9330fee0594483422782c605844114081938614fc04081a3061e112c24440c5818a0a7c0308226811f0c0c047415982b205dc01d4189871207b40c442a5914606a44c2428184c220540f687ee84c307cc0f787ec84bb17641b1835505be0eec10a8042829b05240a6803e84b71e043e3879f0f221f2414787ac835f096c3d781af0ebd096e0d581a90ed5094621e826080d30efc09282ff00d100a621d8331005108d612c8234849b12c448341dd85b20662014c029021901062cf83e2805300a402040ff805203fa079c02901e505a60148168822f00a408b401b8052006a034c02900d10196014806480c300a4030405f8052017a021c029008500fe014803e81bb0c944f640b981b60bc405c81dd061500de01b824c818f031c0ee80dc84970a041cc41d5855e0752123c25301ad090e1fc89fc847b11044fb420b85ca0aa2014c20b005208f434280150d0108f61238243049608f400580090d7d09261a982a0847310cc20a4235888227e2105c20b0d8e0054379422d8636118a014c28b0051089e162812484470d4c111422186fe04f20d8c2af070505560d88154841700641ae4141887a0502025c541137e012a0fec37905a9023e0cd808e83b307cc0f788d4839b0e241c388fa838f095c21641b58306071a0d3c1a707120e2c4cc41a7933a0e344cb4195832a238c46e838711b50656503838d071624ea0c7c235068624da08dc9f3016901ce037811b00e5050e0c7859882830ff424840ff86da0ee40214041941a046402080fe826b0b1c09241318766089a078c30101e104be12b820a8247004c20340cf80721212058c3ff024502ae05583430032003405880cf025d04b616c83aa819f02c406740fb87ca24fa058c0fb001a006400980ab0686106405883e50f3103ee006801901560d0c07d812d025f1e441068788825b03ec067c019002602ac1a18151027e036c0bb81bb019e117417d8908819f14ec2a1857d031a02d405981a5019e07b401387f1010a044441a40fb883202ac1a18013003202c425d825703fa003400c80ab068603ec08882510f3503ee00680190ea902c625d825701b600140dd80330fe21f740f68111054902ae0548419061202ac0098019001a02c412a8005059e1e643a18033025e03ea058c00d002e00640558937068a06fc1328939025a10e40588762825b24d40968906825f0d140df826504aa04bc1ad80af0f9904be1a281bf04ca02bc3d340fb837e0d140978325041e03ec0f6875c825f1e8c1ad87c8816302a40a8813f01b608b40e681d908f6114c19080fb003202c2089c257022504b619281ed01f5044e2008a1a81e700cc07940ab8152050c055812d001a04bc1c4825b02260f22097c255015d044e23b830902a204fc0a0813500f206ec0e4819502261654253839c825b02ac21e814300320034096825513f209bc3cb847d064504b63c78151027e05040bb81bb05f6241a094c1ab06ed044e22882390642069c19640b183da241a055c14301620d6c00c80ab02262442055c0b1028600641ad8911028602c4006801708b202ac11082870ed5044e1c482ea8163050c1c48459003224e40f880ab05ee24d2055c38903e20c941c28425049202c40da8a050a72097425a844704ca04a408980ab025a04c409742eb864e0c840f883ca8287050c18283a300320d3437e81c305d50e8e0a18305003224ba1a6c34d08f216521aec0170d790c16200825713f9050e0a18305002e229a182c3ff06ba11520a1c1f107160c140a182f785ee0c9e23b843703e208042a1818d034a06ec23642f786420f2a0a1c143064e0c94451414383e20804241853d0a8613ec0c681a50376067c0a182f710750c16182825707fe035a182c3ff060a0d76172835d020209d4234814107d21082182c3a303e208042418543031a06940dd819f10720c1441e448383e20e2c24143cb886e127c22881a70936068c1e584888977095c31f40b1871607c41008543031a06940588a04847310dc11c44b9894a1c2225bc3e512a512ce1f2896889630f9448744ad8682243a20cc017095a0ff420c83e5003212b400189fe890b100424244ad802e12b400c886e895b084424781ef06330c640a88332891f) (ReplayFast.packedGroup 6 0x41c05c812304460a6a091c3330621031e19980c681cb09cc179406386e20e8441b405f80c6017a071c1230472092c3f1406380c60d541ba405f80c60a4402f829100c607940e9801d06aa0ccc0ef80e504ea038c16b832b018e06ec0e040c7818e24b2031c41d00c604460888755002a1d42088c00b001220ba083c33301cb1ea4004887c80c7018c07288b7002a2112072c0e500d20a4445c823700261fa402888b501d70f5c00e40e5816e002c00c841d0ee9018e03180b784fe02da05ac1f103cd018e031800d801a244c005841d0f51003600c800d083a1e2a031c255050e018c21d81f9016a06fc06cc301125502d614880e5125a241449381ef08c6034c28780b501b10396148801501ca014400e81df02220d641c6889281cb0044043881b103e058c18e40638522018c49589a312b6268400881ef138a207428780b580a205d400e838d01d5018e03180510541018e0df8291003a008c07281df0222041c2f5850900c615f42f885ef08b602d2150c41d03c90a1e20e833283cf0e341ac410191860a1c460405f8bb2017c1cc40b783ce02dc150843502010a8e01f817f0645038e1e181b501c50a6e03881f10a5a270c1b3429385ae01c2143c021116909f61db814280cf0c0c0334087810e0fea09ec13d08dd0406197810084970064202422587f20baa07fc31301fd07060e08070817310fc04a80b8818f002c3dd409f80e20e3c29681771386089202fc24b04fa031c1e1805e813b027c317830d013a0d3a13bc0090f1509be1c481ed05f60744151835884c3005443f425d80161f02120c01908e502be00180ae843300d44f741fd8022103a0e6c76d0fca0984457417d91362274177889882e326fc161416b80322552030c061026905260098920827b10642324125924202ac45d410d84621d0c00487de82070054438408d80fe090404640e187ca25e206bc2c706d20b4c0308124810f0064008880680fb09dc1538292804b0f94156401d803a052406b802502d6021c081813d021a01f40b8802b01c20d7c1a181dd0c1a002c1f6875281c300ac1b1407d80560d8407082df00f905c6015800b0ee104360b58015109d021e00e818f01ad009606b801d02920ca40868177004a040c0c7808702e205f40e6800b00560ca40bb8787062a0b641318752839b23ec16e81cd089213fc27e85410102081447c8321088505f6005802b0f0505c60c78087001600ac3bd4087804a0ca40bb88e311ba236446a80870629040e00e802b020505ae00e884b001200ac3bb40d7803a04f406b82870056002c1f2877e827b01a400e4103909a00243bc40d791c2002c0158784803b0fd400c801c81170d0c0ee401d81ae0074045801907ca23d204dc17d0535022e045801d803a026c00c88ee8137006420e835c803b007446b88d911c20524184809b11be0ad40818195052e14b429f83070665007600e83f50032035a086c3570279035e06b8170803b043400e834b07ca0d7a086c01d021a0064478410d803a0864086801d02d607f4479825d04de0c463be800910a1097621d825d116623ac0df88e503be058c06941fd83fa0d720b5c0190039043600e8219003a043400c83e511dd043614188f102d60434474416b83fa00343c1401d91ae238400e836f050d026e0fe8332803b2374470801d050d022e1f288e08087026c14c401d862210ec46f801d01160d440b5804286230964188436f91ae09bc199436d801600543ac436380161e1a1b0c00b0f050d7e00a885280fb005442e8859109e213403e885681c310fc4f38331059e1144070811886bb002c3be434d91ae005c425434b802a216a1a4c25303f10a1e1f288d884d3056c01d4219803223d20fec151050e09a20e5c26903fa0d220a4c8db002a215209ec43f039611c206bc16d027a236412a821904de107c06b413d82a2234c06d81cb1162051c41988d502da05dc0dd80c303d60764471825106fe0a0c18288dd11b60d0c16c813c810f0b641318832804f021c0a48026868f22941f28894858b0ee416241c382c20c72021c1c3008501561658054868b005444340c786aa024c063433781fa01fa195c09313b9033601980c4818f031c06642dd85ba254424088e685bb0cac16e81f313050cae47681ef11f50b760f881ed12c90aae155834b05ba0402155c2ab069604020b3c167105a05844a1416782ca059c3fd427f84fe0cda188c43b03f10b9618889db065508c60078011000e1d6a105c2310a7a13ec1f8842882cf059c0b1880a83bf0f9c0ef81f303de23aa0efca0111c903ce17280f3041608640f240d982ca058c3fa406381b2077c0318108867f245c46d893b015622f2196c2c1007d0c9e1a180b480fb06ac1424075806a01d201dc03b03aa0fdc03e4323829a04fa0d8c15b036109f613e834b021108b611684488207234c01088da81cb040c07283c304e90a160b1828486370b5c17b430b8022205a183c3930621089611284628603005444842f580161ed2140c2f50f1908be1178346848b0a04122880503e22032115c1cb0199050e1158142842710f4109418f84a62792054c0a9031d0bfe00183e2859f11dc21b844f042e12820a7c14f08f60fba07fc2cf01fd0bde000818500e909061208a1c8473005400b840a803f06b44c0801f1229078e25382d483931e64004886c8367)) (q (ReplayFast.packedGroup 6 0x6140b68253024e279404b80070ff2200401087fc812f1e440d9879880fb047408f407780f200fa024c01912b1011603680450606012403b897d033e0bb415840778606011402480f5003a067c0dd807712da259c02ac1f100aa069203bc303008a012407a801d00ee01f402689bf033e025c06082f705ae01c41e0407d809203d4022801d00ee067c0dd8185135a07b410481b701a501de0228303128e2464485893b033e06ec2318055816a143c08789bf05260bda024c045009210340cf81bb030a0c0c022804901ea0c8c17e80df03de118c28789bf0782034c0ad8163002a00ec21840498606037c0228869128e24644858185033e00dc0f781bb089a06942878009001e034c4df87930ff6056c4dd81d50175011603680f506061064022804900aa25c420c8955131626541c382a9111206a411981a302c2056c2878817137e0b9c233829680ab0c0c20c81030606106402a80df034e0e7c01181df030a067c31181bb00ee037c20c82ed01c101de1838999002a041202ac3030832067c00e809107d606ec23981f90c1a0d0c0634049808a03d418184190002248c48980d5124224b40cf81bb04de18341a1813c808b0124022832b01ea01140248055060501be005806e80ab0f1402a826080df00ac3d54055833e06ec001832908c607bc1c3860d0a16034c037857f02c606a40d5848b08c205f2022c04901ea011402a802b00161e7202ac30300aa067c0dd8077071609940f883410686069428789bf0a820c3c1908119055e109c465826312d101de0cf830301be0bb40b94055803a0c4c0cf81bb04620e1c02a834302360cec087853b0a7a0bdc293852b05ae01f4136405581220bca022c04901ea0c0c04c804501be067c17683e5002a2212022c19f0376016c0f681a50a1613ec2bf8055071609940c5804509160d0419e815d028501560cf81bb03da069428485270afa143c2a08077000209bc104816f1362234402a83b08133067c0dd8099068a029c1c380b30686066404e811a816700541ee40a79102002401587ac8133067c0dd809903de029c1c380d3027201ba053c19f0376118c28485270afa143c2a08077002a10ba03bc19f03760d0c19381fb021e0c8417b8a0d05ae01da04ec10f0635026600a800b00561dba037c1a313a6143c19089bf04ed012607a8303033e06ec0858049122a241c497838702b1012618180f5033e06ec085804900de240c18884ad04c901be06f81d901ea0e2c0cf81bb06060bb4180827f014e2472024c19f03760614172801d012201bc231850f0a82012404c82cb02320c8410281fb08bd026604c83430c1a02744334099803a02443f4800f07a1012602d8049013101be430800900561e2a024c00103de118c284850f0a1615f44df804906860c9c30680b3021e219c068808500dd012622f80cb070e012414b40998132245c3f980ff0576246a04cc1ef08c6034c061850f0a1605940c389bf0a8215fc1c382990916026413e410b8002247c4a08911127209bc43784a30686027207ac303006f06140cf803705d20ffc1b980f5021608ba0dbc15b136a01344df803a82f709ac287415f87ca2072082c1f30716016c026835901a6070c0ba85410452057c0ae80e9040205ec1d2810482df07b40d2850b09f607b40e0882b060e209a053c16f06820b5c0db80a705c6082a1a5c1591229082e106820b07ee246a180c301125d0c7e1f2895a859f07bc1ea42b187ca261a09fc91113be250207fc91f116e245c1a1831e81370b040e2408f813603fc1584075806a01d4037808f027d026e0c0809b00f20b3c01f432f920e0cae00a88728653005444f415983de118c287850b137e13ec14c829705ae01240ac893286470054456431d937e0132189c01510f50c464888903033e098c0dd836511690c361f2800b0f490c1e135804c860706140b6810d000b00bc002427f84de00bc106834104fd0c0648b8941127e0d0413242fd802a21da179c01510850bbe1f289aa85cb24241c3885f033e06ec0c2816d0f120b9445a826309610b961a182e483930f940e44005800a094c07242eb823e01d208dc3430235040608088bc85c7012429e42dd926e0084499416592121fe40b2893c85a7217c0048788855724bc433841d00121e42153c48710c90a6e14d879a85430ebc3b94085810a1e4206ac9050832242a03dc357065201ec06a822a81f30f94495407b86ae03e202ac25300f6015214dc00910dd0a1e1f2894484ff21b4007880084ef0bf414b416182c208ca125c069049509d60108890836310540d88412849710741394249801600643da42398f260024434416782c6059c093883e837b01a4023841d021306f4084423780222042118c01510e9088e50b801c83f3005444941c182c2055a025c3870095045e00b88688213011c1d340b7871a0124213404780da011a02fc3ad0f21011e0e08109016e070402f8249008e1f2c00488a482130aac084827505c6045a05bc459016e07020f3c92d0026200a0e9c00b0f650706079805f038212ac49141c180be03cc12041bf8836206400889228173123c05c412382461d7c00588608247005413b410d821a08c400580150e81017e141805e818f031c00c80171081036606c8019002e21b2063c475117102e6081890480bf017c1a9837500be092421f8353018e) (ReplayFast.packedGroup 6 0xb2c08c832100c101ae1468041029a01ac151404187f20102032c019131e030c104836b041901861c4839b061d00ee0fa82a2806f00b4032802d002200ac01b4007880200b4030803b050624c420c89210002001a01dc2570802286c12b840100c227f402d802d00760004039812f05b501ce20c89910356002c3d8815101b605b40dd81770342142c27d83f30396263a01dc02d00ca00b4015803a80c300b403081150fee0524003c7f70056001c3c74069800e1fda030c02d00c20454015806580320c2a030c02d078e00ee20080d70075011e147800b0f8500b6030841d008e00b41258069050101860238061083a042402d806104960192036c2b7056a1ff2032c0f3083a09540f2806506b6088a032c333124501860de805b083a03cc030824b055501861ad801d04060432006c069001900060008369058e0184077405b809a241c20e82d2809b0cac20e8049802a002c3ae400f80161ef2001c04900060c0c0498095009a0604007818500ca016c0fe4065800602540c28093009206043f9805b85e2048a007c03d009a004400740558422244a007c7f3001e2182026c0490006013412c89e4809b0124001818100b60c0c04a8093030a067c07a82df0376007402680550462070c104800b10520bc43e3404d8302004400a87e705e2013202dc0490302000c0c280f504c6016c1818095003a0154437829b05e2003c4014055833e06ec02a405b833e06ec13180f5030a06040018309128224240f781a50a1613ec02d8001012a1134433807305be0f64004808502c9016e07a800304b2016c4dc81be80b703d44848003087e049c1a4816502ad016600a800b0ed9012602482830005012620b804902450136005876e80930134001804700920cac02d404980b60124026c065009a067c0dd818500b60a4400180470566005402c801d04122262032c04d033e06ec0c2805b05220acc02c801d041200541f288ae80b7026402682910006011c0cf81bb00b2007424a81a50a1e142c4df824d00ca0f9402d4065929a02dc4a4405b92720e341a54059862e000a026c04d01ea000c0238015068d013607a8003008e03ec497400380da000a022c01100161d2201dc011006f002c3a340258022002c3a54005802a002c3b34003808a0014001803b004a25f44f282b0804b00ec01282b91261009600280450006279401d80e7000a00ec02d8045000627940cf81bb006e0614026802503da069428789bf05de09a4069402580b6011400189e5002a0092026c01500b20824026405980b20ab202dc045000627941434059888a0084218403b807606140b6812280770014022803b065e051c0a2819f0376000c4f280af006e1064000805b00b200740f6820904de06944d3898b1352141c00884f31042020c00582cb02b602ec3de4059806e02bc00189e5033e06ec02d80590182031a02dc001125e24d4137849d10ca02a4107403b808a00ec00189e50962012600a846a8077011400189e5006e061401d804900b20074183807c80b3000c4f281850122099c219825e8093067c0dd800313ca00dc024801d060e01d2024c147033e06ec00189e507fa02bc01b81850832024413382eb0476097c0fb82d707d20054024888b04ea223a024ca0d064203b41bf830f0a7a150c295818d0532068413882a48077011400189e5015e067c0dd80370132012401d801c8093000404e403b812204041a183e51296083c436403588320af2017c01500161d8a002c045000a00bc48c897d0562063c00c8974805f0014022802f12162584073818f009100be25d800500762694017803505b500ee0178185008a001401d818f003205b417a403b805e001400a803a809b0f944d9403b87ca22aa01ac19f0376061402d8219003a07b402680d3137e056c01d8166805f01140c2800512620a1c0c782d1124900160c282b3000a12ec0228035005e254448a897f00420164029c01912e100be01a802f1206014c00c894e80a7063c25b402f828e014c032802f003225da017c18f005d01960a3802100b205440834059824e063c008881280a7014c21e89f702a2075a029c91b0042247201ac917003225cc0938236805f0f944c4401f8712066c1908381061e0abc29e814b0971001604c80050976007c00e819f0376014c032803504c600bc464805901562552032c045003a067c0dd8053016a00bc0b58059824e0044404402f83da09bc069802f044d014e497895f0412269a01ac389120e24cc0f6820d049e0ce43fb8127024a248411582b5021e062200fc0050976011401a8185033e051c1fe8053019610f40c08263032606740ed806513ee279421a825109260b34047821d0436085c02c801f053e166a065c0c7016a030600a80c110e5031e1e2892e8187263c010899281832264010889c816b0b7448340b383ea01940e282e0800b0264002407d801605b4145404189520b52002c041097601140c283fd000a10f40b689e701c900160c28005003a01f4183816d061901f6002801d033e06ec259807584120f944d74005830a01f40b68185000a01d2053c01903a5010604c8040813b09bc07d407d830a01f204cc1850565025e0e884b0808312ec04b8909121a01141fe8147030a05b43c483e5121e10f40c989f7086a0fa44828279056a0b340204097830a011425d816d01ca))) (q (q (ReplayFast.packedGroup 6 0x6ec0038005003a02ac00c83cf067e22d416c81d08033219c16c8096802b001c0028001001a248c16c890501f203941ea83cf03d622e412883430441004621e83fd08ee006a007c43d08660acc020825f00c10036006811704ae10642168333002e00241eb884a801b0c1407c400981aa0454043400180560434000800f0012094c00280070022024c1da801d00f603ec1f2894d121e0c740064011821a00240288005001e0004003801d092a017c16c829b053a0a82007c23d00130024002823880130044086803d04a6001c002800100120ed400e839f0046065424a800f05b20b0c25e86450a5a019c0a989c30a7e16b407481a503460c3c02e80a3074a073c09f80810255003e000800500bd002600280110002001c0078009002a0b6400c88c50da222d40cc838703de0c5414c804302f214b429889c3097e06940d18157040e04c200cc34303ba0a6a00ac00510cd0006000810c8023001c002818f0391003e3cd879101161dca002c005001e018a002c01500320014007887c800b0014008801f001e0084028801d07ae02e2010c00f01c5007e0088019000a001c00f800f0042267416789588043006400a802105b2224c0ee838706860a6429689c301b606ec231831f079e231a010c01913320b3c4ab401f804e001c0028011001e0064010802f004a007400f83d712b1007e012801d00320c1c012801f003900be00c8957004a03aa010c027000a003c0108065007d009e00380050022003c120802d0752006416c801501720c1c00e843d07fa223c0b1816d00f205dc013819702a9007e16c821f025a0ce400f402d87ca0362014c3d5010d008600c840880230014008800f0042036c0b681bb02ee0e5c05c4021803207e2008c257080227f400a8019000e00a400883e511210046067801500220b1c010402988020064003800f0052045402780af005a04dc24680a507ca056c47a895b08ae2682016c3e511ea256c4cf828f134100a6008801902bd009e0fb803a804b10f4035402187ca1f92007c02b0009002e04a81c6800b04440918273001e001404a800b002a001c0148283005a0b7c017400584e60084201802504a6002c00a8011001e001c08683b5000a0f944f281cc804304340128253001e001c1da8021000b002c00a80050ede022c3ab4021831e002c00a87690eba008402c4025801e009c01283b0804f003c00380270762002c00a800707fe00b4123802f87ca0162016c1af0ed21d74142876e804f002c15f8027031e0a2a013c00b0022033c10982c703fd009601c80c4803f0854463401b808e026c236400f82460db4088800b002a001c00780490036007c13980bf0eca0abc16c831d0529007e00580150eca0c1c002401b803607b400580150ed6271428789bf0eca0034141876e803707b40058019003e006c0128249014e1ee40bd89c4804b07b412982cb02320c840128243004e1f443e287d5138a06e40064027804e0b641bb80c903561f6a013c7cd04f61f22012c02507ca1f4a012c3e50f9604a43ec401b8036096c18387ce803f009418380448037100c14783db04b61f4427f82d902e1003e00580150022012400d801f04e6003c3a0401f8036044c139810d00660b1c09a80f1011a015c03f401b83da002c00a80190ed60a3c4e2850f02ea006c0f287b700660b2409b80b106fe0cda00dc00b0022006c066810c80370ffc3a687d700660b1c4e280b101de143c03f837f02ea03f2006c2d900e1001e00d8007001a007c48a8939059e241a00fc01b054e0036006841d0036007c07981bd0556012c27f850f045a0b4a00fc01b000e0a6a00dc24b04c2006c00f82cf0099007e125802e8037001c1258328801f0cc44ec4001822a0ffc0004007801e001c0068914801f001c0078053000e01bc007c00d000f016c0168007001e009c01a892f006e007c46c819b06420ff421982c1029e10ac00d82af06fe27b201bc2bf07fa24cc05a803711b2011c14680790659011e21c81e2806f248418e847e804f003c0168027006b24c411e82f8804f00b4007805b000e009c46c8035006e2484219825f008e10f40c9804100c305fc03b4047866600fe0a881cb01b500de184802b0f1e01cc0344035801e00b40038935125e24cc05a818f12420c9415a80dd06fe0504128849b03d606b40994027926a24bc0f68389004e00d4490839b070900d61fe8253048624dc11f88bb036a10cc09d82c1007e12a40d84027926a24bc49980b508fa063c490400f800e00b402d800f005e009c07580950571009e017802b0069003e013800f005a0afc14182da804f003c01b8007005a016c013801d008e00ac02882da808f00b4017402783da0f54023825d046a002c3df400f806e016c003802d004e10e400780db02da06ec0bb806105f60f5400e81eb142e0f7c03a84a5092501d61ea81eb02a202240158019018611dc12881e1058a1652030c007005a0f12007c027006e001c016805b001e018403a801c80cb10cc12f814f02d20892030c439003e27dc0324027806e016c003802d00c200ac0a880db02da06ec0bb82fb003a285c1f0802700fa072c02081c480fb00644c8898f04e202f41f9402782da064401381e9079e02b2030c037005a018403ac203078d01ce05082cb05120cd408c406180b600b4003800f006e00741e3804704ba) (ReplayFast.packedGroup 3 0xf542474009801a001400883330012251c167890a8013001400680090022005c199800701b605b40dd817700260f3c00a886f03ba0e5c1a188b4802b25041cb89088027005c43382d907ca243c18a894c801300441998005001a00040048013059e251a009c0050002004419980090026003420c81c7022a09141ea4011800a0004006892d120a07bc1ea80e4801b0a0c006400f87aa0792006c0050002003408b8924801b001c0028001001a0ff400a84190666005c00980db02da0b040c18019003610f40078011079e0714059849909260dfc1c8821d024203dc01881bf0ffe01b406e401b800200b4003401981b6)) (q (ReplayFast.packedGroup 2 0x444000c005001a002c0048001000e003c1998011059e0044003800500020034004800b001e079c028801d092a0c62008c007000a000400680090016123c007c92d1246241416c81ef013e0074028800e801700240058007000a0ffc004800d00020d34008843f05fe125407281150051004624a80e501f2) (ReplayFast.packedGroup 0 0x30002001402a80010056048a000c00106e2001400088370056)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16642 : (runProg 6 (evenMask 217) (s16642,get4 s16642 0) p16642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h74 h82 h83 h85 h89 h110 h114 h116 h119 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s16642 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6957 u82 82),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1518 u85 85) u89 89),(R u113 Z2724 113),Z5455⟩,⟨⟨Z378,(R (R Z7240 u74 74) u89 89),Z378,Z378⟩,Z1848,Z3108,(R Z5962 u74 74)⟩,⟨⟨Z694,Z7472,Z694,Z694⟩,(R u112 Z2061 112),Z3525,(R Z6374 u82 82)⟩,⟨⟨(R u83 Z1191 83),(R Z7702 u89 89),(R u83 Z1191 83),(R u83 Z1191 83)⟩,Z2306,Z3870,Z6785⟩⟩,⟨⟨⟨Z185,Z7001,Z185,Z185⟩,(R u32 Z1575 32),(R (R u119 (R Z2834 u115 115) 119) u127 127),(R Z5508 u127 127)⟩,⟨⟨Z475,(R Z7265 u74 74),Z475,Z475⟩,Z1905,Z3181,Z6040⟩,⟨⟨Z772,(R Z7522 u82 82),Z772,Z772⟩,Z2136,Z3620,(R Z6528 u89 89)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7766,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2351 48),(R Z4720 u127 127),(R Z6824 u85 85)⟩⟩,⟨⟨⟨Z262,(R (R Z7174 u74 74) u82 82),Z262,Z262⟩,(R u96 Z1649 96),(R u113 Z2936 113),(R Z5706 u127 127)⟩,⟨⟨Z550,(R Z7315 u82 82),Z550,Z550⟩,Z1950,Z3331,(R (R Z6186 u74 74) u85 85)⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z7545 u82 82),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,Z2203,Z3704,(R Z6714 u74 74)⟩,⟨(R Z1385 u19 19),(R u112 Z2434 112),(R Z5011 u127 127),Z6851⟩⟩,⟨⟨⟨Z320,(R (R (R Z7204 u74 74) u82 82) u89 89),Z320,Z320⟩,Z1749,(R u51 Z3016 51),(R Z5837 u127 127)⟩,⟨⟨Z621,(R Z7409 u82 82),Z621,Z621⟩,(R u119 Z2009 119),Z3449,(R Z6304 u85 85)⟩,⟨⟨Z1101,(R Z7653 u85 85),Z1101,Z1101⟩,Z2238,Z3828,(R Z6754 u74 74)⟩,⟨(R u96 Z1450 96),(R u113 Z2518 113),(R Z5186 u127 127),(R (R Z6906 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R Z6973 u85 85),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,(R u32 Z1531 32),Z2750,Z5476⟩,⟨⟨Z392,(R Z7248 u74 74),Z392,Z392⟩,(R u116 Z1858 116),(R (R Z3130 u53 53) u57 57),(R Z5984 u85 85)⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z7504 u82 82) u85 85),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,Z2083,Z3555,(R Z6398 u82 82)⟩,⟨⟨(R u32 Z1210 32),(R Z7725 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2313,Z3874,(R (R Z6794 u82 82) u85 85)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z7011,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1580 32),(R (R u119 (R Z2839 u115 115) 119) u127 127),(R Z5586 u127 127)⟩,⟨⟨Z512,(R Z7273 u74 74),Z512,Z512⟩,Z1920,Z3193,(R Z6056 u85 85)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7528 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2146,Z3661,Z6584⟩,⟨⟨Z1315,Z7773,Z1315,Z1315⟩,(R u48 Z2363 48),(R Z4812 u127 127),(R Z6829 u89 89)⟩⟩,⟨⟨⟨Z281,(R Z7180 u74 74),Z281,Z281⟩,(R u96 Z1654 96),Z2962,Z5738⟩,⟨⟨(R Z562 u67 67),(R Z7334 u85 85),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1960,Z3339,(R Z6208 u74 74)⟩,⟨⟨(R u83 Z1021 83),(R Z7559 u82 82),(R u83 Z1021 83),(R u83 Z1021 83)⟩,Z2209,Z3725,Z6723⟩,⟨(R u83 Z1404 83),(R u48 Z2465 48),(R Z5056 u127 127),Z6860⟩⟩,⟨⟨⟨Z341,(R (R Z7208 u74 74) u82 82),Z341,Z341⟩,Z1765,Z3041,Z5855⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7427 u85 85),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R u119 Z2019 119),Z3455,Z6332⟩,⟨⟨Z1137,(R Z7665 u85 85),Z1137,Z1137⟩,(R u48 Z2261 48),Z3842,(R Z6759 u74 74)⟩,⟨(R u96 Z1458 96),(R u116 Z2673 116),(R Z5221 u127 127),(R Z6918 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z6984 u89 89),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,(R u32 Z1535 32),Z2768,Z5486⟩,⟨⟨(R u65 Z443 65),(R Z7255 u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1871,(R Z3152 u127 127),Z6000⟩,⟨⟨Z735,(R (R Z7511 u82 82) u85 85),Z735,Z735⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3561,(R Z6460 u85 85)⟩,⟨⟨(R u96 Z1232 96),Z7738,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2337,Z3878,(R Z6798 u82 82)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7043 u74 74),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1606 96),(R Z2866 u52 52),(R Z5649 u127 127)⟩,⟨⟨Z531,(R Z7293 u82 82),Z531,Z531⟩,Z1925,Z3264,Z6100⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7532 u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2170,Z3670,Z6628⟩,⟨⟨Z1333,Z7811,Z1333,Z1333⟩,(R u48 Z2405 48),(R Z4867 u127 127),Z6839⟩⟩,⟨⟨⟨Z293,(R Z7192 u74 74),Z293,Z293⟩,(R u96 Z1658 96),(R Z2994 u114 114),(R Z5746 u127 127)⟩,⟨⟨Z567,Z7376,Z567,Z567⟩,Z1973,Z3394,(R Z6237 u82 82)⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),(R (R Z7634 u85 85) u89 89),(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,Z2226,Z3759,(R Z6731 u74 74)⟩,⟨(R u32 Z1420 32),(R u112 Z2476 112),(R Z5101 u127 127),Z6866⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z7228 u74 74) u85 85),(R Z348 u67 67),(R Z348 u67 67)⟩,(R (R Z1814 u67 67) u115 115),(R (R Z3051 u115 115) u127 127),(R Z5862 u127 127)⟩,⟨⟨Z651,Z7446,Z651,Z651⟩,(R u48 Z2032 48),Z3467,(R (R Z6360 u82 82) u89 89)⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z7688 u89 89),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u112 Z2274 112),Z3860,Z6764⟩,⟨Z1485,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z5267 u127 127),(R (R Z6947 u82 82) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z6993,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,(R u96 Z1559 96),(R Z2785 u114 114),Z5501⟩,⟨⟨Z471,(R Z7260 u74 74),Z471,Z471⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z3157 u127 127),Z6020⟩,⟨⟨Z748,(R (R Z7515 u82 82) u89 89),Z748,Z748⟩,Z2119,Z3613,(R Z6488 u85 85)⟩,⟨⟨(R u96 Z1241 96),Z7747,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2343 u110 110),Z3886,(R Z6804 u82 82)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7086 u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1642 32),(R u113 Z2924 113),(R Z5679 u127 127)⟩,⟨⟨Z541,(R Z7310 u82 82),Z541,Z541⟩,Z1932,(R u112 (R u96 Z3309 96) 112),(R Z6172 u74 74)⟩,⟨⟨(R u2 Z900 2),(R Z7538 u82 82),(R u2 Z900 2),(R u2 Z900 2)⟩,Z2189,Z3697,Z6680⟩,⟨(R (R Z1359 u74 74) u82 82),(R u112 Z2428 112),(R Z4920 u127 127),Z6845⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z7199 u74 74),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u113 (R u65 Z1705 65) 113),Z2999,(R Z5788 u127 127)⟩,⟨⟨(R Z614 u74 74),(R Z7402 u82 82),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1990,Z3437,Z6276⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7645 u85 85),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2232,Z3810,(R Z6749 u74 74)⟩,⟨(R u96 Z1440 96),(R u112 Z2484 112),Z5146,Z6881⟩⟩,⟨⟨⟨Z356,(R (R Z7236 u74 74) u85 85),Z356,Z356⟩,Z1822,(R u116 Z3086 116),(R Z5871 u127 127)⟩,⟨⟨Z666,Z7458,Z666,Z666⟩,(R u48 Z2044 48),Z3519,(R Z6367 u82 82)⟩,⟨⟨Z1151,(R Z7695 u89 89),Z1151,Z1151⟩,(R u112 Z2285 112),Z3864,(R Z6781 u85 85)⟩,⟨(R (R Z1513 u85 85) u89 89),(R u113 Z2712 113),(R Z5362 u127 127),(R Z6951 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z6958 u82 82),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1521 32),Z2734,Z5459⟩,⟨⟨Z379,(R (R Z7241 u74 74) u89 89),Z379,Z379⟩,(R u116 Z1850 116),Z3109,(R Z5964 u74 74)⟩,⟨⟨Z695,(R (R (R Z7501 u82 82) u85 85) u89 89),Z695,Z695⟩,(R u112 Z2065 112),Z3540,(R Z6376 u82 82)⟩,⟨⟨(R u119 (R u83 Z1192 83) 119),(R Z7704 u89 89),(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,Z2308,Z3871,Z6786⟩⟩,⟨⟨⟨Z186,Z7004,Z186,Z186⟩,(R u32 Z1577 32),(R (R u119 (R Z2835 u115 115) 119) u127 127),Z5537⟩,⟨⟨(R u2 Z477 2),(R Z7269 u74 74),(R u2 Z477 2),(R u2 Z477 2)⟩,Z1907,Z3184,Z6044⟩,⟨⟨Z773,(R Z7523 u82 82),Z773,Z773⟩,Z2141,Z3632,(R Z6532 u89 89)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7768,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2360 48),(R Z4732 u127 127),(R Z6826 u85 85)⟩⟩,⟨⟨⟨Z263,(R (R Z7176 u74 74) u85 85),Z263,Z263⟩,(R u96 Z1650 96),Z2946,(R Z5707 u127 127)⟩,⟨⟨Z551,(R Z7318 u82 82),Z551,Z551⟩,Z1954,Z3333,(R (R Z6188 u74 74) u85 85)⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R Z7547 u82 82),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,Z2204,Z3706,(R Z6717 u82 82)⟩,⟨(R u83 Z1394 83),(R u112 Z2436 112),(R Z5046 u127 127),Z6853⟩⟩,⟨⟨⟨Z329,(R (R Z7205 u74 74) u82 82),Z329,Z329⟩,(R (R Z1761 u66 66) u114 114),Z3018,(R Z5849 u127 127)⟩,⟨⟨Z622,(R Z7410 u82 82),Z622,Z622⟩,Z2014,Z3451,(R Z6308 u89 89)⟩,⟨⟨Z1102,(R Z7655 u85 85),Z1102,Z1102⟩,(R u48 Z2248 48),Z3829,(R Z6755 u74 74)⟩,⟨(R u96 Z1452 96),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z5189 u127 127),(R Z6907 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z6975 u85 85),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,(R u32 Z1532 32),Z2754,Z5478⟩,⟨⟨Z403,(R Z7249 u74 74),Z403,Z403⟩,(R u116 Z1860 116),(R (R Z3131 u53 53) u57 57),(R Z5988 u89 89)⟩,⟨⟨(R Z721 u110 110),(R (R Z7505 u82 82) u85 85),(R Z721 u110 110),(R Z721 u110 110)⟩,Z2084,Z3557,(R Z6400 u82 82)⟩,⟨⟨(R u32 Z1218 32),Z7733,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2314,Z3875,(R (R Z6795 u82 82) u89 89)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z7015,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1581 32),Z2840,(R Z5597 u127 127)⟩,⟨⟨Z518,(R Z7276 u74 74),Z518,Z518⟩,Z1922,(R Z3208 u110 110),Z6072⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7529 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2159,Z3665,Z6596⟩,⟨⟨Z1316,Z7801,Z1316,Z1316⟩,(R u48 Z2364 48),(R Z4848 u127 127),(R Z6830 u89 89)⟩⟩,⟨⟨⟨Z282,(R (R Z7188 u74 74) u82 82),Z282,Z282⟩,(R u96 Z1655 96),Z2965,Z5741⟩,⟨⟨(R Z563 u67 67),(R Z7335 u85 85),(R Z563 u67 67),(R Z563 u67 67)⟩,Z1969,Z3341,(R Z6216 u74 74)⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),(R Z7564 u82 82),(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,Z2217,Z3733,Z6724⟩,⟨(R u83 Z1406 83),(R u48 Z2471 48),(R Z5072 u127 127),Z6861⟩⟩,⟨⟨⟨Z342,(R (R Z7212 u74 74) u82 82),Z342,Z342⟩,(R u51 Z1782 51),(R (R Z3046 u115 115) u127 127),(R Z5856 u127 127)⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7434 u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u119 Z2020 119),Z3456,Z6344⟩,⟨⟨Z1141,(R Z7671 u85 85),Z1141,Z1141⟩,Z2266,Z3854,(R Z6761 u74 74)⟩,⟨Z1466,(R u116 Z2674 116),Z5247,(R Z6934 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z6990 u89 89),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,(R u96 Z1549 96),(R Z2781 u114 114),(R Z5487 u127 127)⟩,⟨⟨(R u65 Z447 65),(R Z7256 u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1892 u33 33) u53 53),(R Z3153 u127 127),Z6002⟩,⟨⟨Z737,(R (R Z7512 u82 82) u89 89),Z737,Z737⟩,Z2110,Z3566,(R Z6468 u85 85)⟩,⟨⟨(R u96 Z1235 96),Z7739,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2339,Z3879,(R Z6799 u82 82)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7068 u82 82),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1629 32),(R u119 (R u116 Z2867 116) 119),(R Z5652 u127 127)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z7297,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1929,(R u48 (R u32 Z3274 32) 48),(R Z6104 u74 74)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7534 u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R Z2184 u74 74) u110 110),Z3672,Z6636⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z7825,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u48 Z2407 48),(R Z4900 u127 127),Z6840⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z7193 u74 74),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u113 (R u65 Z1695 65) 113),(R Z2996 u114 114),(R Z5749 u127 127)⟩,⟨⟨Z588,(R (R Z7399 u82 82) u85 85),Z588,Z588⟩,(R Z1974 u110 110),Z3397,(R Z6248 u85 85)⟩,⟨⟨Z1044,(R (R Z7641 u85 85) u89 89),Z1044,Z1044⟩,Z2229,Z3760,Z6733⟩,⟨(R u32 Z1426 32),(R u112 Z2481 112),(R Z5114 u127 127),Z6867⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z7229 u74 74) u85 85),(R Z349 u67 67),(R Z349 u67 67)⟩,(R (R Z1815 u67 67) u115 115),Z3075,(R Z5865 u127 127)⟩,⟨⟨Z652,Z7448,Z652,Z652⟩,(R u48 Z2035 48),Z3488,(R Z6362 u82 82)⟩,⟨⟨(R Z1145 u85 85),(R Z7689 u89 89),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u112 Z2275 112),Z3861,(R Z6765 u82 82)⟩,⟨Z1486,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z5306 u127 127),(R (R Z6948 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6996,Z141,Z141⟩,(R u96 Z1560 96),(R Z2786 u114 114),(R Z5502 u127 127)⟩,⟨⟨Z472,(R Z7262 u74 74),Z472,Z472⟩,Z1899,Z3158,Z6024⟩,⟨⟨Z749,(R (R Z7517 u82 82) u89 89),Z749,Z749⟩,Z2133,Z3614,(R Z6492 u85 85)⟩,⟨⟨(R u96 Z1244 96),Z7751,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2344 u110 110),Z4320,(R Z6805 u82 82)⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z7110 u85 85),(R Z244 u85 85),(R Z244 u85 85)⟩,(R u96 Z1643 96),(R u113 Z2927 113),(R Z5692 u127 127)⟩,⟨⟨Z542,(R Z7311 u82 82),Z542,Z542⟩,Z1934,(R u112 (R u96 Z3310 96) 112),(R Z6176 u74 74)⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7539 u82 82),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z2192,Z3699,Z6684⟩,⟨Z1360,(R u112 Z2429 112),(R Z4965 u127 127),Z6847⟩⟩,⟨⟨⟨Z300,(R Z7200 u74 74),Z300,Z300⟩,Z1712,Z3005,(R Z5813 u127 127)⟩,⟨⟨Z616,(R Z7403 u82 82),Z616,Z616⟩,Z1999,Z3445,Z6284⟩,⟨⟨Z1095,(R Z7650 u85 85),Z1095,Z1095⟩,Z2235,Z3813,(R (R Z6750 u74 74) u82 82)⟩,⟨(R u96 Z1444 96),(R u112 (R Z2487 u110 110) 112),(R Z5147 u127 127),Z6882⟩⟩,⟨⟨⟨Z359,(R (R Z7237 u74 74) u85 85),Z359,Z359⟩,Z1845,(R u116 Z3093 116),(R Z5872 u127 127)⟩,⟨⟨Z669,Z7460,Z669,Z669⟩,(R u48 Z2047 48),Z3521,(R Z6368 u82 82)⟩,⟨⟨(R (R Z1173 u19 19) u55 55),(R Z7696 u89 89),(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,(R u112 Z2286 112),Z3866,(R Z6782 u89 89)⟩,⟨(R (R Z1514 u85 85) u89 89),(R u113 Z2713 113),(R Z5414 u127 127),(R Z6952 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R Z6971 u85 85) u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,(R u32 Z1523 32),Z2748,Z5462⟩,⟨⟨Z380,(R (R Z7246 u74 74) u89 89),Z380,Z380⟩,(R u116 Z1852 116),Z3115,(R Z5974 u82 82)⟩,⟨⟨Z697,(R (R Z7502 u82 82) u85 85),Z697,Z697⟩,(R u112 Z2067 112),Z3543,(R Z6384 u82 82)⟩,⟨⟨(R u119 (R u83 Z1193 83) 119),(R Z7709 u89 89),(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,Z2310,Z3872,Z6791⟩⟩,⟨⟨⟨Z187,Z7006,Z187,Z187⟩,(R u32 Z1578 32),(R u119 (R Z2836 u115 115) 119),(R Z5541 u127 127)⟩,⟨⟨Z478,(R Z7270 u74 74),Z478,Z478⟩,Z1911,Z3189,(R Z6046 u82 82)⟩,⟨⟨Z774,(R Z7524 u82 82),Z774,Z774⟩,Z2144,Z3635,Z6552⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7769,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2361 48),(R Z4750 u127 127),(R Z6827 u85 85)⟩⟩,⟨⟨⟨Z267,(R (R Z7177 u74 74) u89 89),Z267,Z267⟩,(R u96 Z1651 96),Z2958,Z5727⟩,⟨⟨Z554,(R Z7319 u82 82),Z554,Z554⟩,Z1956,Z3335,(R (R Z6192 u74 74) u89 89)⟩,⟨⟨Z989,(R Z7550 u82 82),Z989,Z989⟩,Z2205,Z3708,Z6721⟩,⟨(R u83 Z1395 83),(R u48 Z2457 48),(R Z5053 u127 127),Z6856⟩⟩,⟨⟨⟨Z330,(R (R Z7206 u74 74) u82 82),Z330,Z330⟩,(R (R Z1762 u66 66) u114 114),(R u51 Z3019 51),(R Z5851 u127 127)⟩,⟨⟨Z628,(R Z7424 u85 85),Z628,Z628⟩,(R u119 Z2015 119),Z3452,Z6320⟩,⟨⟨Z1105,(R Z7659 u85 85),Z1105,Z1105⟩,(R u48 Z2254 48),Z3830,(R Z6756 u74 74)⟩,⟨(R u96 Z1456 96),(R u51 (R u49 Z2589 49) 51),(R Z5191 u127 127),(R Z6915 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z6981 u85 85),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,(R u32 Z1533 32),(R (R Z2756 u50 50) u53 53),(R Z5480 u127 127)⟩,⟨⟨Z404,(R Z7250 u74 74),Z404,Z404⟩,(R u116 Z1863 116),Z3137,Z5992⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z7507 u82 82) u85 85),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3559,(R (R Z6450 u85 85) u89 89)⟩,⟨⟨(R u32 Z1219 32),Z7734,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2315,Z3876,(R Z6796 u82 82)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z7017,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1603 96),(R (R Z2862 u52 52) u55 55),Z5606⟩,⟨⟨Z519,(R Z7277 u74 74),Z519,Z519⟩,Z1923,(R Z3210 u110 110),Z6076⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7530 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2162,Z3666,Z6604⟩,⟨⟨Z1317,Z7802,Z1317,Z1317⟩,(R u48 Z2402 48),Z4854,(R Z6831 u89 89)⟩⟩,⟨⟨⟨Z288,(R (R Z7190 u74 74) u85 85),Z288,Z288⟩,(R u96 Z1656 96),(R (R Z2971 u50 50) u57 57),(R Z5742 u127 127)⟩,⟨⟨(R Z564 u67 67),(R Z7344 u89 89),(R Z564 u67 67),(R Z564 u67 67)⟩,(R Z1971 u110 110),Z3392,(R Z6224 u74 74)⟩,⟨⟨(R u83 Z1023 83),(R Z7566 u82 82),(R u83 Z1023 83),(R u83 Z1023 83)⟩,Z2223,Z3756,Z6726⟩,⟨(R Z1409 u89 89),(R u112 Z2474 112),Z5091,Z6862⟩⟩,⟨⟨⟨Z346,(R (R Z7213 u74 74) u82 82),Z346,Z346⟩,(R (R Z1787 u3 3) u33 33),(R (R Z3047 u115 115) u127 127),(R Z5859 u127 127)⟩,⟨⟨Z645,(R Z7435 u89 89),Z645,Z645⟩,(R u119 Z2022 119),Z3460,Z6348⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7672 u85 85),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u112 Z2269 112),Z3858,(R Z6762 u74 74)⟩,⟨Z1483,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z5257 u127 127),(R Z6935 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z6991 u89 89),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,(R u96 Z1556 96),(R Z2782 u114 114),(R Z5493 u127 127)⟩,⟨⟨(R u65 Z450 65),(R Z7257 u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z3154 u127 127),Z6004⟩,⟨⟨Z739,(R (R Z7513 u82 82) u89 89),Z739,Z739⟩,Z2113,Z3572,(R Z6476 u85 85)⟩,⟨⟨(R u96 Z1236 96),Z7740,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2341,Z3880,(R Z6801 u82 82)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7083 u82 82) u85 85),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1633 32),(R u119 (R u116 Z2872 116) 119),(R Z5662 u127 127)⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7308 u82 82) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1930,(R u48 (R u32 Z3280 32) 48),(R Z6116 u82 82)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7536 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z2185 u74 74) u110 110),Z3675,Z6648⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z7826,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2408 48),(R Z4902 u127 127),Z6841⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z7194 u74 74),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2997 u114 114),(R Z5752 u127 127)⟩,⟨⟨Z590,(R (R Z7400 u82 82) u89 89),Z590,Z590⟩,(R Z1976 u110 110),Z3424,Z6260⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7643 u85 85),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2230,Z3763,(R Z6734 u82 82)⟩,⟨(R u32 Z1431 32),(R u112 Z2482 112),(R Z5126 u127 127),Z6868⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z7230 u74 74) u85 85),(R Z352 u67 67),(R Z352 u67 67)⟩,(R (R Z1817 u67 67) u115 115),(R Z3078 u52 52),(R Z5868 u127 127)⟩,⟨⟨Z657,Z7451,Z657,Z657⟩,(R u48 Z2038 48),Z3493,(R Z6364 u82 82)⟩,⟨⟨(R Z1147 u82 82),(R Z7690 u89 89),(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u112 Z2279 112),Z3862,Z6769⟩,⟨Z1502,(R u116 (R Z2679 u115 115) 116),(R Z5309 u127 127),(R Z6949 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6999,Z158,Z158⟩,(R u96 Z1561 96),(R u119 Z2823 119),(R Z5505 u127 127)⟩,⟨⟨(R u2 Z473 2),(R Z7263 u74 74),(R u2 Z473 2),(R u2 Z473 2)⟩,Z1900,Z3163,Z6028⟩,⟨⟨Z761,(R (R Z7520 u82 82) u89 89),Z761,Z761⟩,Z2134,Z3615,(R Z6516 u89 89)⟩,⟨⟨(R u96 Z1245 96),Z7753,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2345 u110 110),(R Z4512 u127 127),(R (R Z6818 u85 85) u89 89)⟩⟩,⟨⟨⟨Z247,Z7142,Z247,Z247⟩,(R u96 Z1646 96),(R u113 Z2930 113),(R Z5697 u127 127)⟩,⟨⟨Z545,(R Z7312 u82 82),Z545,Z545⟩,Z1937,Z3324,(R (R Z6178 u74 74) u82 82)⟩,⟨⟨(R u83 Z967 83),(R Z7541 u82 82),(R u83 Z967 83),(R u83 Z967 83)⟩,Z2200,Z3701,Z6688⟩,⟨Z1373,(R u112 Z2431 112),(R Z5001 u127 127),Z6848⟩⟩,⟨⟨⟨Z308,(R Z7201 u74 74),Z308,Z308⟩,(R u2 Z1725 2),(R u51 Z3007 51),(R Z5816 u127 127)⟩,⟨⟨(R Z617 u74 74),(R Z7404 u82 82),(R Z617 u74 74),(R Z617 u74 74)⟩,Z2004,Z3446,Z6288⟩,⟨⟨Z1096,(R Z7651 u85 85),Z1096,Z1096⟩,Z2236,Z3823,(R (R Z6752 u74 74) u85 85)⟩,⟨(R u96 Z1445 96),(R u113 Z2515 113),(R Z5177 u127 127),(R Z6887 u82 82)⟩⟩,⟨⟨⟨Z366,(R (R Z7238 u74 74) u89 89),Z366,Z366⟩,Z1846,Z3101,Z5956⟩,⟨⟨Z671,Z7461,Z671,Z671⟩,(R u48 Z2050 48),Z3522,(R Z6370 u82 82)⟩,⟨⟨(R u83 Z1180 83),(R Z7698 u89 89),(R u83 Z1180 83),(R u83 Z1180 83)⟩,(R u112 Z2287 112),Z3868,Z6783⟩,⟨(R Z1516 u85 85),(R u119 (R u113 Z2718 113) 119),(R Z5417 u127 127),(R Z6954 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z6972 u85 85),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,(R u32 Z1530 32),Z2749,(R Z5463 u127 127)⟩,⟨⟨Z391,(R (R Z7247 u74 74) u89 89),Z391,Z391⟩,(R u116 Z1854 116),Z3121,(R Z5976 u82 82)⟩,⟨⟨Z705,(R (R Z7503 u82 82) u85 85),Z705,Z705⟩,(R u112 Z2071 112),Z3553,(R Z6396 u82 82)⟩,⟨⟨(R u32 Z1203 32),(R Z7716 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2312,Z3873,Z6792⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z7008,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1579 32),(R (R u119 (R Z2838 u115 115) 119) u127 127),(R Z5580 u127 127)⟩,⟨⟨(R u2 Z479 2),(R Z7271 u74 74),(R u2 Z479 2),(R u2 Z479 2)⟩,Z1919,Z3191,(R Z6048 u82 82)⟩,⟨⟨Z775,(R Z7526 u82 82),Z775,Z775⟩,Z2145,Z3644,Z6576⟩,⟨⟨Z1307,Z7771,Z1307,Z1307⟩,(R u48 Z2362 48),(R Z4767 u127 127),(R Z6828 u85 85)⟩⟩,⟨⟨⟨Z277,(R Z7178 u74 74),Z277,Z277⟩,(R u96 Z1653 96),Z2959,(R Z5731 u127 127)⟩,⟨⟨(R Z560 u67 67),(R Z7333 u85 85),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1957,Z3337,(R Z6194 u74 74)⟩,⟨⟨(R (R Z1014 u19 19) u52 52),(R Z7551 u82 82),(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,Z2208,Z3710,Z6722⟩,⟨(R u83 Z1403 83),(R u48 Z2462 48),(R Z5055 u127 127),Z6858⟩⟩,⟨⟨⟨Z336,(R (R Z7207 u74 74) u82 82),Z336,Z336⟩,(R (R Z1763 u66 66) u114 114),Z3035,(R Z5852 u127 127)⟩,⟨⟨Z634,(R Z7425 u85 85),Z634,Z634⟩,Z2016,Z3454,Z6324⟩,⟨⟨Z1114,(R Z7660 u85 85),Z1114,Z1114⟩,(R u48 Z2259 48),Z3831,(R Z6757 u74 74)⟩,⟨(R u96 Z1457 96),(R (R (R u51 (R Z2600 u19 19) 51) u52 52) u55 55),(R Z5192 u127 127),(R Z6916 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z6983 u89 89),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,(R u32 Z1534 32),(R (R Z2757 u50 50) u53 53),Z5484⟩,⟨⟨Z405,(R Z7252 u74 74),Z405,Z405⟩,Z1866,Z3151,Z5996⟩,⟨⟨Z724,(R (R Z7510 u82 82) u85 85),Z724,Z724⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3560,(R (R Z6452 u85 85) u89 89)⟩,⟨⟨(R u32 Z1221 32),Z7736,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2319,Z3877,(R Z6797 u82 82)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7039 u74 74) u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1604 96),(R (R Z2865 u52 52) u55 55),(R Z5624 u127 127)⟩,⟨⟨Z522,(R Z7285 u74 74),Z522,Z522⟩,Z1924,(R Z3236 u55 55),Z6084⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7531 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2164,Z3668,Z6612⟩,⟨⟨Z1327,Z7810,Z1327,Z1327⟩,(R u48 Z2403 48),(R Z4858 u127 127),(R Z6836 u89 89)⟩⟩,⟨⟨⟨Z289,(R (R Z7191 u74 74) u89 89),Z289,Z289⟩,(R u96 Z1657 96),(R Z2993 u114 114),Z5744⟩,⟨⟨Z565,Z7367,Z565,Z565⟩,(R Z1972 u110 110),Z3393,Z6236⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),(R (R Z7633 u85 85) u89 89),(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,Z2224,Z3758,Z6729⟩,⟨(R u32 Z1414 32),(R u112 Z2475 112),Z5100,Z6864⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z7214 u74 74) u82 82),(R Z347 u67 67),(R Z347 u67 67)⟩,Z1796,(R (R Z3050 u115 115) u127 127),(R Z5861 u127 127)⟩,⟨⟨Z650,Z7444,Z650,Z650⟩,Z2025,Z3462,(R (R Z6356 u82 82) u85 85)⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7687 u85 85),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u112 Z2273 112),Z3859,(R Z6763 u74 74)⟩,⟨Z1484,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5265,Z6945⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z6992,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,(R u96 Z1558 96),(R Z2783 u114 114),(R Z5498 u127 127)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z7258 u74 74),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z3155 u127 127),Z6012⟩,⟨⟨Z747,(R (R Z7514 u82 82) u89 89),Z747,Z747⟩,Z2116,Z3579,(R Z6484 u85 85)⟩,⟨⟨(R u96 Z1238 96),Z7741,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2342 u110 110),Z3881,(R Z6803 u82 82)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7085 u82 82),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1636 32),(R u113 Z2921 113),(R Z5671 u127 127)⟩,⟨⟨Z539,(R (R Z7309 u82 82) u89 89),Z539,Z539⟩,Z1931,(R u112 (R u96 Z3306 96) 112),Z6152⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7537 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z2188 u74 74) u110 110),Z3680,Z6652⟩,⟨(R (R Z1356 u74 74) u89 89),(R u48 Z2409 48),(R Z4903 u127 127),Z6843⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z7197 u74 74),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2998 u114 114),(R Z5785 u127 127)⟩,⟨⟨Z591,(R Z7401 u82 82),Z591,Z591⟩,Z1977,Z3433,Z6268⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7644 u85 85),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2231,Z3787,(R Z6748 u74 74)⟩,⟨(R u32 Z1432 32),(R u112 Z2483 112),(R Z5137 u127 127),Z6875⟩⟩,⟨⟨⟨Z354,(R (R Z7231 u74 74) u85 85),Z354,Z354⟩,Z1818,(R u116 Z3080 116),(R Z5870 u127 127)⟩,⟨⟨Z665,Z7452,Z665,Z665⟩,(R u48 Z2039 48),Z3510,(R Z6366 u82 82)⟩,⟨⟨Z1148,(R Z7692 u89 89),Z1148,Z1148⟩,(R u112 Z2281 112),Z3863,(R Z6779 u82 82)⟩,⟨Z1508,(R u119 (R u113 Z2708 113) 119),(R Z5312 u127 127),(R Z6950 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z159,Z7000,Z159,Z159⟩,(R u32 Z1573 32),(R u119 Z2829 119),(R Z5507 u127 127)⟩,⟨⟨(R u2 Z474 2),(R Z7264 u74 74),(R u2 Z474 2),(R u2 Z474 2)⟩,Z1901,Z3180,(R Z6036 u74 74)⟩,⟨⟨Z764,(R (R Z7521 u82 82) u89 89),Z764,Z764⟩,Z2135,Z3618,(R Z6524 u89 89)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z7761,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R Z2346 u110 110),Z4556,(R Z6821 u85 85)⟩⟩,⟨⟨⟨Z261,Z7153,Z261,Z261⟩,(R u96 Z1647 96),(R u113 Z2933 113),(R Z5704 u127 127)⟩,⟨⟨Z548,(R Z7313 u82 82),Z548,Z548⟩,Z1946,Z3328,(R (R Z6180 u74 74) u82 82)⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z7544 u82 82),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,Z2201,Z3703,Z6708⟩,⟨Z1376,(R u112 Z2432 112),Z5007,Z6849⟩⟩,⟨⟨⟨Z309,(R (R (R Z7203 u74 74) u82 82) u85 85),Z309,Z309⟩,(R (R Z1733 u33 33) u50 50),Z3009,(R Z5834 u127 127)⟩,⟨⟨Z618,(R Z7406 u82 82),Z618,Z618⟩,(R u119 Z2006 119),Z3447,(R Z6296 u82 82)⟩,⟨⟨Z1100,(R Z7652 u85 85),Z1100,Z1100⟩,Z2237,Z3827,(R (R Z6753 u74 74) u89 89)⟩,⟨(R u96 Z1446 96),(R u113 Z2516 113),(R Z5182 u127 127),(R (R Z6903 u74 74) u82 82)⟩⟩,⟨⟨⟨Z377,(R (R Z7239 u74 74) u89 89),Z377,Z377⟩,(R u116 Z1847 116),Z3105,Z5960⟩,⟨⟨Z676,Z7469,Z676,Z676⟩,(R u112 Z2058 112),Z3524,(R Z6372 u82 82)⟩,⟨⟨(R u119 (R u83 Z1181 83) 119),(R Z7700 u89 89),(R u119 (R u83 Z1181 83) 119),(R u119 (R u83 Z1181 83) 119)⟩,Z2295,Z3869,Z6784⟩,⟨(R (R Z1517 u85 85) u89 89),(R u119 (R u113 Z2719 113) 119),(R Z5453 u127 127),(R Z6956 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16642 ok16642)
