import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s28332 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 783712100156727324) (lf 286731) (lf 286731)) (node (lf 7583703087) (lf 9371927859933582409756) (lf 7583703087) (lf 7583703087)) (node (lf 134155184283858) (lf 747686057956655112) (lf 134155184283858) (lf 134155184283858)) (node (lf 69827377979451) (lf 108861046964236) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10671497359) (lf 1135002771930857507) (lf 10671497359) (lf 10671497359)) (node (lf 12819325083) (lf 7896107275837910876200) (lf 12819325083) (lf 12819325083)) (node (lf 6241869909) (lf 10805755926) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 10334978068) (lf 3293449) (lf 3293449))) (node (node (lf 102815008792731) (lf 1144030862041055299) (lf 102815008792731) (lf 102815008792731)) (node (lf 614467) (lf 7896026217641687826484) (lf 614467) (lf 614467)) (node (lf 134155989721252) (lf 2105412) (lf 134155989721252) (lf 134155989721252)) (node (lf 3293509) (lf 7305658335394219212826) (lf 3293509) (lf 3293509))) (node (node (lf 125356406538405) (lf 7895918115857467949080) (lf 125356406538405) (lf 125356406538405)) (node (lf 120960038027404) (lf 9372062992111659581512) (lf 120960038027404) (lf 120960038027404)) (node (lf 66528305913909) (lf 8559928836122088685576) (lf 66528305913909) (lf 66528305913909)) (node (lf 3309943) (lf 137452510462026) (lf 3309943) (lf 3309943)))) (node (node (node (lf 40133852274697) (lf 927828389891956766) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987297813) (lf 7896017198347805163550) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 725164211797442572) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615677) (lf 9002902897670079692812) (lf 8389615677) (lf 8389615677))) (node (node (lf 114910844559497) (lf 1144014369366392867) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685107373) (lf 8855419032465845207080) (lf 12685107373) (lf 12685107373)) (node (lf 16980353181) (lf 738678859909857306) (lf 16980353181) (lf 16980353181)) (node (lf 3293461) (lf 16509747220) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280076) (lf 1117024657037197379) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 9371864823832450269238) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 115459526115396) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293515) (lf 8560181047596826542106) (lf 3293515) (lf 3293515))) (node (node (lf 57727112241189) (lf 9298239960631389061144) (lf 57727112241189) (lf 57727112241189)) (node (lf 999913480378728590) (lf 9372081008709192351820) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9150688575524852891828) (lf 90169080578056) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3441021) (lf 1044950569250865220) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1812062219) (lf 927833887449874467) (lf 1812062219) (lf 1812062219)) (node (lf 135802102669479) (lf 8855355976573503766558) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 1157516373229092878) (lf 8120901705) (lf 8120901705)) (node (lf 1153061709118619870) (lf 6125012664882062114830) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 47832447049751) (lf 1080973869248479267) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 7600869301964008489006) (lf 8523341855) (lf 8523341855)) (node (lf 17114587343) (lf 11006148641) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 84672461881366) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550798358) (lf 7895918111459421437968) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128107668906183) (lf 9150485882748046737466) (lf 128107668906183) (lf 128107668906183)) (node (lf 7583932461) (lf 1157562556476244038) (lf 7583932461) (lf 7583932461)) (node (lf 3375457) (lf 7748524313849688014884) (lf 3375457) (lf 3375457))) (node (node (lf 128104447385737) (lf 6862945485923151052828) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432137) (lf 9298239993616737894484) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 7748524298456525225992) (lf 136905775308983) (lf 136905775308983)) (lf 819734300642795536))) (node (node (node (lf 112160656195725) (lf 1080958476085649452) (lf 112160656195725) (lf 112160656195725)) (node (lf 8120639529) (lf 7600842277067709333544) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694811) (lf 88521021014036) (lf 67626072694811) (lf 67626072694811)) (node (lf 3195139) (lf 909805195021025294) (lf 3195139) (lf 3195139))) (node (node (lf 972865490711134344) (lf 963883575726948419) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564849) (lf 8855364992568851546158) (lf 1564849) (lf 1564849)) (node (lf 1810593) (lf 11141128230) (lf 1810593) (lf 1810593)) (node (lf 3424565) (lf 1098960780235669526) (lf 3424565) (lf 3424565))) (node (node (lf 1319069) (lf 7896134284241535614992) (lf 1319069) (lf 1319069)) (node (lf 12175256455500754599946) (lf 9298140900131284402234) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 925777) (lf 1157560360539963508) (lf 925777) (lf 925777)) (node (lf 3342697) (lf 13556596804) (lf 3342697) (lf 3342697))) (node (node (lf 11879686309) (lf 9150422815860589019164) (lf 11879686309) (lf 11879686309)) (node (lf 133055538430163) (lf 9372081028500401651824) (lf 133055538430163) (lf 133055538430163)) (node (lf 113643749955257345633878072) (lf 945832893064839180) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 810731499300347928)))) (node (node (node (node (lf 1237129) (lf 1080949679992365084) (lf 1237129) (lf 1237129)) (node (lf 7583703081) (lf 6715371534432717832222) (lf 7583703081) (lf 7583703081)) (node (lf 52232641470535) (lf 141296371531784) (lf 52232641470535) (lf 52232641470535)) (node (lf 1702429936633724986) (lf 134149814779916) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 11745353871) (lf 819754091852234787) (lf 11745353871) (lf 11745353871)) (node (lf 1548349) (lf 9371846801737359360040) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1157533965952270358) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 1044919782924828692) (lf 3293453) (lf 3293453))) (node (node (lf 119857371906203) (lf 1117010363385823299) (lf 119857371906203) (lf 119857371906203)) (node (lf 1459208065542299714) (lf 9371864822732938641460) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 16577781959) (lf 17248632906) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 111061009776666) (lf 3227975) (lf 3227975))) (node (node (lf 1324083581899038754) (lf 7379454317788934766616) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5302214727) (lf 9150512914241415659596) (lf 5302214727) (lf 5302214727)) (node (lf 1675407238955171892) (lf 945830694041583624) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3449251) (lf 137453047332946) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989886728896521) (lf 981871586225709086) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 134702859460773) (lf 8043600158137004769310) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571270) (lf 88520081833996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606975708) (lf 9002956940865608237068) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7674638256168252850312) (lf 963872580610506787) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091061) (lf 9372062974519473537064) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 17248239642) (lf 6376054863) (lf 6376054863)) (node (lf 3326231) (lf 137447141310484) (lf 3326231) (lf 3326231))) (node (node (lf 8117414157133615939724) (lf 1144046255204073539) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503843527) (lf 9371900852629469298742) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803273) (lf 141303619682372) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195219) (lf 9003056027753991962650) (lf 3195219) (lf 3195219))) (node (node (lf 89464347826477860678582280) (lf 6641539521041959993372) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436465225) (lf 9150548944137946316878) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511255) (lf 9076545756577952743432) (lf 69827109511255) (lf 69827109511255)) (node (lf 3383707) (lf 1108013059601662020) (lf 3383707) (lf 3383707)))) (node (node (node (lf 15944059559947) (lf 1080956277062393896) (lf 15944059559947) (lf 15944059559947)) (node (lf 855785096552431766) (lf 9150512888952648220702) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384969) (lf 141296774184974) (lf 14564384969) (lf 14564384969)) (node (lf 1153061708849987774) (lf 8559982882616152113166) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 118208171548823) (lf 1144024264971190307) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325179) (lf 9150404811357684154414) (lf 17114325179) (lf 17114325179)) (node (lf 761945) (lf 90170758561828) (lf 761945) (lf 761945)) (node (lf 3227941) (lf 91269531746326) (lf 3227941) (lf 3227941))) (node (node (lf 105014032031895) (lf 7895963147455695224848) (lf 105014032031895) (lf 105014032031895)) (node (lf 1044953874766045382) (lf 8043708259921224646714) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 200118633070636) (lf 1157560357721391178) (lf 200118633070636) (lf 200118633070636)) (node (lf 3490145) (lf 115459861659686) (lf 3490145) (lf 3490145))) (node (node (lf 8560118005452542083208) (lf 6862972507520915324956) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027399313) (lf 9298140915524447191126) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 9003056017858387312648) (lf 140204310192311) (lf 140204310192311)) (lf 927820693310300176))) (node (node (node (lf 25839664226315) (lf 1144008871808360492) (lf 25839664226315) (lf 25839664226315)) (node (lf 12416639129) (lf 7600878305864728363048) (lf 12416639129) (lf 12416639129)) (node (lf 121510733373595) (lf 2105364) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 1107963581578117134) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1080977167783411779) (lf 1269787) (lf 1269787)) (node (lf 1548465) (lf 9150539919346505515054) (lf 1548465) (lf 1548465)) (node (lf 2105553) (lf 1157533967026012198) (lf 2105553) (lf 2105553)) (node (lf 3350935) (lf 6125057707475405668378) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 14631403723) (lf 9372026955618059157562) (lf 14631403723) (lf 14631403723)) (node (lf 140753663295664) (lf 5239505895649074839560) (lf 140753663295664) (lf 140753663295664)) (node (lf 3309933) (lf 16509747268) (lf 3309933) (lf 3309933))) (node (node (lf 12684992653) (lf 7822320292945868685340) (lf 12684992653) (lf 12684992653)) (node (lf 46734814781461) (lf 17247535137) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456473) (lf 9076473701182937939980) (lf 136905775456473) (lf 136905775456473)) (lf 900803493190197272)))) (node (node (node (node (lf 1368207) (lf 783713199668355102) (lf 1368207) (lf 1368207)) (node (lf 11879702673) (lf 6862963501421172195358) (lf 11879702673) (lf 11879702673)) (node (lf 65426780905495) (lf 945844441561317384) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663513306) (lf 909804095509397516) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1187857) (lf 927841584031383587) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 7896134297435675148328) (lf 8389107771) (lf 8389107771)) (node (lf 14832853205) (lf 1044923634303172630) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 945847186716147732) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 1144031961552699459) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 9372026952319524274228) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 17248878696) (lf 1908841) (lf 1908841)) (node (lf 3375433) (lf 135250265948186) (lf 3375433) (lf 3375433))) (node (node (lf 11745435815) (lf 7379517368183718068248) (lf 11745435815) (lf 11745435815)) (node (lf 100948774286038799349235726) (lf 8855401037858544992332) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028021) (lf 1125974681820758024) (lf 139104933028021) (lf 139104933028021)) (node (lf 3187075) (lf 137455329034356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13490266249) (lf 1134993975837745182) (lf 13490266249) (lf 13490266249)) (node (lf 134152768102564) (lf 9150422816960100646942) (lf 134152768102564) (lf 134152768102564)) (node (lf 9076798001593970114710) (lf 1157540562351046668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204125884) (lf 945833992576466958) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 46732801155093) (lf 1080966172667043898) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 7822320301741961707564) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 1157533966220705818) (lf 8523603999) (lf 8523603999)) (node (lf 3490073) (lf 1126008766681628692) (lf 3490073) (lf 3490073))) (node (node (lf 34636696870935) (lf 1144052852273938499) (lf 34636696870935) (lf 34636696870935)) (node (lf 57729259987013) (lf 8855419040162426601526) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 1157536168196784198) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342675) (lf 108862657576996) (lf 3342675) (lf 3342675))) (node (node (lf 92919941079177) (lf 7526983236581629083676) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448785) (lf 9298140911126400680014) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537923154006) (lf 115457848393736) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 702640709056036880) (lf 1126035154961088580) (lf 702640709056036880) (lf 702640709056036880)))) (node (node (node (lf 42333143965709) (lf 783720897659125804) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 8855419026968287068190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1157540562485264398) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 108861181181966) (lf 1056889) (lf 1056889))) (node (node (lf 14429905047) (lf 963882476215304259) (lf 14429905047) (lf 14429905047)) (node (lf 12819226783) (lf 7600959373956556062766) (lf 12819226783) (lf 12819226783)) (node (lf 1827037) (lf 1044925284308811812) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 111060741341206) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627843104910) (lf 9150404794865009737744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443769480) (lf 8043735281518988918842) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7583948847) (lf 1108000967859552338) (lf 7583948847) (lf 7583948847)) (node (lf 3195235) (lf 137450094542886) (lf 3195235) (lf 3195235))) (node (node (lf 12483674284) (lf 7896026204447548293148) (lf 12483674284) (lf 12483674284)) (node (lf 1522266157712302146) (lf 9372026971011221946454) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9372063017957968232630) (lf 639588117464072204) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1080943082922598416))) (node (node (node (lf 43433863553039) (lf 900815587818102830) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 9371765736944066543656) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855819) (lf 141300800765972) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326211) (lf 8560181040999756775438) (lf 3326211) (lf 3326211))) (node (node (lf 32437539397643) (lf 1144027563506122787) (lf 32437539397643) (lf 32437539397643)) (node (lf 1515681) (lf 9371909855430677545006) (lf 1515681) (lf 1515681)) (node (lf 23757078562) (lf 1157552658723962918) (lf 23757078562) (lf 23757078562)) (node (lf 3473729) (lf 7453223280784909303834) (lf 3473729) (lf 3473729))) (node (node (lf 1315079681179164706) (lf 6862891440528599253016) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 42336231399437) (lf 9298086864632337252424) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 7748263089678137262088) (lf 16846332147) (lf 16846332147)) (node (lf 3244399) (lf 127556637229126) (lf 3244399) (lf 3244399))) (node (node (lf 4228243471) (lf 8043699236229295472668) (lf 4228243471) (lf 4228243471)) (node (lf 102762974726248130400632852) (lf 1157502079175065608) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136904835801273) (lf 90169349013516) (lf 136904835801273) (lf 136904835801273)) (lf 954846689523687448)))) (node (node (node (node (lf 1630375) (lf 837756396606275614) (lf 1630375) (lf 1630375)) (node (lf 16174686381) (lf 8043564129339985739806) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415315) (lf 1125988426656464904) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144052310303523002) (lf 1107962482066489356) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 82208726765350394861289480) (lf 1080963973643681827) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094009373) (lf 9371873823335123632168) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1107974029086474262) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 13556596756) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025421) (lf 1135026961187029059) (lf 33537051025421) (lf 33537051025421)) (node (lf 1468220762757849154) (lf 8855337975369133785142) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 66527500509225) (lf 17248993398) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162443) (lf 1044919782925172762) (lf 3162443) (lf 3162443))) (node (node (lf 127005875364007) (lf 7822320290746845429784) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 9298239989218691383372) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664330421) (lf 6125012661583527231496) (lf 139104664330421) (lf 139104664330421)) (node (lf 3277179) (lf 1107994367903711300) (lf 3277179) (lf 3277179)))) (node (node (node (lf 900812294652559497) (lf 783718697226534947) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424633159703) (lf 7896107270340352737310) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 141296773791758) (lf 5973401625) (lf 5973401625)) (node (lf 8523833439) (lf 82472901722126) (lf 8523833439) (lf 8523833439))) (node (node (lf 1237015) (lf 1144016568389754938) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 8855419034664868462636) (lf 8523341883) (lf 8523341883)) (node (lf 14967070879) (lf 1044923634571608090) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 1126034055449444372) (lf 3391773) (lf 3391773))) (node (node (lf 52231030431771) (lf 7379400270195359711248) (lf 52231030431771) (lf 52231030431771)) (node (lf 99135754527527676485877828) (lf 9372062982216054931510) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579047833768) (lf 1157559257941311558) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539285) (lf 134151425392676) (lf 3539285) (lf 3539285))) (node (node (lf 97318121808009) (lf 8855148809891132719132) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448525) (lf 9372026966613175435342) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672243) (lf 945830694041976840) (lf 140204444672243) (lf 140204444672243)) (node (lf 774698303698001936) (lf 9003056058540317540434) (lf 774698303698001936) (lf 774698303698001936)))) (node (node (node (lf 9887797121271134789642) (lf 927836086473351212) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8120639543) (lf 9150666011339979096094) (lf 8120639543) (lf 8120639543)) (node (lf 9150562459341049888920) (lf 1157559254183215118) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105593) (lf 134149948997646) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107210772) (lf 1135019264605519939) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516145) (lf 9298077843139431333934) (lf 516145) (lf 516145)) (node (lf 1826977) (lf 1157560355171254308) (lf 1826977) (lf 1826977)) (node (lf 3424553) (lf 135249997512726) (lf 3424553) (lf 3424553))) (node (node (lf 270365) (lf 7822320286348798918672) (lf 270365) (lf 270365)) (node (lf 50032947060747) (lf 9298122885732774887482) (lf 50032947060747) (lf 50032947060747)) (node (lf 201218144714798) (lf 1157560359734657128) (lf 201218144714798) (lf 201218144714798)) (node (lf 3342691) (lf 1125991174495567910) (lf 3342691) (lf 3342691))) (node (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 9298239996915272777818) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 8559928838321111941132) (lf 2039929) (lf 2039929)) (lf 1134986279256612880))) (node (node (node (lf 43433863667727) (lf 963865983540813870) (lf 43433863667727) (lf 43433863667727)) (node (lf 1414164371881811994) (lf 8855274917277769089064) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 9224371956933029675210) (lf 141303619682324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 8560199055398266290190) (lf 3482023) (lf 3482023))) (node (node (lf 10404224882845128286218) (lf 1117009263874179139) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105505) (lf 9298239972726016966702) (lf 2105505) (lf 2105505)) (node (lf 16242229476) (lf 1157560355305472038) (lf 16242229476) (lf 16242229476)) (node (lf 3178821) (lf 9076536759274302636058) (lf 3178821) (lf 3178821))) (node (node (lf 125906229502117) (lf 6198817661073102192664) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793849485) (lf 9371909869724328706120) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315731) (lf 78074452492296) (lf 16846315731) (lf 16846315731)) (node (lf 3178869) (lf 115462277578826) (lf 3178869) (lf 3178869))) (node (node (lf 11745419407) (lf 8855401011470265925660) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269854716114) (lf 141296371138568) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302006923448) (lf 7453232280287582666764) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1116976278524944408))))) (node (node (node (node (node (lf 548875) (lf 927827290380066844) (lf 548875) (lf 548875)) (node (lf 3288703017) (lf 9298239962830412316700) (lf 3288703017) (lf 3288703017)) (node (lf 134155184308437) (lf 10805641224) (lf 134155184308437) (lf 134155184308437)) (node (lf 68727731871803) (lf 111060070252556) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 11745239183) (lf 1135002771931029550) (lf 11745239183) (lf 11745239183)) (node (lf 16845889723) (lf 8043681228427855724584) (lf 16845889723) (lf 16845889723)) (node (lf 6241869901) (lf 17248206870) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 84666958954516) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 1080981565829988387) (lf 120409073885339) (lf 120409073885339)) (node (lf 680003) (lf 9371765743541136310324) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 13288874054) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 9076545766473557393434) (lf 3342661) (lf 3342661))) (node (node (lf 125356406571173) (lf 8043492068447412797464) (lf 125356406571173) (lf 125356406571173)) (node (lf 120960239378572) (lf 9372081006510169096264) (lf 120960239378572) (lf 120960239378572)) (node (lf 68727329169461) (lf 747672307484491784) (lf 68727329169461) (lf 68727329169461)) (node (lf 3375481) (lf 127557442535506) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40134926016521) (lf 954849988058832926) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716799950966136868) (lf 8043591150937750011934) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804116164759) (lf 747686058225090572) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566557) (lf 8560199054298754662412) (lf 8389566557) (lf 8389566557))) (node (node (lf 6493974569610265067656) (lf 1144014369366499382) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685107357) (lf 9150566937645734903848) (lf 12685107357) (lf 12685107357)) (node (lf 6376087639) (lf 747686059164614682) (lf 6376087639) (lf 6376087639)) (node (lf 3326229) (lf 16778215444) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736230924) (lf 1135039055815114787) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14430052551) (lf 7896134305132256542774) (lf 14430052551) (lf 14430052551)) (node (lf 128108608430249) (lf 141301337702468) (lf 128108608430249) (lf 128108608430249)) (node (lf 3342667) (lf 9002902905366661087258) (lf 3342667) (lf 3342667))) (node (node (lf 57727112241161) (lf 9372026936926361485336) (lf 57727112241161) (lf 57727112241161)) (node (lf 999913480378695822) (lf 8855392031758801862734) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9298262528114529304756) (lf 7748371176069194350600) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3506557) (lf 1098993765584617540) (lf 3506557) (lf 3506557)))) (node (node (node (lf 5033287691) (lf 927833887450095656) (lf 5033287691) (lf 5033287691)) (node (lf 105015642742935) (lf 9298077834343338311710) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 10805690382) (lf 5973286937) (lf 5973286937)) (node (lf 1153061709118619838) (lf 84671925010446) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1252047977422454807) (lf 1080973869248479299) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325111) (lf 7822230230848925761582) (lf 12819325111) (lf 12819325111)) (node (lf 14966972575) (lf 11007172644) (lf 14966972575) (lf 14966972575)) (node (lf 3522847) (lf 90170020102166) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550798350) (lf 8043492064049366286352) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 119310502125705) (lf 8043699252721969889338) (lf 119310502125705) (lf 119310502125705)) (node (lf 8389238829) (lf 1157540566511796298) (lf 8389238829) (lf 8389238829)) (node (lf 3408225) (lf 11140628518) (lf 3408225) (lf 3408225))) (node (node (lf 6789194545579406164104) (lf 7379454319987958022172) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948557) (lf 9372026969911710318676) (lf 16174948557) (lf 16174948557)) (node (lf 140204310421719) (lf 8560181037701221892104) (lf 140204310421719) (lf 140204310421719)) (lf 900799095143424016))) (node (node (node (lf 112161729937549) (lf 1135001672419213347) (lf 112161729937549) (lf 112161729937549)) (node (lf 8120639513) (lf 8855220874082240544808) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 141297579147284) (lf 67626072629275) (lf 67626072629275)) (node (lf 3219847) (lf 945833992576860174) (lf 3219847) (lf 3219847))) (node (node (lf 972878685320454294) (lf 981897974504865827) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1564833) (lf 9150512897748741242926) (lf 1564833) (lf 1564833)) (node (lf 1777873) (lf 17248337958) (lf 1777873) (lf 1777873)) (node (lf 3359031) (lf 1107967979624628246) (lf 3359031) (lf 3359031))) (node (node (lf 1319065) (lf 8855364976076177129488) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 9371927876426256826426) (lf 120410416455883) (lf 120410416455883)) (node (lf 925745) (lf 1157562559563251828) (lf 925745) (lf 925745)) (node (lf 3178861) (lf 14093533252) (lf 3178861) (lf 3178861))) (node (node (lf 11879686285) (lf 9297996768450533867548) (lf 11879686285) (lf 11879686285)) (node (lf 133055538446547) (lf 9372081032898448162936) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775554793) (lf 1098955282677137420) (lf 136905775554793) (lf 136905775554793)) (lf 810731500307120152)))) (node (node (node (node (lf 1368201) (lf 1134992876326117404) (lf 1368201) (lf 1368201)) (node (lf 7583703057) (lf 7379454321087469649950) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003847) (lf 891801246032773128) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067032763) (lf 135249326424076) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 13892968591) (lf 963869282075574307) (lf 13892968591) (lf 13892968591)) (node (lf 4094124085) (lf 8855355982071061905448) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 1157536164975558678) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 11006148628) (lf 3326221) (lf 3326221))) (node (node (lf 981886983952629915) (lf 1135024762163740707) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1459212463588810818) (lf 9298086853637220974644) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 16577781927) (lf 14094180434) (lf 16577781927) (lf 16577781927)) (node (lf 3260743) (lf 115459056353306) (lf 3260743) (lf 3260743))) (node (node (lf 1324087979945549858) (lf 7895963151853741735960) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 43435743043599) (lf 9298086866831360507980) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576213) (lf 1044909887320129544) (lf 139104664576213) (lf 139104664576213)) (node (lf 3473785) (lf 134155988795496) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1188989886728962057) (lf 1080950779503992862) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103366442524836) (lf 9150404802561591132190) (lf 103366442524836) (lf 103366442524836)) (node (lf 8191327264458147414166) (lf 891801246301208588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606975676) (lf 9003056020057410568204) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7674638256168252833928) (lf 981886979388424227) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12684992669) (lf 9372080988917983051816) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 88521021358106) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 945864778902454292) (lf 3408153) (lf 3408153))) (node (node (lf 990895282853224588) (lf 1135043453861691427) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 15503909063) (lf 8855401025763917086774) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803241) (lf 141303753916484) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227987) (lf 91270471270436) (lf 3227987) (lf 3227987))) (node (node (lf 89464347826477860678565896) (lf 6715326497336932417564) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965263) (lf 9298122896727891165262) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511223) (lf 9127362568) (lf 69827109511223) (lf 69827109511223)) (node (lf 3506559) (lf 1126027458379579460) (lf 3506559) (lf 3506559)))) (node (node (node (lf 42332338626571) (lf 1116985074618007587) (lf 42332338626571) (lf 42332338626571)) (node (lf 1107989974287311014) (lf 9371873817837565493278) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885015) (lf 909815644944941070) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 90169483231246) (lf 2105473) (lf 2105473))) (node (node (lf 118209782161559) (lf 1144024264971190339) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 8043618181331607306286) (lf 12819292335) (lf 12819292335)) (node (lf 1056857) (lf 141298250580004) (lf 1056857) (lf 1056857)) (node (lf 3309861) (lf 7748380190965030502422) (lf 3309861) (lf 3309861))) (node (node (lf 7010483411371519295630) (lf 8855220860888101011472) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 972891882211819656) (lf 9150512904345811009594) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 200119438377004) (lf 1157562556744679498) (lf 200119438377004) (lf 200119438377004)) (node (lf 3514795) (lf 127554489745446) (lf 3514795) (lf 3514795))) (node (node (lf 8560118009301034123400) (lf 8043591149838238384156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16174948497) (lf 9371927891819419615318) (lf 16174948497) (lf 16174948497)) (node (lf 135805189939383) (lf 5682236762817187397644) (lf 135805189939383) (lf 135805189939383)) (lf 927820693310562320))) (node (node (node (lf 43431850270731) (lf 810743593928343587) (lf 43431850270731) (lf 43431850270731)) (node (lf 16711622839) (lf 7896026211044618059816) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 4563673108) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 1125977980356034574) (lf 3285391) (lf 3285391))) (node (node (lf 17044376608779) (lf 1117005965339246627) (lf 17044376608779) (lf 17044376608779)) (node (lf 1548449) (lf 9298113871936450363438) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 1157536166049300518) (lf 1712289) (lf 1712289)) (node (lf 3375425) (lf 90170288537626) (lf 3375425) (lf 3375425))) (node (node (lf 1351717) (lf 9372026932528314974224) (lf 1351717) (lf 1351717)) (node (lf 14631420107) (lf 8855355999663247949896) (lf 14631420107) (lf 14631420107)) (node (lf 1153054011328954544) (lf 6124949611188743929864) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3342701) (lf 16778215492) (lf 3342701) (lf 3342701))) (node (node (lf 846773498580074636) (lf 7896107269240841109532) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 64327135158293) (lf 141300800765985) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775456441) (lf 6125012663782550487052) (lf 136905775456441) (lf 136905775456441)) (lf 918817891967852568)))) (node (node (node (node (lf 1630351) (lf 783713201077731358) (lf 1630351) (lf 1630351)) (node (lf 16174686383) (lf 8043555122140730982430) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151174) (lf 1157552656710696968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144052860663513274) (lf 945832893065232396) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 9346855575561) (lf 927841584031490102) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074925) (lf 8855364989270316662824) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 1157552657650221078) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 1098969576328445972) (lf 3408145) (lf 3408145))) (node (node (lf 15944730714125) (lf 1080983764853276707) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027664488512367419458) (lf 9372080995515052818484) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 66528037642313) (lf 16375881844) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408201) (lf 137449289236506) (lf 3408201) (lf 3408201))) (node (node (lf 127005338443943) (lf 7896026202248525037592) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 9298122895628379537484) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641074869) (lf 6124994647185017716744) (lf 136905641074869) (lf 136905641074869)) (node (lf 3195259) (lf 945864778902454340) (lf 3195259) (lf 3195259)))) (node (node (node (lf 110511187435657) (lf 1134993975838007326) (lf 110511187435657) (lf 110511187435657)) (node (lf 134153036538020) (lf 9297996769550045495326) (lf 134153036538020) (lf 134153036538020)) (node (lf 1777753) (lf 1044923633632083980) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 1044913185855012878) (lf 2089087) (lf 2089087))) (node (node (lf 1243022086335823893) (lf 1135009369000722467) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4228341815) (lf 9371864818334892130348) (lf 4228341815) (lf 4228341815)) (node (lf 14967070935) (lf 1157536165243994138) (lf 14967070935) (lf 14967070935)) (node (lf 3195163) (lf 1126015363751493652) (lf 3195163) (lf 3195163))) (node (node (lf 52228882915351) (lf 7895891089861657165840) (lf 52228882915351) (lf 52228882915351)) (node (lf 40136939708425) (lf 9150666024534118629430) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063144) (lf 945864784204152902) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391829) (lf 111061680865316) (lf 3391829) (lf 3391829))) (node (node (lf 128104447402149) (lf 7822131141761518780444) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965257) (lf 9371927887421373104206) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923153974) (lf 127552476479496) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 711647908310794256) (lf 8560235114981610897478) (lf 711647908310794256) (lf 711647908310794256)))) (node (node (node (lf 42334217707533) (lf 918828887084204067) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974220062870) (lf 9150566932148176764958) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368537) (lf 1044923633766301710) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 111060204470286) (lf 1056881) (lf 1056881))) (node (node (lf 963870386419859607) (lf 1080976068271767587) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325167) (lf 8855337970971087274030) (lf 17114325167) (lf 17114325167)) (node (lf 1827033) (lf 1157552658589745188) (lf 1827033) (lf 1827033)) (node (lf 3227943) (lf 115458787917846) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627843072142) (lf 9371765723749927010320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1044953874766045320) (lf 8855392020763685584954) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 8523472943) (lf 1157560358258262098) (lf 8523472943) (lf 8523472943)) (node (lf 3228003) (lf 945847186716393510) (lf 3228003) (lf 3228003))) (node (node (lf 1425580) (lf 8043600157037493141532) (lf 1425580) (lf 1425580)) (node (lf 1522266157846519874) (lf 9372062999808240975958) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9150697582724241866934) (lf 7305550241306580729868) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1080943082922860560))) (node (node (node (lf 25840603750411) (lf 927837185984806947) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711622825) (lf 7379535391378320605224) (lf 16711622825) (lf 16711622825)) (node (lf 120410684874907) (lf 115459526115348) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 9002902898769591320590) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442059) (lf 1144027563506122819) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105529) (lf 8855419035764380090414) (lf 2105529) (lf 2105529)) (node (lf 1892581) (lf 1098969579348983846) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 7748371185964799000602) (lf 3506497) (lf 3506497))) (node (node (lf 1315079681447600162) (lf 7526974227183351070744) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 5167996941) (lf 9371873840927309676616) (lf 5167996941) (lf 5167996941)) (node (lf 16443662547) (lf 9002641686692668473352) (lf 16443662547) (lf 16443662547)) (node (lf 3285391) (lf 134153707094086) (lf 3285391) (lf 3285391))) (node (node (lf 11879702695) (lf 8855355975473992138780) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400518164) (lf 725157614459142152) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854497302812360920) (lf 7748371178268217606156) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 954846689523949592)))) (node (node (node (node (lf 891803995751956616) (lf 900806791725080606) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 16174686377) (lf 8855220868584682405918) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 725157614727577612) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 1125976880844406796) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072140) (lf 1116992771199516707) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107757) (lf 8855401018067335692328) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 1157560354231730198) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 14093533204) (lf 3522833) (lf 3522833))) (node (node (lf 51129237069837) (lf 1144034160575987747) (lf 51129237069837) (lf 51129237069837)) (node (lf 118211393167559) (lf 9150485880549023481910) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361844068098120) (lf 17249026170) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3195211) (lf 1098962979258925082) (lf 3195211) (lf 3195211))) (node (node (lf 1035927981531660455) (lf 7896107267041817853976) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 122609439694991) (lf 9372026965513663807564) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298276040563618513108) (lf 84671522357256) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3309947) (lf 1126008766681628740) (lf 3309947) (lf 3309947)))) (node (node (node (lf 1006739467) (lf 783718698635870248) (lf 1006739467) (lf 1006739467)) (node (lf 11437512784544570728486) (lf 8043681222930297585694) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973385289) (lf 1157507577135939598) (lf 5973385289) (lf 5973385289)) (node (lf 8523800671) (lf 675618013994729486) (lf 8523800671) (lf 8523800671))) (node (node (lf 30238650343447) (lf 927851479636181027) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 9150666019036560490540) (lf 4228309039) (lf 4228309039)) (node (lf 14967038159) (lf 1157560354500165658) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 1126035154961088532) (lf 3490077) (lf 3490077))) (node (node (lf 34636696838159) (lf 8043483056850111528976) (lf 34636696838159) (lf 34636696838159)) (node (lf 99135164195684672269221896) (lf 9372080996614564446262) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150666052578913616040) (lf 1107994370789785670) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359063) (lf 135250937036836) (lf 3359063) (lf 3359063))) (node (node (lf 128104984289445) (lf 9150296715071022415900) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027448521) (lf 9372062995410194464846) (lf 14027448521) (lf 14027448521)) (node (lf 136905775538391) (lf 1044909887320522760) (lf 136905775538391) (lf 136905775538391)) (lf 783705503086960656))) (node (node (node (lf 112711552868493) (lf 963864884028997667) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639449) (lf 9298239963929923944478) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 1157560353694859278) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 135249460641806) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210760) (lf 1144026463994478627) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 9371864819434403758126) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810649) (lf 1157562554194542628) (lf 1810649) (lf 1810649)) (node (lf 3457321) (lf 891795194289618966) (lf 3457321) (lf 3457321))) (node (node (lf 270361) (lf 7896107262643771342864) (lf 270361) (lf 270361)) (node (lf 12175256455500821782594) (lf 9371909862027747311674) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 201219084238894) (lf 1126027460996972648) (lf 201219084238894) (lf 201219084238894)) (node (lf 3178857) (lf 8560235097389424853030) (lf 3178857) (lf 3178857))) (node (node (lf 4094009381) (lf 7896044218846057807900) (lf 4094009381) (lf 4094009381)) (node (lf 1089990970954121427) (lf 9372026973210245202010) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528440393833) (lf 747674506507747340) (lf 66528440393833) (lf 66528440393833)) (lf 1143993478645309456))) (node (node (node (lf 9961593097067841052682) (lf 1080959575597105187) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1414197357364871227) (lf 9150422822457658785832) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8191345281055680184474) (lf 725164212468531222) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3514795) (lf 8560235084195285319694) (lf 3514795) (lf 3514795))) (node (node (lf 10404368998033204142090) (lf 1135023662652096547) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9445588753034933305504) (lf 9372026949020989390894) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443580645) (lf 1125991177113255974) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 9224110711864247484442) (lf 3195205) (lf 3195205))) (node (node (lf 98967590600869) (lf 6641539518842936737816) (lf 98967590600869) (lf 98967590600869)) (node (lf 120960239378634) (lf 8855419050058031251528) (lf 120960239378634) (lf 120960239378634)) (node (lf 2007157) (lf 639585918440816648) (lf 2007157) (lf 2007157)) (node (lf 3277173) (lf 127556905664586) (lf 3277173) (lf 3277173))) (node (node (lf 12819226767) (lf 8855419025868775440412) (lf 12819226767) (lf 12819226767)) (node (lf 120960776315090) (lf 725162012505718792) (lf 120960776315090) (lf 120960776315090)) (node (lf 9445854496202495295672) (lf 7748380185467472363532) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1134990677302861848))))) (node (node (node (node (node (lf 141841429446666) (lf 954848888546943004) (lf 141841429446666) (lf 141841429446666)) (node (lf 3288702993) (lf 9372026939125384740892) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 17248092168) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 115458116829196) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 13892722831) (lf 1144009971319816227) (lf 13892722831) (lf 13892722831)) (node (lf 16845856923) (lf 8855337967672552390696) (lf 16845856923) (lf 16845856923)) (node (lf 8389369947) (lf 88520752922646) (lf 8389369947) (lf 8389369947)) (node (lf 3178765) (lf 891797393312530452) (lf 3178765) (lf 3178765))) (node (node (lf 120409073901723) (lf 1080981565829988419) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 8043618184630142189620) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 17248600134) (lf 15638257863) (lf 15638257863)) (node (lf 3162439) (lf 10335322138) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 9371657641756916432920) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 7822347340931912024140) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768820) (lf 9126969352) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3408249) (lf 134154512400466) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134926082057) (lf 963857187447529502) (lf 40134926082057) (lf 40134926082057)) (node (lf 93091568025198314593222676) (lf 7379517371482252951582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068487) (lf 10805673996) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566525) (lf 9002920912068589207564) (lf 8389566525) (lf 8389566525))) (node (node (lf 7674566190327676371080) (lf 927843783054671907) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091067) (lf 9298239969427482083368) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 1157516374034399258) (lf 8523604059) (lf 8523604059)) (node (lf 3211543) (lf 115454224400404) (lf 3211543) (lf 3211543))) (node (node (lf 103914386186381) (lf 1135039055815114819) (lf 103914386186381) (lf 103914386186381)) (node (lf 127008023109831) (lf 8855364996966898057270) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 127554154201156) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359055) (lf 9224263834251578359834) (lf 3359055) (lf 3359055))) (node (node (lf 57727112224777) (lf 9372080980121890029592) (lf 57727112224777) (lf 57727112224777)) (node (lf 999912930287337614) (lf 8043744299713359953998) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298276040562678857908) (lf 91268592222216) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3539325) (lf 1108000964973576260) (lf 3539325) (lf 3539325)))) (node (node (node (lf 5033385995) (lf 963862685005709347) (lf 5033385995) (lf 5033385995)) (node (lf 135802505322663) (lf 7896134291938117009438) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 17248141326) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099733975230) (lf 693632412504244238) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1252047979033067543) (lf 1117002666804314179) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325103) (lf 7600878309163263246382) (lf 12819325103) (lf 12819325103)) (node (lf 17114587295) (lf 11006910500) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 8560027923010472411158) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614550765582) (lf 8855148803294062952464) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128106595147913) (lf 8855355991966666555450) (lf 128106595147913) (lf 128106595147913)) (node (lf 200119438671948) (lf 1157552661139882058) (lf 200119438671948) (lf 200119438671948)) (node (lf 3440993) (lf 108862791794726) (lf 3440993) (lf 3440993))) (node (node (lf 8560118009301034123428) (lf 8043537106642709839900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432081) (lf 9372081013107238862932) (lf 14027432081) (lf 14027432081)) (node (lf 140204310323415) (lf 8560235080896750436360) (lf 140204310323415) (lf 140204310323415)) (lf 900799095143686160))) (node (node (node (lf 112161730035853) (lf 1135001672419401772) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416639157) (lf 9371729708147047514152) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 90170758299668) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227907) (lf 1044913185855406094) (lf 3227907) (lf 3227907))) (node (node (lf 7969822190145161576584) (lf 981897974504865859) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105535) (lf 9298086850338686091310) (lf 2105535) (lf 2105535)) (node (lf 2105561) (lf 91270270189606) (lf 2105561) (lf 2105561)) (node (lf 3424567) (lf 1125982378402545686) (lf 3424567) (lf 3424567))) (node (node (lf 1319057) (lf 9150512881256066826256) (lf 1319057) (lf 1319057)) (node (lf 119860593524939) (lf 9150666026733141884986) (lf 119860593524939) (lf 119860593524939)) (node (lf 140753663492304) (lf 1126035157578367094) (lf 140753663492304) (lf 140753663492304)) (node (lf 3195245) (lf 15570108484) (lf 3195245) (lf 3195245))) (node (node (lf 12684992677) (lf 9371783744745506291740) (lf 12684992677) (lf 12684992677)) (node (lf 1744981) (lf 10805583892) (lf 1744981) (lf 1744981)) (node (lf 136905775554777) (lf 82472767504396) (lf 136905775554777) (lf 136905775554777)) (lf 837753097467224088)))) (node (node (node (node (lf 1630345) (lf 1144000075715076124) (lf 1630345) (lf 1630345)) (node (lf 11879702701) (lf 7895963155152276619294) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 1157533965012746248) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578660539) (lf 137448349712396) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 113811198828687) (lf 1116991671687995444) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124077) (lf 9298077839840896450600) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 945844442500841494) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 11140382740) (lf 3211535) (lf 3211535))) (node (node (lf 119859250954395) (lf 1135024762163740739) (lf 119859250954395) (lf 119859250954395)) (node (lf 1459212463857246274) (lf 8855392017465150701620) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 15503777959) (lf 17248698450) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 127553684439066) (lf 3293511) (lf 3293511))) (node (node (lf 1324087980348203042) (lf 6715425574329711493144) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5302214671) (lf 8855392030659290234956) (lf 5302214671) (lf 5302214671)) (node (lf 139104933028069) (lf 1098953083653881864) (lf 139104933028069) (lf 139104933028069)) (node (lf 3506553) (lf 135255500439656) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11342585993) (lf 1080950779504255006) (lf 11342585993) (lf 11342585993)) (node (lf 1098981675520925860) (lf 9371765731446508404766) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061571222) (lf 1157536164304470028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345000124) (lf 9529622542) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29139004497941) (lf 981886979388497978) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091053) (lf 9371765739143089799212) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 141297579491354) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 1044943972181000212) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 1135043453861691459) (lf 1302559) (lf 1302559)) (node (lf 1035945575865450695) (lf 9150548930943806783542) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 132506789159081) (lf 137449758998596) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277139) (lf 7305658340891777351716) (lf 3277139) (lf 3277139))) (node (node (lf 97318121824421) (lf 6862900449926877265948) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465169) (lf 9371909873022863589454) (lf 5436465169) (lf 5436465169)) (node (lf 66528440148023) (lf 108860778528776) (lf 66528440148023) (lf 66528440148023)) (node (lf 3539327) (lf 1108019656671526980) (lf 3539327) (lf 3539327)))) (node (node (node (lf 42333143932939) (lf 1116985074618228776) (lf 42333143932939) (lf 42333143932939)) (node (lf 1107989974287310998) (lf 8043735266125826129950) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384921) (lf 1157536164438687758) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 91268994875406) (lf 1056895) (lf 1056895))) (node (node (lf 14429708439) (lf 927853678659469347) (lf 14429708439) (lf 14429708439)) (node (lf 12819292319) (lf 9297996778346138517550) (lf 12819292319) (lf 12819292319)) (node (lf 729121) (lf 891802896977936420) (lf 729121) (lf 729121)) (node (lf 3326245) (lf 10066886678) (lf 3326245) (lf 3326245))) (node (node (lf 8191075032088930599054) (lf 7379517363785671557136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1044949476249747592) (lf 9298086856935755857978) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523751503) (lf 1157552661676752978) (lf 8523751503) (lf 8523751503)) (node (lf 3539297) (lf 134151559610406) (lf 3539297) (lf 3539297))) (node (node (lf 8560118009301034107016) (lf 6863008536317934354460) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 9372063017957968363734) (lf 6124958620587021942796) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 963849490866135056))) (node (node (node (lf 25840603766799) (lf 819750793317302307) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 8855256902879259574312) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 8657600532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 7453376396575170412558) (lf 3293443) (lf 3293443))) (node (node (lf 32437673631771) (lf 1135020364117164067) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105533) (lf 8855401021365870575662) (lf 2105533) (lf 2105533)) (node (lf 9445732885817342951584) (lf 1157540564095877158) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408193) (lf 738675005847797786) (lf 3408193) (lf 3408193))) (node (node (lf 10773132750418941878306) (lf 9372080975723843518480) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1679437) (lf 8855365006862502707272) (lf 1679437) (lf 1679437)) (node (lf 138005287182579) (lf 76974940848136) (lf 138005287182579) (lf 138005287182579)) (node (lf 3162479) (lf 111063962566726) (lf 3162479) (lf 3162479))) (node (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 141303619682337) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238745) (lf 84671790792716) (lf 136905641238745) (lf 136905641238745)) (lf 918817891968114712)))) (node (node (node (node (lf 1368215) (lf 810734797835231262) (lf 1368215) (lf 1368215)) (node (lf 11879686313) (lf 9371720695450234617886) (lf 11879686313) (lf 11879686313)) (node (lf 103366625961301253300994070) (lf 1157559253780561928) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144052860663316666) (lf 1044912086343778316) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 26939175854089) (lf 954863182198259747) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094074909) (lf 9150512894450206359592) (lf 4094074909) (lf 4094074909)) (node (lf 16980353243) (lf 1098966829831716886) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 557076) (lf 3440913) (lf 3440913))) (node (node (lf 33537051025429) (lf 1080983764853276739) (lf 33537051025429) (lf 33537051025429)) (node (lf 1468216364308684866) (lf 8043618185729653817398) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 66528037642281) (lf 17248977012) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457353) (lf 891797393312874522) (lf 3457353) (lf 3457353))) (node (node (lf 15503532199) (lf 9371765728147973521432) (lf 15503532199) (lf 15503532199)) (node (lf 114912858300559) (lf 8855419052257054507084) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461525) (lf 82472499068936) (lf 139104664461525) (lf 139104664461525)) (node (lf 3219847) (lf 1044943972181000260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261177481) (lf 1144001175226703902) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675520925860) (lf 9371783745845017919518) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401673) (lf 1107974028415385612) (lf 5973401673) (lf 5973401673)) (node (lf 8523833463) (lf 1098956382188765198) (lf 8523833463) (lf 8523833463))) (node (node (lf 1243039678521868309) (lf 1135009369000796218) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4228341807) (lf 7896134299634698403884) (lf 4228341807) (lf 4228341807)) (node (lf 14967070927) (lf 945844442769276954) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 1099005860212703252) (lf 3244315) (lf 3244315))) (node (node (lf 34636696870927) (lf 5829873768000938803216) (lf 34636696870927) (lf 34636696870927)) (node (lf 57729259986953) (lf 9298239977124063477814) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855486620552901755048) (lf 1157540566243360838) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424597) (lf 115459727441956) (lf 3424597) (lf 3424597))) (node (node (lf 128105521160359) (lf 7895918118056491204636) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436416017) (lf 9150666037728258162766) (lf 5436416017) (lf 5436416017)) (node (lf 1684412239320891446) (lf 134149546344456) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 711647910458277904) (lf 9002956972751445442630) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 42334217805837) (lf 918828887084392492) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515577) (lf 9298140884738121613342) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 1157552657113350158) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 115458251046926) (lf 2105599) (lf 2105599))) (node (node (lf 13745439023113) (lf 1080976068271767619) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 7600977388355065577518) (lf 17114325151) (lf 17114325151)) (node (lf 1827025) (lf 1157559255659610148) (lf 1827025) (lf 1827025)) (node (lf 3309863) (lf 127553416003606) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 8043618164838932889616) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 8043744288718243676218) (lf 1663051) (lf 1663051)) (node (lf 201219084517454) (lf 1157562557281550418) (lf 201219084517454) (lf 201219084517454)) (node (lf 3260771) (lf 1098969576328691750) (lf 3260771) (lf 3260771))) (node (node (lf 1523884) (lf 9371765730346996776988) (lf 1523884) (lf 1523884)) (node (lf 120410953392339) (lf 9372081014206750490710) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957162926262) (lf 7453124193896525578252) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1116971880478433296))) (node (node (node (lf 43432789794827) (lf 927837185984978990) (lf 43432789794827) (lf 43432789794827)) (node (lf 16711622809) (lf 7600896320263237877800) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855771) (lf 127554154201108) (lf 138003407855771) (lf 138003407855771)) (node (lf 3416479) (lf 9224263827654508593166) (lf 3416479) (lf 3416479))) (node (node (lf 50031738724379) (lf 963886874261880899) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450145) (lf 9371927869829187059758) (lf 1450145) (lf 1450145)) (node (lf 1990885) (lf 1157559255793827878) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 8560027925209495666714) (lf 3522881) (lf 3522881))) (node (node (lf 99517413531813) (lf 7895909108658213191704) (lf 99517413531813) (lf 99517413531813)) (node (lf 5167947789) (lf 8855401035659521736776) (lf 5167947789) (lf 5167947789)) (node (lf 16846348531) (lf 639585915219591176) (lf 16846348531) (lf 16846348531)) (node (lf 3309935) (lf 135253218738246) (lf 3309935) (lf 3309935))) (node (node (lf 11879702671) (lf 9371864809538799108124) (lf 11879702671) (lf 11879702671)) (node (lf 134704738771155) (lf 1157503178686709768) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445854497302812360888) (lf 91268860657676) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 963853888912646168)))) (node (node (node (node (lf 1122313) (lf 918821190502998046) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 6715425577628246376478) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 141296639574028) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389615733) (lf 7453376395475658784780) (lf 8389615733) (lf 8389615733))) (node (node (lf 82209907429036952849072136) (lf 1116992771199623222) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107741) (lf 9150548923247225389096) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 1125988427595989014) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 15570108436) (lf 3178773) (lf 3178773))) (node (node (lf 51129237020685) (lf 1144034160575987779) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486189767) (lf 9371846809433940754486) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621357445551554600) (lf 141300532297796) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3244363) (lf 1107970178647883802) (lf 3244363) (lf 3244363))) (node (node (lf 1384489) (lf 9371864807339775852568) (lf 1384489) (lf 1384489)) (node (lf 999913480378728646) (lf 9298276018015710412876) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9298276040563618513076) (lf 7305604282303086018568) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3391869) (lf 945866977925742660) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1812045835) (lf 837761893560287267) (lf 1812045835) (lf 1812045835)) (node (lf 11437512781245968597014) (lf 9150485867354883948574) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8120901717) (lf 725164211931660302) (lf 8120901717) (lf 8120901717)) (node (lf 8523800639) (lf 7748308128972945932302) (lf 8523800639) (lf 8523800639))) (node (node (lf 47830836387863) (lf 927851479636181059) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 9372026947921477763116) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1157562553523453978) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 6051225692985136201750) (lf 3359007) (lf 3359007))) (node (node (lf 52228882882575) (lf 7526983229984559317008) (lf 52228882882575) (lf 52228882882575)) (node (lf 99135754491495030974873608) (lf 8043681238323460374586) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8389533773) (lf 1157560357452955718) (lf 8389533773) (lf 8389533773)) (node (lf 3424599) (lf 137449960325156) (lf 3424599) (lf 3424599))) (node (node (lf 101716168319113) (lf 9297870667660967264284) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948559) (lf 9372081009808703979598) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 1098953083654275080) (lf 140204444672215) (lf 140204444672215)) (lf 783705504496336912))) (node (node (node (lf 112711552966797) (lf 981879282807103532) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639541) (lf 9372026940224896368670) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694859) (lf 1125988427059118094) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162371) (lf 137448483930126) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107194376) (lf 1144026463994478659) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 7896134300734210031662) (lf 1564861) (lf 1564861)) (node (lf 1810641) (lf 11140382753) (lf 1810641) (lf 1810641)) (node (lf 3391789) (lf 945838390623371286) (lf 3391789) (lf 3391789))) (node (node (lf 270353) (lf 9150485859658302554128) (lf 270353) (lf 270353)) (node (lf 12175202411205714526218) (lf 8855419042361449857082) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1974385) (lf 1157562558757945448) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 9002956955159259398182) (lf 3211625) (lf 3211625))) (node (node (lf 3020201997) (lf 8043618171436002656284) (lf 3020201997) (lf 3020201997)) (node (lf 119861130461395) (lf 9298276037806919712880) (lf 119861130461395) (lf 119861130461395)) (node (lf 113643749955258445950812216) (lf 9395404812) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1143993478645571600))) (node (node (node (lf 9961593105863934074890) (lf 1080959575597277230) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12685107355) (lf 7600959370658021179432) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956933029675162) (lf 738678859641421846) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 9002956941965119864846) (lf 3547567) (lf 3547567))) (node (node (lf 10404369013426366930954) (lf 1135023662652096579) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 565315) (lf 9372062977818008420398) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1157562554328760358) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 91269800181786) (lf 3227973) (lf 3227973))) (node (node (lf 1026919682631073957) (lf 6862900447727854010392) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114362968260748) (lf 9298239987019668127816) (lf 114362968260748) (lf 114362968260748)) (node (lf 68727597867093) (lf 7305550239107557474312) (lf 68727597867093) (lf 68727597867093)) (node (lf 3252619) (lf 134153975529546) (lf 3252619) (lf 3252619))) (node (node (lf 855780697969049742) (lf 9150566931048665137180) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1098999269854716114) (lf 1157507576733286408) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2056315) (lf 8560036924712169029644) (lf 2056315) (lf 2056315)) (lf 711654505380560924))))) (node (node (node (node (node (lf 1171593) (lf 981870486714081308) (lf 1171593) (lf 1171593)) (node (lf 3288670225) (lf 9372080982320913285148) (lf 3288670225) (lf 3288670225)) (node (lf 48934106587207) (lf 88519813398536) (lf 48934106587207) (lf 48934106587207)) (node (lf 1702428837122097210) (lf 127552744914956) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 113811198713999) (lf 1144009971319988270) (lf 113811198713999) (lf 113811198713999)) (node (lf 1126004373065261210) (lf 9298059825442386935848) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820749) (lf 891801246972297238) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 945840589646282772) (lf 3244301) (lf 3244301))) (node (node (lf 102265185861787) (lf 1117010363385823267) (lf 102265185861787) (lf 102265185861787)) (node (lf 11953868503918762827842) (lf 7822320306140008218676) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 15638257831) (lf 13557309514) (lf 15638257831) (lf 15638257831)) (node (lf 3211591) (lf 108861986488346) (lf 3211591) (lf 3211591))) (node (node (lf 30239724216359) (lf 6715371531134182948888) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465227) (lf 8855365009061525962828) (lf 5436465227) (lf 5436465227)) (node (lf 1675405039931916340) (lf 891787497707831304) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3424633) (lf 135254024044626) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1188972293469110281) (lf 963857187447791646) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 134702591025317) (lf 7896026205547059920926) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 17248124940) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658288700) (lf 8560235083095773691916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7674638256168252850316) (lf 927843783054745658) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058221) (lf 9372026945722454507560) (lf 12685058221) (lf 12685058221)) (node (lf 6376087583) (lf 10805788698) (lf 6376087583) (lf 6376087583)) (node (lf 3277079) (lf 135247849619476) (lf 3277079) (lf 3277079))) (node (node (lf 990895282853224602) (lf 1144046255204073507) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14430101703) (lf 9150512902146787754038) (lf 14430101703) (lf 14430101703)) (node (lf 128108474212521) (lf 141302814277700) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162451) (lf 9002956948562189631514) (lf 3162451) (lf 3162451))) (node (node (lf 89462576903014139050622984) (lf 6346391615862070296604) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1712209) (lf 8855401038958056620110) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 7748380183268449107976) (lf 2023543) (lf 2023543)) (node (lf 3359103) (lf 1126015363751493700) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1155085) (lf 1080956277062172707) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 8855364983772758523934) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 88520216051726) (lf 14564384981) (lf 14564384981)) (node (lf 1153061709118423230) (lf 7305604285601620901902) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1252047979033116695) (lf 1135017065582231619) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325087) (lf 7896026214343152943150) (lf 12819325087) (lf 12819325087)) (node (lf 778329) (lf 17248321572) (lf 778329) (lf 778329)) (node (lf 3195173) (lf 9002749780780306956310) (lf 3195173) (lf 3195173))) (node (node (lf 87421577519247) (lf 7379454313390888255504) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107668906121) (lf 7896134307331279798330) (lf 128107668906121) (lf 128107668906121)) (node (lf 200119438671916) (lf 1157559258209747018) (lf 200119438671916) (lf 200119438671916)) (node (lf 3473761) (lf 111061815083046) (lf 3473761) (lf 3473761))) (node (node (lf 8560081976655523119240) (lf 8043555121041219354652) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16174948553) (lf 8855419057754612645974) (lf 16174948553) (lf 16174948553)) (node (lf 140204310323383) (lf 9002956938666584981512) (lf 140204310323383) (lf 140204310323383)) (lf 918813493921341456))) (node (node (node (lf 1171471) (lf 1144008871808172067) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 7379517376979811090472) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139083) (lf 1318932) (lf 138003542139083) (lf 138003542139083)) (node (lf 3252619) (lf 1098956382189158414) (lf 3252619) (lf 3252619))) (node (node (lf 972878685320454280) (lf 1080977167783411747) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548473) (lf 9371873826633658515502) (lf 1548473) (lf 1548473)) (node (lf 1777825) (lf 891803996489564198) (lf 1777825) (lf 1777825)) (node (lf 3391803) (lf 9003056025554968707094) (lf 3391803) (lf 3391803))) (node (node (lf 303139) (lf 9371873810140984098832) (lf 303139) (lf 303139)) (node (lf 13826097355) (lf 9298239979323086733370) (lf 13826097355) (lf 13826097355)) (node (lf 140753663492272) (lf 1157562559697469558) (lf 140753663492272) (lf 140753663492272)) (node (lf 3244397) (lf 16375513156) (lf 3244397) (lf 3244397))) (node (node (lf 11611185293) (lf 7527172387765978988572) (lf 11611185293) (lf 11611185293)) (node (lf 64327135158341) (lf 88520753422358) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 675616914483101708) (lf 136905775554745) (lf 136905775554745)) (lf 900803493189935128)))) (node (node (node (node (lf 1237135) (lf 756691601501478942) (lf 1237135) (lf 1237135)) (node (lf 11879702697) (lf 8043537107742221467678) (lf 11879702697) (lf 11879702697)) (node (lf 65426781003799) (lf 1157536164036034568) (lf 65426781003799) (lf 65426781003799)) (node (lf 138005018534075) (lf 891789696731480076) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 927837191354318991) (lf 918834384642424867) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124061) (lf 9371864816135868874792) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 1157540563022135318) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 91264028819476) (lf 3244303) (lf 3244303))) (node (node (lf 119859250970779) (lf 1144031961552699427) (lf 119859250970779) (lf 119859250970779)) (node (lf 1630279) (lf 8855419039062914973748) (lf 1630279) (lf 1630279)) (node (lf 1108013067185733798) (lf 15570575464) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3342663) (lf 134150754304026) (lf 3342663) (lf 3342663))) (node (node (lf 100617059377319) (lf 7896017195049270280216) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302181903) (lf 9371900864724097204300) (lf 5302181903) (lf 5302181903)) (node (lf 139104933028053) (lf 1107960283042840584) (lf 139104933028053) (lf 139104933028053)) (node (lf 3539321) (lf 137454523727976) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13490069641) (lf 1116979577059827742) (lf 13490069641) (lf 13490069641)) (node (lf 134153036562613) (lf 8043618172535514284062) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076798002144061472918) (lf 945844441829752844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606779068) (lf 891790796242714638) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 46731190542357) (lf 1080966172666970147) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091037) (lf 8043618180232095678508) (lf 16980091037) (lf 16980091037)) (node (lf 8523604047) (lf 891801247240732698) (lf 8523604047) (lf 8523604047)) (node (lf 3473689) (lf 1098987168514752532) (lf 3473689) (lf 3473689))) (node (node (lf 17044242358287) (lf 1144050653250650179) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646665) (lf 9298122883533751631926) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 141304022384708) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293523) (lf 11006410788) (lf 3293523) (lf 3293523))) (node (node (lf 101716168335525) (lf 7379409283991684235292) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436448841) (lf 8855419053356566134862) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 111059801817096) (lf 69826975031351) (lf 69826975031351)) (node (lf 684626310546522128) (lf 1126034055449444420) (lf 684626310546522128) (lf 684626310546522128)))) (node (node (node (lf 24740957921293) (lf 1144006672785104936) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107986675685179542) (lf 8043744273325080887326) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564368585) (lf 945844441963970574) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 9530015758) (lf 1056893) (lf 1056893))) (node (node (lf 118209782210711) (lf 963882476215304227) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 9371783754641110941742) (lf 17114325175) (lf 17114325175)) (node (lf 106390194915959185433296928) (lf 1157536165915082788) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162407) (lf 108861718052886) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627843104918) (lf 7896026197850478526480) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1044953874296258696) (lf 9371873833230728282170) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523751471) (lf 1157559258746617938) (lf 8523751471) (lf 8523751471)) (node (lf 3162467) (lf 135251071254566) (lf 3162467) (lf 3162467))) (node (node (lf 12550791341) (lf 7527091322972686172188) (lf 12550791341) (lf 12550791341)) (node (lf 1522263958689046594) (lf 9298239994716249522262) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9372063017957968363702) (lf 78074720927756) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 981863889644314640))) (node (node (node (lf 43432789811215) (lf 819750794189783086) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622745) (lf 9150404808059149271080) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 111061479538708) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 7748524301755060109326) (lf 3318163) (lf 3318163))) (node (node (lf 50029859676187) (lf 1135020364117164099) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 9150548926545760272430) (lf 1515697) (lf 1515697)) (node (lf 548899) (lf 1044926383820439590) (lf 548899) (lf 548899)) (node (lf 3440961) (lf 7305649328194964455450) (lf 3440961) (lf 3440961))) (node (node (lf 1315075283132653602) (lf 5829873772398985314328) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 5167996997) (lf 9150512912042392404040) (lf 5167996997) (lf 5167996997)) (node (lf 16577896691) (lf 7453115184498247565320) (lf 16577896691) (lf 16577896691)) (node (lf 3211631) (lf 115462009143366) (lf 3211631) (lf 3211631))) (node (node (lf 3154436111) (lf 7896125283639350624284) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726248130400632900) (lf 725156514947497992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641238713) (lf 693631312992616460) (lf 136905641238713) (lf 136905641238713)) (lf 927825091356811288)))) (node (node (node (node (lf 1630359) (lf 819741997224189982) (lf 1630359) (lf 1630359)) (node (lf 11879686289) (lf 7600842271570151194654) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 1157560353292206088) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135045111048782010) (lf 1098955282677530636) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 26939175837705) (lf 963870381587218467) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389107765) (lf 9298086847040151207976) (lf 8389107765) (lf 8389107765)) (node (lf 14832853149) (lf 1157559254720086038) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 13288128532) (lf 3457297) (lf 3457297))) (node (node (lf 51129237069845) (lf 1135026961187029027) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468220762355195970) (lf 7896107283534492270646) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 62129453998121) (lf 16510099574) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539273) (lf 945840589646626842) (lf 3539273) (lf 3539273))) (node (node (lf 12282355879) (lf 8043618169236979400728) (lf 12282355879) (lf 12282355879)) (node (lf 122609439695047) (lf 9150666036628746534988) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664461493) (lf 6051225685288554807304) (lf 139104664461493) (lf 139104664461493)) (node (lf 3244411) (lf 1098987168514752580) (lf 3244411) (lf 3244411)))) (node (node (node (lf 110512261243017) (lf 1144001175226966046) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 7600959365160463040542) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 88520215658510) (lf 8120901719) (lf 8120901719)) (node (lf 69827243728959) (lf 1107963581577723918) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1243039680132513813) (lf 1144016568389681187) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341791) (lf 8855392013067104190508) (lf 4228341791) (lf 4228341791)) (node (lf 17114587355) (lf 1157540563290570778) (lf 17114587355) (lf 17114587355)) (node (lf 3277083) (lf 1126027458379579412) (lf 3277083) (lf 3277083))) (node (node (lf 52228882915343) (lf 6862891436130552741904) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259970569) (lf 9372026953419035902006) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150634525732254580904) (lf 1157552660871446598) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473749) (lf 127554355527716) (lf 3473749) (lf 3473749))) (node (node (lf 128104447402121) (lf 8043492070646436053020) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965201) (lf 9298239990318203011150) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537855774774) (lf 135249057988616) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 756683904920084496) (lf 9002956974950468698186) (lf 756683904920084496) (lf 756683904920084496)))) (node (node (node (lf 9887797121270329483274) (lf 927836086473162787) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825655833) (lf 9371927861033094037534) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 1098966829294845966) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 127552879132686) (lf 2105597) (lf 2105597))) (node (node (lf 31337759301641) (lf 1135019264605519907) (lf 31337759301641) (lf 31337759301641)) (node (lf 516153) (lf 8855355985369596788782) (lf 516153) (lf 516153)) (node (lf 2105567) (lf 1107975679092113444) (lf 2105567) (lf 2105567)) (node (lf 3326247) (lf 134150485868566) (lf 3326247) (lf 3326247))) (node (node (lf 270367) (lf 7527172381168909221904) (lf 270367) (lf 270367)) (node (lf 43435877294091) (lf 8855401027962940342330) (lf 43435877294091) (lf 43435877294091)) (node (lf 201219084517422) (lf 1157559260223012968) (lf 201219084517422) (lf 201219084517422)) (node (lf 3309923) (lf 1107976775717650470) (lf 3309923) (lf 3309923))) (node (node (lf 1523886) (lf 7379535384781250838556) (lf 1523886) (lf 1523886)) (node (lf 133605361361107) (lf 9150666044325327929434) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372058511608756486326) (lf 7748272099076415275020) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1134986279256350736))) (node (node (node (lf 43433863536651) (lf 963865983540641827) (lf 43433863536651) (lf 43433863536651)) (node (lf 1531963) (lf 8043618178033072422952) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 141302814277652) (lf 138003407790235) (lf 138003407790235)) (node (lf 3449251) (lf 7748542316153569624078) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 1117009263874179107) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 9150666020136072118318) (lf 2105521) (lf 2105521)) (node (lf 1990887) (lf 1107976778603741222) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 9002749782979330211866) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 8043483061248158040088) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724082829) (lf 9150548940839411433544) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880275) (lf 5682236760618164142088) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 137452242026566) (lf 3482023) (lf 3482023))) (node (node (lf 12819226791) (lf 8043735265026314502172) (lf 12819226791) (lf 12819226791)) (node (lf 134705007206611) (lf 88519813005320) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854497302812229816) (lf 747674508521160716) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1080947480969109528)))) (node (node (node (node (lf 22541666230281) (lf 927828389891694622) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 1157507577001721868) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615709) (lf 7748524300655548481548) (lf 8389615709) (lf 8389615709))) (node (node (lf 82209907429036952849055752) (lf 1135007169977434147) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107381) (lf 9371909852132142661672) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 1157562553255018518) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 16375513108) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280084) (lf 1117024657037197347) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893181639) (lf 7896125297933001785398) (lf 13893181639) (lf 13893181639)) (node (lf 1621361843598065704) (lf 141300800766020) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3260747) (lf 1125984577425801242) (lf 3260747) (lf 3260747))) (node (node (lf 22542605918217) (lf 9298086838244058185752) (lf 22542605918217) (lf 22542605918217)) (node (lf 936862535504150670) (lf 9372062994310682837068) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9298276040563618382004) (lf 8559982879317617229832) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3416479) (lf 1098989367538040900) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5033271307) (lf 900812289283219496) (lf 5033271307) (lf 5033271307)) (node (lf 101717107859607) (lf 8043699237328807100446) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 738678859104550926) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634616894) (lf 6051225688587089690638) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 47832447000599) (lf 963880277192015939) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243487) (lf 9372080991117006307372) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 747687708901818404) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 6125012669280108625942) (lf 3408159) (lf 3408159))) (node (node (lf 52231030431767) (lf 7600770206279531741200) (lf 52231030431767) (lf 52231030431767)) (node (lf 128107132035271) (lf 8855337977568157040698) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389533741) (lf 1126008769299300422) (lf 8389533741) (lf 8389533741)) (node (lf 3318163) (lf 945846087204765732) (lf 3318163) (lf 3318163))) (node (node (lf 128105521160357) (lf 9371657643955939688476) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448465) (lf 9150666041026793046100) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 1125974681821151240) (lf 140204444672183) (lf 140204444672183)) (lf 810727101253836816))) (node (node (node (lf 94568470151309) (lf 1080958476085461027) (lf 94568470151309) (lf 94568470151309)) (node (lf 3825541145) (lf 9372080983420424912926) (lf 3825541145) (lf 3825541145)) (node (lf 50033349713947) (lf 1157562552718147598) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 891790796243107854) (lf 3187075) (lf 3187075))) (node (node (lf 828750302635278472) (lf 963883575726948387) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564857) (lf 8043708253324154880046) (lf 1564857) (lf 1564857)) (node (lf 2105565) (lf 11141390374) (lf 2105565) (lf 2105565)) (node (lf 3391797) (lf 1044917583901917206) (lf 3391797) (lf 3391797))) (node (node (lf 1319071) (lf 9371864802941729341456) (lf 1319071) (lf 1319071)) (node (lf 12175256454401242972170) (lf 9150566947541339553850) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 925801) (lf 1108019659557224564) (lf 925801) (lf 925801)) (node (lf 3309929) (lf 13288128580) (lf 3309929) (lf 3309929))) (node (node (lf 11068316686594672459788) (lf 8855274910680699322396) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 133055269994707) (lf 9372063014101892137072) (lf 133055269994707) (lf 133055269994707)) (node (lf 113643749955258445145505848) (lf 891789696731086860) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 783709901133471768))) (node (node (node (lf 9961593105864873598986) (lf 1116988373152940067) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16845873339) (lf 7822320299542938452008) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029609626) (lf 747686058896179222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 10066509844) (lf 3178761) (lf 3178761))) (node (node (lf 10404369013426501148682) (lf 1144030862041055267) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 581699) (lf 9372080992216517935150) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 1318980) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 747682205102555162) (lf 3260741) (lf 3260741))) (node (node (lf 125355869667493) (lf 7379409281792660979736) (lf 125355869667493) (lf 125355869667493)) (node (lf 990906280989769868) (lf 9372026963314640552008) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727597867061) (lf 7748272096877392019464) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277175) (lf 135253487173706) (lf 3277175) (lf 3277175))) (node (node (lf 3288719377) (lf 9298140883638609985564) (lf 3288719377) (lf 3288719377)) (node (lf 134154915848402) (lf 725164211529007112) (lf 134154915848402) (lf 134154915848402)) (node (lf 69827377979483) (lf 9395798028) (lf 69827377979483) (lf 69827377979483)) (lf 711654507528044572))))))
set_option maxRecDepth 524288 in
private def p28332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cdc32b8b3b2152195432d8b370cb22ce4093851514e200d44a98037132a42c485684e909be0e0c32a865b166e0edc32c8b39088a056c32b8b3b008e027c34986950d2e19d433b86790d721ab4378874701b604fc4ea805d200d04fe05c86570caa2cec32584d705f20b94247829d099e048416d813f01d2053c51641278caa196459c865b166e195c59d84e909ca137c17c82f30a7e14f45568b21216e42d41c1804700b601744a989d502ba082c247829d214e1a4c33a86b90242048c0938445132a42ac00480e2a16f195432c8b3909ca0be417982632162428285ac6550cb22ce4594843d0cae2cec2be865b166e14f4590853f155a192c17b82ed0bc21e1c33b8695216a304c3668c1512a613ec10585a50b36429c27b81eb02ea14ca85ac6550cb22ce4594843d0cae2cec2be864b0bc21e1c33b86950cb62cdc29e8b210a7e2ab427484df215a0e0c853c04700b6254c0ae90a6a1673f7c38250b184c2098c5388037132942be2bd8402a15b08241058a71006a254a855c4e505f20bcc07350a98a7a2c82093c0e90caa196459c865b166e195c59d864b09d2139426f82f905da100c093857b13aa178408987870a7e14f433b8aad16421a541c1805b12a6082c853c3b7013d42962318d42a1471e143cec79f0f39428607389948d9b13a417c82f700b602aa0b6ccd31a4e1b340b650478d961c0639f87008d9b1b34823830ca13f15fc68a509d8afa345284dc17504554266184909789e21be484ac7910e9d424e27282f905e6038c00480e6a1230bb417283d1050d40fe2bc903ea11f0c04021835ca11b0e246a0466987a6001439687730cd119fe3c8867ea117403c0c6503f8cae1954308847507a11b5e36b903f062d42261108172857708540ba81c284b310dc3288259057616b416d85df20de1bba843c3c10695421626b83a2a1070b9426b8150a10305840934749899e1d241f9507f899e18fc3d38740a0fb15c427c507b8aea09322b5c65b0ad541e637682daa0ef157c2ac401b8ba2006c2e78577064610aa83ac56f0b9d17462e884f70ba941ce33e874ca0e3063c124506f8cee1e1a836c4cf0d721e7c3a1506b82c2127c02e81288e931d0c399c79f0e6519ee33d8749099d1e9e3d487a68d4b1e54352506988aa17e235ac77d0d69419e29785faa0cb058c82d84e505f51b863c486e0a0c715d427c506182ea0a9c116505f8a0e13e206fc16301bd417624e86309f8b1aa47e284f0a0b7058c072414b82be0b1c0a5401b8a16142400d479b8e7e1e6a82cc07f0da6415e3be868ea0ab1e7c35c50538e5641463be8796a09f079c02f504d89fe13e239dc7a90e751c963d487248ec71e443b1504ba01e06222b6cf7d1f0215b47bf46a78ee61a9a56dc65b0cae19545de854f176d29ee32d86570caa2bfc57d853d15b529e627482f905ee016c0534a738cb6196453d8a730a2629e2804c57720111c3639f870c8ce71b5c1e986730e6141267fe86cea06b196c32c9034a08f19cc381504586c23f8c18a50438ce61b5a820c6d7063240fe339870e8cc7198c17f8707063140f618190308d6704bc07f807f0d661a363ca868ca0770bfc1c58ff2a0730bfc0b4865b0cb214c4299832f033a0c540c4870d0e7e1b5281bc66900092cce32d86590a2e14645995033860640ca81ac5170a322f32819c40b20630c641e990238e0e1e54394471d8efa1c721e8c1690cae19541e886110ae215d42bc8d151a323434680830307ce408c278502f807a40a6186865f8df2197c32ec65d0009408e18187550cd61cb41e7840b081e341400b8c8298d30fac63450078a7e2ab21e8c45b200e0f4481150278ce61b321e8c4f502d2343481484fb09fe344466381a10606196432b84f10e9e1d5432f866b0d8a1cb40b883d1043e0f942cf5023a046401c22d816909f215c4813502d86060f9c80e502b86060f42393cfdf0e4d408e803845b204640a60b490279a1a34541818c6907d640727ebc03d1fad409617982ed045d408e80384f309ee195c32c859b2043139426f83fa8d3b1e4434e40fd807a044c07e501f8aa6153c592500d82d24032397c73f0e5d2c4e1178b12a037406c278501d89e20f4480dc75520331dcc39650178e0e198c80ac75109e1404e32d86590caa2ce4599854d164d40462a68b22a01f13c436887950ea140360f7818ca0170e2469e50098cb2195417982e50b9a173c2118248a00f11c46548d09008a116c0b48667200b0dbc680500389ca137c2015001822602da7ffc75509e13ff63c886c49ff7196432b82f305da08ac2ce46858f221a12333c3010ccd3fe67e1871c8ccb1df43324ff78b5e2bf27fac5ad17753fce7f483609fe31cfc3904fef999e06846a24fed86020dbc1af466786be1c743338feb8cca00127f4cfcb0e393f9e1b08fe586323f8e7e6871a9fc31c647efc7910df13f7632c8655083e17327edc30109e13f4e32d86570a82150c57c4af59fa61b42337c4f10eae19b6337866d00092bce180865b0caa2bcc57a854d06c13f6602281dd06e63f5e08980589fab0c643838fd38cc6198633080049fa313c418c8fcf8ea23f363ca87069f97199c7e4c75309e12b0632c865715822b8c2bf8ae49f8f2ecc2a78bae9f8b19cc3ac4fc38efa1d4a7e0c7950da13efe17f83011a613ef60b4818c9f7713a4272831b0691) (q (ReplayFast.packedGroup 6 0xbdc172896b01321ea400e800700120034005803116fe0ed4349851103fe07f457d41ff8caa196c26b82e505f2054c52e865917be424c4d18263088a056c023864b03fe01b404f8c3b0d2a3fe433b85a70f0e177a349c6550cb625ac04c87a900622dfc1da800b003a0bdc17981c502d6195432d90931346056c023865717c2079c55e829b040a077c04f86dd0f3e1a4a3d4c0990caa196c4b5909313461ea484f8b7f0042429c5fa8c0d0cb6195427484d707460e3c5dc50a78cb6196417b82f3001e00443788bfd03863fe427e85030a61427e32a865b2126268c4b580990f521394274834a9a470bdc1728aa7832207f23d4c65b0caa196426b82f905ee0bcc1728017002600640a981cb0386297428284fd1a4614c45e8831f017a2ee40378c3a8133195432d896b2126268c0ad8047154e007c103909f133a429c33b8695013e02641d6806717720c7c3d450a7840e007c32a86590cb62f7c131844502b6192c27484e50d5a1b643c380db0172429c1a885110352177c0c285a71ff1429e32d865509ae0be4172831f00262ee45fa815300de297284fc6550cb625ac55382072126268c00f865917be098c222815b008e135c17c82f305ca001c004800d0016054c52e909f013e1a5433b86ad01b6428605d82490069427e32a865b09d2135c1d683a3177141b60ad80dd013e401e35687890d293fe632d865509ca135c17982e5085e09445e880bf0069348e32d865509d20be417b8327001a0c8c5dc80a916fe25ac010806f17e91ea632a865b09d20bdc17c80a912d613941da834b16fd1b8e3d486e2998f0be417984e501c5304e8368120981313a426f86b9145a2e7e02383829737098c2ee80dd0f1a2e3e3a586b0963b0cc4695840b1a4528b614e81228e2b28b438a8d1d066a349a544c65b0caa2a242898b1c9513196c32a8a8916fd1a5e35687890e8919e633c869696730e245dd46bd8f521af259bc65b0cae195452f853d14b92ca60b38cc6955b196432a8aac964313fc2ce4aad884e1732516c715066e28b24afc65b0cae19544af8aad17c12c7628c8aa6961313fc0c04b039a560dbc6a44a898a2a2a2255fc6570caa19645f1865b17c213a427283531706144c0108c129567196432b865517c616b45ea4aad8a822afa547c083010a29ee57f85511779257e32d865512bd29c617b82f305da0b94005801520c928b61998d36933b196c32c853b0caa2f7c4d18aa716fe14640128c1292bf14f42a18abc8447196c32c84e909ca0bdc17981c30696141c298403392be267427d803305da0bcc115822293eb0a1c0eb499d8caa195c5d080330cb22e7c17982ed045a427c58441b78cb6196428381b70a651a6e33e869a8cd70bdc01986550cae2e8432d8b9b05da07ac335495f8cb219545cf865b1736257c54785151a21257e01982f705e6073400581c48067195432b8ba10cb62e6c33581e70065088e32c865709ca137c2ce859f0ae60fea019c6550cb62e6c2af803283e300640e54033844607c432a8659173e195c5d084e509be00cc2be8403171d228632b865519c6187468d87558c261cb614283d08067344432d86590caa2e7c54782610a760a5c0b5803283e3344414b865502d619645cf865b0af6088c547853b04c200ce32a865717420bb426f82f9025627d414e815909ca0bcc019895f03e2007445041f18cb619545cd83b70412192c17b82e503561b6433b86950dde027416d806703e207f453d40338cb619545cd82090cb22e7c32584e905f20bdc055801d006606ac4ce86db088a19e43c585e0844719541118b090cae2e8432d8b9b02ea19ae29f8ab2852f13f432d86590a0e06cc29942238cb2195432b821f1a2213f446d88dd0cb60bcc17282230b3a13dc2b785730a6606cc125803509e2087c32b86590b3e195446e8b9f0eaa19ac39683e51a3228b468642238caa195c5d08659173e097414b857f02d6192c11186df0cea1e142f0843d20062e3a516c5ad079d275684b830c8e9f1d3c278499589e23fe41ae48a1803e22824a9c6b90f3e1aaa450c0e7133914ee29d84f30a711c566068c090662304a2d2c7770e29167e2d284f50b3d1bc617b82f3000e072a11ac16b046905b632d865902f205d429d412789d2137c1c14035806a400c0934037838205fa01ac6550cb62cdc32b8b3b200e00dc27d86590cae196c01a853109ee167429d82f305da426a01bc57b024e0f9432a865b166e196459c8035163a144c22088a10cae2cec45184e909be14fc29e8aad16420e0c023805b00ba254c4ea803704c209745388b0302ea05b2093c6551652137c27486550cae2cec32d8b37006a2c7429e8b210706011c32c8b390a260bcc176853f155a016c02e895313aa049c130825d14e2426c58140358caa196c59b8657167600d485446cd83ce018a09fc57309f100d601a801d0caa196c59b8657167613a427284df0a7e42dc55686cd12a60e0c1a9804700ba14444ea8127165204fc8578036827f00d400e86550cb22ce427282f905e6111485040378cae195459d829d091e196c59b83b70416057432c8b390c960be401b41278cae195459d829d091e196c59b83b70416057432c8b390c960be42be843d006f17843c287870cea19dc35c86950e8a048404d84cf01d204dc0339083145900d627484e5024e14441a986550cb6) (ReplayFast.packedGroup 6 0x154457f413d827a024c61c80d5187504f660e80d5183d047632a8657015625b43358081076e0bb426f82f90256281c32c8be30af6424c4d282630d86144432584450bc21e343a586b10f0e1e243a2815b09ae0b945fa8bf117f2036c08e80b9099e054c09e8a5e8cd70204105864b0cae195432c8be30af6424c4d282630d86144422285e10f0e1e241db869502b60be427484d705ee0b9400e800d00160024003809d02a60e8c0fe8a5f177a01e457f40ab85f213a417b866b01551b7e32c86550a0617320efc42f03bd1b0e17c86570caa19645f1808109ae0bcc1729093134a1b0c0058009000e054c52f86df1706144c64980bb04922cea36fc6c3001a1b7627484e506911b0e32a86572126269432b865505f213a427282f706a62afc5c1896d0e2a004c05446bb8ae63fea35cc56f09f61aae28184f88cfb13a426b83a083bf195c32a8ab303be2f5233bc74b0d7519d617e909887e315bc27c41df817e326a042c0851402279407b89be810b021451a80ef16c505b628681fc824f0e641b5411f8cfa1b0a042c0f501da295a040c65b0caa137c17c82ed010202140958a04810b020432a865b09d20be417b82f305da0b940b680b9023e02ac832896b13460214019805117e2035460e408589d2020404284df06fd047e042808109d2137c0ef81590cae195432d8be1091e0a7400e812717860fc408f8121010213a417c82f700a225ac335c007014d077e1bf866a823f195c32a865b17c2123c14e801d024e2f0c1f88777134619645ef844504c6047c0ef857b015a409458841df8d7219d43c286550cb600740938bc30eee268c32b8be1091e0a741f8865917be1114131811f015a2c4404280810c9613a426f82f705da17841bf803312be07ac0ba8a89184e020404284df09d20dfc0ef8032823f056408f43f182da02e432d865509ca135c17c82f305ca03a40a78a5d01de1bb45ed4127810a05b405c86570caa196c5f0829d091e19645ef864b09ca137c26b82f905e60b942be843d024e03a40a78a5d01de2f6c23f847b0bfa0f3431387a10cee1cd41f880af0dbd049e32a86590cb62f7c32b8be102da02e414e848f09ca0be417986dc810b05b405c86570caa196c5f0829d091e19645ef84e505f20bcc04280e90d5600740938bc30dbb1b7c21e815904c602bc08fc0dd12a6047a355c65b0caa1aac0938bc28d57195432c865b17be0bdc17282ed05e605b405c90651346098c22284e905f20204055896b0cae2f840ac864b09ca15f40578c0d0cea1aac3c280dd0bc20084288835316fd049e32a865b010a049c5ed84732041049e22d812706d1025e17982e50492142c126408582da02e432d86570caa135c17c82f305ca053c52e809717b603bc3bb89a3017600d40428cbd20f61842042c6570caa196c5f082ed05ca17f43018084812f05b405c86550cb6139417c82f30dbe195432d80970dba2f0c0578c628eef05b405c8cc68ddb1b7436fc0e313451b7632a865b05ca135c0b680b905f2053c52e865717c219645ef864b09ca137c2228263017a2f441ea842d08fa169c2fe86dd0af60fe236ec29d091e189c85185dc812f195432d82e509ae05b405c82f9029e297409881590cae2f8432c8bdf0c96139417986dd178615f421e80e3012e268c00e80bb015e2e6c01a85a704991b7632a865b05ca135c05c82f9029e297427284df05e6038c4d180bd17a20f541fd40978caa196432d8bdf05f20bcc0b680b909ca038c4d1826309d20bdc04080ab12d6195c5f0829d02b2192c6068ff90cea30745fc86ed012e0b6a0b6c16d024f0204093416d82da020417b82ed006607ac4af416d810213a426f838302da267401981df133a02040048c1e83bf196c32a8051005e25aa0b6c6550cb605b436e81df162202b43bb46dd933a196c32a865917be2a2429d80091925077e4ce816b16d219d436e86550cb605d455e80070cae195432d8be1053a020427482f905ee029c4b5804f040a077a0b6c6550cb6195c5f08b690cea19645ef829d0dbe05ac5168b11177205b40ba8a8918ed2ee632b86550cb62f845b48675091e0564040895f181219aa516c57f04ba08924cecb690cea1ae45168bb90caa196c17c82f309ca039c4d180ad162213a417b8081015625ac5bf899d20ea05d40278abc945b195432d84e905ee0be404080ab12d6195c5f0848f02b2137c5164c0d8caa196c27482f705f20204055896b0d72195c5f0848f02b2137c7fc8a2d981a28b27fcc65b0caa139417c82f3015e3fe283ac6550cb613a417b82f9010202ac4b584e505e62fc40108ff981ce268a5dcc6550cb613a417b82f9010202ac4b584e509be0d2c5dc8c0d80a20e0c3354bb9802e307a5b4c6550cb60564040865917be192c27484e509be0be417b86ab0f0a424c4d1844504c6036c06c801d015e02ac5e1896b00422dfc1a984030af614442f04777a126268a36dc7770db52bee0f3817e8f53196432a90748d5b15cc2cd46938f121ab20ffc3fb0b3d026637782da810b0a1c5b440818caa196c84989a3013207fc009800f010602145dc808119120e2464581d300b60d9a040c6550cb6026484989a303fe020452e8011001e0bcc17290a083ff195432c865b17be13a426b82f905ee0bcc17280a90012002c017802d02a62a2429d8a5d2142324a04cc6550cb6))) (q (q (ReplayFast.packedGroup 6 0x196c32a8add15472bb42a68af095071aec551851315052cbe674840b19d9280632c8a01165d2d0631a861d00352cfe1c6838f1a612cee30e8d389513102c6aa4a018cb22a2481a8a00812f3114008809696670bfc18a418d8c6a0632597ca8916ee145454046c582e613c484a86c4812f025c0098c4494f70b94179824b14be29ea596c55f18a92c8e31a8035143633c411c8c9288c311848528cb688c3118422e8cb2963f00d48098d190b5240445544b1b806a2c6631a8d189627157c6884b118cb6195c0408bd90c022d7257fc65b0cae02042ff8bb6812f13dc32b8655012e184c577c28507a2338a54bca970a2e2dc256fc2ff06321564569cac70e112b4617f90411f791e1e32d86550f0d2b2632b865517562eb42ff8ba48f2f195c32a87970c062d6c2ff8b58958f1df43b849e58cb619546a48d53071211744f24ab3956642346a54ab39ace355465e8d4b08be40ca553c0350a9a2caa550cfc10df52a5629e803295270cbc0ce853a951f14645da49e59f8e2b7a3cbc6570caa27945aa40ab8c123f2c3cb4097988a02ac04b800f030d228617f8fd0912f0e141b546bb8cb619645bd8bd70a322a820c3c6590caa139426b8ab2812f140c44b86f10dba025c68d8a7b19c61b7437884f709e6344450d8187151e298c0e7855f137e228468a817f0d75298e32d86590abe298a547c55f1535061e32d84e909ae25b454a81870a9e11cc1ce8a9294f729746884097801e025a44bc50305ca0bb41438d1b1a2229cc2af88970c021bc436e89be94e7063468848978cb21bc436e8a731536145c28a8b40831b157c04040ab988a196c27284d705e60b941258d0505fe02ac214800f14be2a3c01a8b2b1a32225c31a854d0a9e063467e40ab815607b468282e505e6092c68c8a7b153b003c52f4a7b85fe00d431a8cfd02d2422a055c2e505e6092c27b84e909ca135c17681d303ae0a1c007842f14be29ec1f1839d020a023c055805b154e13a426b839d006a196c809901f0b522a72553c65b0cae2cbc595853d163d2a7e5478aa71a792a3e54f8a8e957f2eec5718abd8a9e2ed2502c65b0caa281456e4ab3812e10ac2e84aab964616ac5d44aa98cb619645e685ab16552a9e69a840f19112a7e2058411191d2a2632d8a88953b2b148058d4894bf297c6714a9b9436196c32c89bf0c0229cc5b28519167d26fe32d86590cae26fa54ac65b0cae061c2a78aa50bfe2a82547cd53081a326a544ca9b206a2dd250dc6590caa02045448a1b0a2e2e0253ec60920a60f4a531caf714c614645694a7b89ee11cc1f14a718cb219540408bd30a2a2a7a537c2ff1fa929b6205901b07a5297632d865914ba2ccc58c85151635297e68c82391905297632d865914da29bc2898a6694af403c0c54a47965629ac28a8b2c946b3524698865509ca135c0078c8b085e10445784a2d95262a542898a7c9437196432a8a891551285e31a855a8dbf196432a86de940f196c32c8ae315c2144c5684a05975a153c5d346df8dbe28142d585a9158d281632a86590dbe00d42d68af08edf1e543b7418da0820632500c513153927965e4860117951d663ac84f0937f2f74552851916f9180e3028603003526964d18bb30c022ec24d1c6570caa2d245a785ff169926761b78cac929715344a5806f143525b62a9855101011d4e3a98fda92d705a4825495f8cb619545258a470a9e285a4a9c8f109e11e862788fcf06291e1e5688b730a9e2db2347c12f0ccb01fc00286650d1d1e160ac80af04be03723bbc58b0b2a13e239ac217014d1c562ac835d1fe21dd2376c4b70c911b7e5648ff715dd0d3e1e5821d01510d361a684e3069d0abe157862e8daf0f0424984ec8d2f058c0648152891b195c13885910bed04ae0b0812a83bf15d4355416d85de0b7c0b6405182ba01442468122823b098c22284cf0d2e036200dc01b000e047417982ed0caa195c27284df08062f1432c8be303be195432b82f905e6139407389a5023a006c60a8c7901aa003c64b46c38aea184a358c6d703151a660fc81d681cb1424072466b8aee1b7a2c0c2610355077e2c08b1281cb15dc7ee401b89ae0b9400d800b001a13a417b83a303fa19aa00dc6570caa006c5c182f909d2139426b82f705e60b94054896d03be006400b80e502a6269452f802117ea01b40fe8afe83bf077c27482f70036196c32c84d705ca14ec1d18aa70cd7195c32a8bbd0d6202020efc6550cae006c38a8b82803719ac32a865700362ef209ec74b0d31006e32b86550102196427284d705ee0b942a88aff03fa29c40cb8015001600644d28b3b0036077a08ec6570caa19645f180810c9615ec3618511212626940ad8263088a17843c387890d2a0474023813d005e25b410583b7013e008400f8b83155619ac5de8d230d6119ae27484d7063e0e8a017c65b0cb20be427482f7015200bc016853a827b047402386570caa19645f1857b2126269413186c30a22192c22285e10f0e1e2434a815b0102019c04d8a8f12d9026e10583b70135047632b86550cb22f8c2bd9093134a098c36185110c9611142f087870f121a540ad808105f2139426f82ed0256281c055896d04160edc335811d00ce004c04d809d00a200845d090871705047604086550cae02ac4b69093134a13a426b82f705ca047409e8017002a0e8c0fe8a7a8d63) (ReplayFast.packedGroup 6 0x311400481ef039625824f2c18505ca0bcc12584e509ae10a432d84e9070a42140078a5f153e257c01a854f1655258e26f84d708f2061417282f30496279436f896d12c62812524c5750c21175601786590caa139426b82f305ca092421585d4947b196432a87070da20c645548fbc8d8b139426b84f509fa1b12516c2850c291cb601784e509ae40e427a84fd0e5a11cc362c3e30d8a10ba396c02f207213f4396800912bd259e17f8319163a0c524b2c6570caa0a143c3861492c7102c686495f94be2a7c5684951846e101456846918e7e1a42396c02f0cb6196427484e505ee0bcc0e1834b0a711b1617b82f3012e00240e1419982ce1b120c3c4110631025e017865b0cb213a4272853900120d2a018c2ff060634d2017c02f05e614340cc82f70a0a1cb2017c02f032a0662017c187012e019c27484d705ee0b941d181fd03ae00bc59f8aed15464242017c09700ce0b9417b81fd03ae135c27483a3030e13dc17c803112a2257c0178153020a03341f1495f8a063462017c2e505e6140c125809700ce0bdc0fe8a9b0cb6196432a802f12ce25942d5901e805f025c033802e92a30b9417980310a06092c04b806705ee07f40eb84d709d20e8c8488ce919f20bfc54c895d1fc900c604b806705ca0bdc0fe81d703a6135c27483a30332061c27b84f30cb2195c32a82f905e607140e58a2d03ce05d4053859d12be4244551803103de2b9c5728a0712a1257e03382e505ee07f432d8cf119ea257c2af8ac100da258a513ca2700de253a516c199012e019c17c84d705ca2d340a94a2b83de33e24b3ca4b00da259a4b2ca4900da2592347c0410d1d257632c865512ba3fd401a495d8b5216bc5934951956a33c20ccc1990a0e34440cc850d09ae13a404b80670746142c4ae8d3d071e254418e495d8332143426b84e9012e019c1d1895d14360c7459f8a65071e18d46a0495d8332254628685070db9066604b806705ee0b940fe8198929728ac0378950864328f4037895c863b196c516831d0a3214545b6431d8cb619645da851716dd06660c3809700ce196c32c865505f2074c1908a710a0a142467c8d5903de298c18e8961071a35241b38aa314f2420c4a5819894e30c8404b806709d2135c5388ac519f2140c1d18aed12c233c2562ca710642075c0c3809700ce196c32c86570caa13a426b903f21220e8c5518fbf167e2b9c4b08ae5156a140c29d8d3d1ace352419785ff0086411255ac097167e3efc0c3903f0cb219542878d371aba35142ff804306c21c6c3ca87070da20c648068aa9880a08dc2e84321830e29c45548505158a1b7c55a8321207e298c6784ac58b4e0bcc172824a956b14140c386df064210845318b231ab92aa653885a7012e019c27484d705e60b9455483a315da092c54d4aa994e2169c0eb8187012e019c27484d705e60b94125909107462a6c59f8aa388e60daa54dcac50cb2195457385ab15c529c65388ce29533025c27b86570caa0bb41728287194a1844532804108b60d846754a8f83ce0e0a538c1ef012d29960c384f714c3195c32a8a4588e21842500c471050d16d617f83190b6a1c2c3bfc7730efd05ce0b381728f331dcc3cc49618cb619645308ae30a2a2b820ccc08115fa14545324187830e143417b850505e61cb404b8067030e143417282f703fa075c57781870a120b9428682f30496258404b806705ee07f40cc84050a0a2d3c32c865512da07bc6788cf919fa18d40408bbb0a2a2a624b0c329030d1e1e23b83d08333061c28682f70a0a0bcc3968199012e019c0c3850d05ca0bdc0fe85050f0e0c844b68b628f0f066404b8067030e143417282f703fa196c32a896d154506660c3850d05ee141417981990e5b00340e54199812e019c0c3850d05ca0bdc0fe81d70a12141432a8199140a0c843c38cf11ab207bc57386350e5a35723c3c7870cb619644b08a1a8333025c033850d05ca0bdc0fe85090a0a0bcc18e8325140233c46ac81ef04961b7a0c3c4e509ae061c2858429012e019c27b86570caa0be426f8a9b0c261844142847b21062da40cc4961945a2a3c503419989ae13a404b806707460d9c285850712c206640c981cf156a2dc4538838f0a9a2aa469e4961812e019c0e98add14f22d64522806d12c12a6e26b84e9012e019c0c383a30a16141c5ad81d703262d945788a890dba29d654d8a1b0a9a29d25b2c18716b6075c0c984e509ae142c214850716c92dc61c78d3695572aac5d64b5b830e142c5ad8b69802a2a7a5adc4e509ae061c28584290a0e2d6c0c98b658dba28046884b5b85da0b9414384e509ae061c285842909d2025c03383a303a6281459f836706d629e40828add16b301c403c8940830f2d6404b806705ca0bdc0fe81870a061b745a68b5b16c7298c6884b5b96b2140c0c38b4d0dba025c0f7806705ca0bdc0fe84d709d20e8c32d865919e22bb43c38a1b145a2a3e2a78a8e945b196c32c8a2c96b3025c03382e505ee07f426b82f3049613942148b4b165e07bc5a7c6df1a312d2e03382e505ee07f426b84e9074613942148d05071e2812523c65b0cb2291a54bc4770c2129d654d86590cae2a5c3008a750a2a2d2a544cd411512359a597cb2f19f12d3617b82f30012072a55ac65b0cae2e9c5d5853f15692bc669b8d5908163532541c65915052bb61c78ce895bb)) (q (ReplayFast.packedGroup 6 0x3c197819d153e297c35840979a0a1b4404b801501a20a5c017865b0cb2195427284d70856173427a81b78a6606dc11140978da203442ea80310dba025c0ce872d071e25b44b58c408e5b269467146dd8da2003c2ea46d18dba1b4439680151a36135c27483a309ca10a454f8755147a28d2396c0d1052e2ca4532872d1512352c3cd8c5e8e5b346427484df0c6a006c040853d06f600ca368c4d709d21b741d184e50852034417b82ed05ca07f43688c4516960e3c0eb8b2f050e07bc39689628dbb00440c6cd1b001e2582068cd0501a2063432c8655005e15dc2e6840505fe195c36e86112012116c238801114ca0c6438387950e363114684804306c11b7668884d709d203440c68577005e402400883a30cb219542e684050b9e0bb4172890b15460a1c36e81d7031e29d44f2831c9217135c27483a314ca346c17f8c451a12010c18c87070f2a1c6c53d47978c3a157c49140d1831a034401786590caa139426b87970aea1ea62e785cd0856091c6714797831a00bc27284d712ce257c3cb84050856091c3d48d1b09ae13a41d1890b06d6116c17f8d0d12ca3112485c4d709d20e8c26f847914ca195c6868d151a12117430e8bb08f2f06344af86550cb2174412384d709d2259c1d182ff12160dac22d87971aaa327c62f840d12c91e5e0c686590caa17441238a3d0f2d242e32a86590ba2091c532890a92bb1174818490b9a361e5e17f86570caa3434641840d20620c6438387950ea213c448585ff121d063632b865512ba1e5c0c68579148906360c68d1a8f2f25744d1836b08b6259c3cb8d591a9a3154502c38f20651e5e4b38a3d1346257c26b84e50852346427484e506921e5a4f2c38f18bd268e26b84e90746259e008895f81a2338a4aec0d109d2139426b839d19c600445328d1912ba0054217495d8dba34443cbc2f90cb6196418e8797031e281450385a915791c8617c8d188de3135c26f847b09ca10a417982e5049a2a7c17c8ba51aa6352422f8cba85f3257432c86551555063627484d705da0b942fe818d0e421bc44af828703ae07e41d1801509ae139421784e9069219544b382f9071e316c6248a790c6a0cc45bc49679ab2324c31a841113c90be626b82e505f205443cb863518b632ec64d8d2b025e0cc451b47978cb219540408bbb0a262dca390c2ff01a213a427284d7073a259c390801114ca268c22d8797080a10bc5388d4518aa010c7f3479789ae13a41ce80d112ce00445328a7d0f2d1c8606884e909ae0e744b384e500222994390842f14fb29c4688479b808629ba390c0d1031a13a426b839d12ce0044532827705fe1e5c5388d451ab23154021863514fa116c1b086090f361c8253ec3e307ba15cc8014a719632196432a84e909ca02045dd851314e22dca3cbc79705e60b94126895d1a3129ee1b0855f15fd1e5e32a8bad0c6a352462d80430f2d29e662d84111875299659f8389189928d632b865517562d1c3008bac92cf196432a84e909ca33c467c8ceb0c6a0e240408bbb0a260d245b9495f89d2135c551801107451e5e17f8ac90632116c4af418d8de22da4378818d09ca135c21482ff09d21d543cb81d708b607e41d1896713cb19540408bad071e2cb23aac4e509ae10a417f84e904ee00441d1836b08b61d544b3c6351aa6316c4b2c38f20611d5617f8655175a0e3c53e8c508de3034467c863514e5063627284d7085217f406884e909be0e7423c86f10eaa2a7c578800f031a0bfc6a98d4918b60e2422e804312ce257e7f183608eab13a426b839d15922cfc4b68389189a35240fc863514691bc626f84d70bfa11e42728429165e33ac1c48ac881a3195c32a89e509ea034437887551a811bc64af802f02d2279417f865909ea19542e782370de217324afc0d112be40fc68d46f1880a1bc21e8c96507a11be614281d68da32a245a58c44862b0f4455940d19a0a279427a802f0cb2195437c818505ee0b9436880d12122257c23983148df3173c2e68405046e0bfc0b486f18de2299418c46f185fe05a480b40ab8c6a02aa18ac2ff01a2279427a818509d2135c1b5836907c20f8c1c283a306da1b741f284050de20c6438287910df20c346938d2b0c6a286a068cd0513ca0c5427a86590caa00bc2e685cf030a402406885d494cb25b4845431582d23efc27887510f2a1c1c0c282e505e6092c27484d7073a0bdc4b08a6506320c544ae832f001e35640fe8c4503de281a532cb3f14c9258617282f30496297c58d495f92be2582538c00906a1279668289e5005e061480480310baa003c4d28a3d871e31124d2c16909e21d443ca8a3d03de3112361c3d1050a195c32a86c29347268c30189a494cb003c6224a4b8c3a355a4d2c6570caa26924f2c9e51496061427484d714ca2a8c1d186f10dba003c53d4a6593ca40fc68d84e909ae0e744f2802f09f234142b98d190cb2195431a8d111a2a34242ed8b38949742440c28d0505ca0bdc368c1d703da07f417f818502d213c43a887950da22a747de495f830a0b9417b81ed03fa003c0c28a5f05ca0bcc12584e509ae10a454f865b12bd279627284d70852061432d82f705e60b941258d0512c207b40fe800f14be2a7c4afcaa712bd25860c284e509ae10a417282f3049634444b0896d169d25860c28d0509ca135c21489e505e60bdc5028a9f001e) (ReplayFast.packedGroup 6 0x1c3418c475386ba1c743a94a99878615a2544c3bd0ad129f62af851c94f717dc29d4a798ae229d627d84f894e308e40634a6d8d161c0a532c19f02dd291680b8a3d87120c6251bc389062528d600980171c7528ae11c8fbc940f1b0416d49f59fc60d824cac30106de26524f2c44b0bed269622d83d293471b9c83c4967833e25aa4b2c331062d258e19b8d9c8eb71d6c2784961a0460f3a4afc3e7061925761f48e8892a7089c0d78b0892170f1405448a1871629ba3d4cf310e8e392a3cfc333062d1e6e1b783e906191e560d2816e8f2306740b747898e3a0d823c2c2ad0c611d5e1f487568efb024c7f5868700ad1dee1ae87799fc20c223b9c6fd0e82152a3b8c61b0aba15123b3c30300091d761b7830c8eb71cbc1e74757879e1d56393830c8ea315c4826474d86de0c223a5cff106c11d1e1c583188ce70c0c339471586021c5208ec15b02391d1621f87848e7f099c83846e98cb2419a186c2fd0619178632885e08bbf19442ef412182b20482091c159024518fe326863e860f0bf4183430b85fa0c2a184c2fd0611177632885dc82df059c0b7431385fe0c4a18bc2ff062d05c60b38170813f057404f40dd82b6037206cc15b01b1036e0ad80da8c4f193c313435d86020d721afc30106bd0d6e180835a86c30c041b046c18e961b02002c6e900091aa637486a88d471ba4351468b8dd21a2a341c6e90d051a8639f86a08d131cfc34446818e7e1a0239ec7890e791b963c486e48dcf1e7c37347438ee61dea35bc7730d6d1a7e3b9869e8e831df43b346878efa1a1a39ac7950eb91cb63c887788e431e443ad44f18eae13c2267c74d099d1c1e3a384ce8def1d1426746f38e86133a338c741099d0b6e37982da800b19c400243cf86060f3a1e9c30307a505060ab81408287055c0a1409d82ba02720c5c169031506260b4818886330bfc18c414582ae051234bc4bf0d2d1bb632a86ec8deb196483442af8cae0aba378c1650e69026e0ae809a8ddf059c84446eb805e2ab215dc26d05751b7e32b905c8dbb09b483046d992da2b6a052c1650149028e0b280a28153059405440a782ca029a094c1610251054e0af8152829f057c0a745698cb615a22b3c65b0acd159632d856481cf058c07340e182c60382071c16301c518c632b86308bf719642fd46498caa19222fcc6590bf117de32c85f68beb19642fa45f38cb217ca0a6c15f029905460af81508c8f195432346458caa1912321c6550c85190632a86408c5f195c317462d8cae18b2315c6570c5518a632b8628869f05941a746c5855641aa0d4c1a90cd70b6c37783a58f121b621cfc2db099e41cc37a42238dd60b6a0dbc2db0dee1bd2068c2ff0816257204bc4f11f861dc2045c3a509aa0e7a018cd050062025c32a808b0aee195c308847101a200bc27c90090cd6004427e8b290d89025e6828659011600bc32a80310aee173c06884e909ae0bb417282230d7206dc04b83a315460a1c368c19703ad025e27284df05da0b9434c828708e6025a29cc1ef071e1a3a23dc61d1615088e04581b701a20a5c59482ff006219ac202801114ca3f420dbc031011600bc804408b8062034401786570caa022c2bc861109f2116c23a847109fa2ca40db8cb11a623474022836f0ccd06de0458031207e338c00a8031011640fc32a86570af218442388ce301a200bc27c84fd165213a426b839d08b6139417982e5085e09340088a6505f2316c6a4818d808640ea045c0d10116088c6a08d3d0c6a006c0c681b68447022c23d803109ae13a411183a305da0b94551828703ae348c068802f0cb6196427484e50a72002c1a5447b81a2022c14b8b290446299423d8405114111ee01880d109ca137c36884f509f611ea368c0d1036f0a5c017865b0cb206da362c40514ca228223dc40307bd088e008808b811634120c6c4fb1675022e01884e909ae0bdc17682e5031a022c1d181fd154627d2045c4e509ae088c0458a9d05ca0bcc1258b1e81170b940c6803105da11ec2398287011511ee0c6803106d20344017865b0cb213943628531000e421a045c08b03ad0c5617c896d0dbd063627484d7073a0bfc01880d1005e0bdc172818d03fa311459f8d1b062a11ec20283d9063213e438384fd0f2a2ca480a447b89d2135c1ce82e505e606341258c45167e1c8218ac2e505e6092c17f86570caa0c5420283190e0e1e5438d875108f63524515804315ce2bcc2ff8ae488f7195431a8952862b00bc1f182f909ea33e451590388447003c217409788060f82018c02f0cb2195427284d7012e00c42ba86c30f5100c668280d104460a5c594803109d2135c18a847b07460dac22d86d1071e31445368c5a8da30c5426b84e908f60e8c1b5845b1a3240cc686447b8022088a18ac0d10446139426b8429012e00bc32d86590cae195427484df073a0044532831508f60a1430981d709ea14cc0c787208bab3f3436343158446025c0088a6509d2135c1ce86570caa185414280150de1088e682809705ca0bcc12584e509ae10a42748223062a0e8c1b5878719f231041c782f8862b003c111809705ca0bcc12584e509ae10a432d8a9f14be00d4595831508b61e1c67c8ced0a9a40ca18ac6570caa2bbc30a4223812e0b942fe803101a200bc32d86590cae195417b8ce302d20c54142861303ae13d40fe85310a66)))) (q (q (q (ReplayFast.packedGroup 6 0x1acc3018665193e359c65e8041025e120c36c882b105a29642d585a91f8a031a36cc54f0abe01fc6ae869109fa34bc17e8bc88907298401880e508fe0e6435984610cca327c3018cbd025e135c17281530caa020400d8b370a7e00cc50a83630d8a120c04246658cca18d436c801a8ccb11fc01883990c06298407286b308c2135c1728153070a196c32b8c9b1976010409786f31ac2187400d883114b620cc2a78664933b1a4403f46f394c200c4072847f07321acc2308c9b0c0632ec09784d705ca054c32d865709f61bcc6ac855f14b5180e30186368de700c407284fb09fe298423f83990d660e1436c8d2b19b2356417e81671f922b1c83b81ef003233e236cc635010214f430180328d67317c62d86350102006c2af861d18aa13ec62c46ad80821aca31bc47306d1180e27a847f06c60f8c193803089070bb4172828688ff298417682e515460a1c0188bbb03ad118600b80308627101418940cf8062033c27484d7157e0f5e00983a0863b00bc27c41438a22047c18e4121803200c208fc2f705e6047a067c121019e050c0f8cd4b06de34ba0a1c02f03e20dbc27c85710aea050c69441f1805e13e42b885751a8e050e2ed8b028243144c28c85110cb613a426f82f705e60dec0188a8b023f00340f841018af213e2067c65b0cb2195c32584e909be135c2fe855f0102033c30085ff0c3e188430e8101023e11041bd88d5172a234c5a2847908fe13c4081810501d23fc44f98a41096204840a186ad1a8d050e0ac866706b600fc1d48c128243196c27484df06f62354469874f1fbe135c5ca8479010200bc32c865507ca0f5c5e985cd172216a41868d2a823f196c32c84e909be0dec5cb4101819e18742af80810bfe17f432d865902022f5c26f84d708f200bc27c865b0cb20f5c2b98143177d0406067855f010217fc2fe84df09ae0bb4172810101d211fc1438b108203157c0408639019e04842308441075e187c32586f30202415408f446197d20dbc5f54121933a32ca08fc5fd0abe020406785ff0c3e188408f861d0a22048419b836f173609760068c0e8243137c26b8479010200bc32d86590cae195468f8d2906e615cc2cd812117a617344fc85a91605047e32d89fb02420dd41b98d1e8203033c30f84410c960ebc33886bd0cf614642a1861d0abe02042ff85fd065e196c27284df09ae047c12e8479162204045818a510c6e16a40a08bc7017210b212ec0cf0abe02042ff865b09ca135c17982e504ba04040818a510582050405c8b030b5616a45988bc704a20064217425d819e18742af80810bfe18042fe865b0cb2195c5888b030b522d5c1ec8bd30b362d4c0a1c3051a51047e3c685fd09be135c2d385dd04ba047c5f08478823f196c17982ed15062ae484d8b0e819f157c04085fd065e196c32c86570caa192c26f84d705ca26fc4928bdd124611045f1847917b2180c25284610e9e2d9c07487630a8a151c1d7848303b2033c0a18a030202296c0ab82c1023e19c42e886bd028202e439f81d28287056414c80551825047e32584e909ca135c0ab82c10ce21af40a1814100ce02e41d0842b0db22eec7e940cf8cb6195c26f85fd09ae11e45ec848308c203a404084a50cb22f7432584e5160618dc2d585a9166a2f3c21680b90196033c4d08a5b02b6050408f84ce97c7195c32c865b0abe2f744918925005e2f8427c85730e9e1d8c2a28b030bb6351c1b78d2892d3014c4b44abf97762afa5f0c0e500612aae555854a97bf06840c44bdb844205c25eac70916652f4e26f84d707aa11e25e8c1a102de41240c44bcd8312410c3b04bcb92c20c624d2c9a506d529862bc8a6097931dd4278816719b2285c66d4bc5a08e05ca5e1c70d16652ef60ec816e97770bdc1728013177300640fe4bb389ca137c1ea83f8976307bc0c44bad808219b2561c6590cae2b0a5d5d09706152bde3ce86f2957f2bdc32d86590caa2afa5d4d0431f792e9e22e83d295f3153457c4ae982d23f223bec03b0ef92b0e5748aeb0afe2b0a5d2cd530c6a35525d0cd5d0c6a356257ec0190385147e80a87350a3d2bde4b6865b0cb2195457b854d15f92e6e6a28d310662347a531ca6312da0c725c1c33116fd2e068598b3296ff2ccc54f870496f7124423f4b7983ae0d9c0468b7496ef084c2b44b7585a205425b9c44f088e0cb25b8c55f155615225b7cc47189213b25b6c32f0a6910c625d843096d30e241ae4b658e3a0d725b1cc9319220bea5adc6270f3a41e255ec36f15792d662028b4f87ca0f7a5a6c475154d2d2e0bd8b4785d20bbc1174b3f854e083417d4b3b9bc20fb47144b39986230bc17d4b2f996e32d417d4ac99b4a2b247a14b2d86e60dbc6ff4b2b87ce3a4a591c37306de37da58fc2190ad12c7672783331af12c6e3128485073d2c661998d9e94e33b3c2078a709617102c18b4aff866e1d321afc71d06bd197e180865f0f352bce0df8af1844e2c22577c45b20552bb61e286f095cf0fb43ae4ae389fa07041a2853495c3101418c4add86ba15042ac4adb8c321844152863085530aa43184ad184d617da564c3330e992b161848253a08e05ba127c25305be093a560c33106112af61af845b07c20f941864ab5847238e2559c45b080a2a9a556c5a50e0d2aae3b1874e95533ff45324aa78af20f8a54fcfdf06112a7632f83089537) (ReplayFast.packedGroup 6 0x137c0408ccf1a8a059c29d837b1a3e0cbc46c9098810300cc00d81f10a9e157c2b1825d006205e40cc84f5005e196432b86550c9613a426b8301070e02045c58ad9151a2e7446b83a10636023413085cd1726290c2d484370956055c1608cd90bbe1e0c3c787a7036e18fc0ed86b2870f196c32c853b162607c6019825d00620c3c0cc84f5005e196c32c86570caa13a426f8bdd176e2a9413081f10b4e173418d853b16fa26fc2208d450bbe1e2c2d2838706f62e621c3c3af06de0ce20f8c4e90332195c32d803304ba2edc32c8bdd003600c40bc84df03e213ec1bd8b99160616a45e783d71f760dbc4df8d2683e3196c32b80811732195c32c865b17ba006c0cc8501160614ec2d4831b179d02060cc84e909be0dea019c25d006205e40cc84f50cb6196427484df06f618f421e85010a7600cc040838703e20c7c5c341f183320dbc5818ccb0c6a059c28f81f0870f00bc32d86590caa139426f85cd01ca0c6c1fc8bb5170e2e8c1b7857d1a5100ce19784e90332137c1bd84f5005e196432a84e50a7a00cc2e680e506360fe45c4909d170900ce29f853d09d2066426f837b006619d423c8d631a5e0e1c66d4479860213d432b86550c22116c1ad871d16523f2221ec4fb162611e432a865709ea184422d863d09d2066426f837b04ba05e421e836f1996059c28fc36f0caa195c27a861108b6184c1808fc90e3a0a141b08045195910f6180865b11a610f223cc08109f618f418084e90332137c1bd825d006205e432d865908f22e8428f86758602066431a85ff19b22c0c0b3843c88f3020427d830109d2066426f837b0cb6135c07284790cea349c6ae836f0bfe2e5233ac4df0332135c072847909ea00bc32a86590b9a0204274837b0cb619d42ff851f9a5e07c45cb8a8b0a3e146418446758cb62ebc18d86ba87af13ec0cc8d450abe347c17e8179199e059c12e803109d2135c3a787210cea0f5c0a146758332351427484e5065e0d4c28e800b1fde33aa31ec1991a1112be0228360887b3fa41ad425d8332196c32b84e909be0dec12e8033087a15345cc425d89d2137c12e838d0062139426b836f095d10f6274819909be0dec21e896d0062196c5dd8ad68a3f234c84b44af80262dba230d06f0ded09764b68385006209745dd846089132eec531425d833213a426f837b04ba10f62a68a9484bb06640bc8ccf1a3e059c32d865904ba351c280853b065e19d42a1838785fa059c3ac874f204e3f7c0b98583061509760cc8179199e347c17e84e909be0dec0b3865b0cb213ec6a2825d0a862a2c5cb8519213109760cc8d1f02f2333c018819909f6351417e81670eb2409c3ca825c812f025c50b434987ce0c2a101c84b0a3d05e60cc84fd09fe080c6a2855f02f235146a38d1f0cb6196432b84e909ca137c5ee89bf0bb60d246a480e51a860fe414dc3e7178105e60cc8d1f09d2137c1bd84ff1a8e13f46a2855f070e0dd461684f50cb6196432b86550a8618746a586110536066427e8d4509fe351c27a802f0cb6196432a85db0afe15f46a485cd17662c340bc8ab6870f0bf432d86590de62e5c54588d30afa14643ab420389fa344480282028537079c55d42038abe020418084e90332137c1bd84fd09fe13d4017865b0cb2195432584e50de62e5c54588d304c214645b583490e7e2fb44af8b8d087a12241018d610bba17343c68fbb170e12bc1c3867a8407098431a863d16e20a6c1018b5a92bf34a41f28757a12e0c1a39fc65b11a619645cb84e509be176c39f857d07f21d3c0728fdf060e34aa39fc65b0cb22e5c2be8b8c8de7196c32c865717322a3428a8b9c8db30bdc179800d15f9181e181901c84a7094c185448386da07541b4827708b6181a0ccc19903b200c45dd81d288c3006c32d865715f22b920ffc1ed03a50666241846103fe1e1c36c848308c207fc040855f00361874379878709ea00bc32a86590332173420284fb1a521d5c63c46f39a9a13ec6a741ff83fe118468646eb8e8215220ffc19909ea00c4375873f09060c0c01786550cb21734230865b0cae1bcc22d85ff06d6152c18d874103fe248c7e441ff8606195c0ff88631f911bce27a802f0caa19642e6840507a61cac80c87410de6152a39fc48309ea00bc32a865903321734202846106da0da422d836700621bac18d83d30e5640643a090510de6181c2a3827703fe0752379c3030c3a345427f8b291ffd07fe27a802f0caa19642e7865b09ca137c172855f0a9e344427d853b07f2340468a873f0dba0f9c5614199890611842fe86f30f0e2e9418186350cb6195c27284df0332358430e8d2b07f20f9c5e0854f00622eec57541998cb2195c27284df09fe33640cc821f03fd1e1e040853d00351bce32d86590de618d400d861d0db213ec27e8d2919aa0bf40b3874f1ffa3f7c0b78a9306111b66040855f0cb2195c36c8d4d09fe0c0c6938cd302ce1d3c7fe8fdf02e60c3410f83e50b3d1bce6a983030de6358427f8cd902ce1aca379c61d0a961da4380895f1a551b66040801b0abe292a359c74f16e21d8c6ac854b09f618746b044838caa195c27a84830c22346a241c46109be135c241847d0f0e00c400c8ce28907120c68d466582d2180e807900c890713d432b8655152d11fe17f866e88c311fc1c2846114c2196c32c84d705ca00c4072839902a6)) (q (ReplayFast.packedGroup 6 0x1ba631a85b68db3112401a46d7871a0d82368c45b02ce000423b84751e663cd41e9872b071a1e22367c6351e751b1e14286150c3207542b887848d8709fc0ea468d803e1fda10ac21503ad12fe25f81528987130c346816702d21b4479546bb8c6a3cf2261c4c30d1a059c35d81691e56075c0fb86c28d1b059c0b48f2b0d760b1c34686c30987059c0b48f2b0d76392c26184bf097213141b58f33071a23c447188df112216bc79d850b0bae15d42bb8f3d08ba3cd2346c1670a3e05a479586bb1c9604b400086c703da073c36784c309720dac799838d00fe215c34686910e361dd456e46cf83e60b1c5ba815304fa08fc01846c782ce1aec72581d30d8e135426184b9098a0dac799838d11e221cc2a78b1f11cd1b1e163816702d23cac35d86c3802a054a10ac1d3042a0a8401846bb82ce05a40088f2a8d670fb418546a98366141c29b46999012013c42f467d8abe18d449346758586075a334c1e103a5147e0b4816102ca337c28f904f00163094601866901260044621466982d2337c0058c0318ce05940b187af01aa0054640465b825e024c3d946598caa0c32301c36d0619158e2b1860318851956393902a8c0705840218d0719fe0104653815f0212116c2398d0b0002000c63383e92039158e0b2815f02c2180c047800f0ac6004c1c28c81209e340c612803d007e329c683810908b611cc32b8d0a8c07073c0b2815f02c2180c82786548caf103481e4655984a00f40838ca68c9705940b080608c7b0184612456383b205940af808f070a158a301c1d9198605940af8603070a00440478cdf03da001c601860f833e062455486ce8c0707642b145a98026340a2b1ccc305e20bd40078013000e00446408d031806070c66f819f0ac61b1c532456382be058c7e68fc10632062c05f80c112f114861c6908e8a3f059c6614501877a084e109856a89db0cc428e8b330e1a1d7a274c4bf02991396354870e89bf111c26bc4bb006513361808ff289130aac84044838422074a23cc44b0bf1110626484cb099a180415c8b5a8847108c2bb83de87fb09cc37443d1855a18ba073c45704ea039a17dc56b0c5e148453c8630852f11c41b4423383a60b140ea42318fd61f9c18287f08407124c24c83e08037006c59f403580361b5a019c01b09d900c600d82fa805f08cc1738230803700d400d8a611a1a006c017803309f215d468c801b005e00cc27c85711a2a00bc0198035003613e41e8803119c6080c34c83990c1e0daa101c441195200d400d83d119c60c0c622804107fa344414b820287fb31a401a801b005e00cc27c857114c2196c32c84e509be157c2ed83fd177d110600d80350cae195423b8a2c868b116c44b429b86da07c61c28366824309dc0eb401b88f20c0c0908d1b006207c401a8033005e196c32c8ce3091215bc68a861d15d21d04828801b0a6234442af85470a8a0764241401b9a2a0f3432d865709ca137c197801b180a0d1468883f91a02157c14d401b82d20c0c80a8fc1003634440d184408037006c68a83cd006600bc32d86590cae139426f8533033a0fe4680818907ce153c5e044898242338c0b484790606346c019802f0cb6196468c86350f0e29cc298874f065e2a7c680447983e2346c68685730aee34545a08d188883196c32b855f12460be221ec19914a910de07789e287af00ec3364387959a2b3c2ff8aca8647176c18a432185fa19ba18ec4b1058241fa18ac55f123d050e0a1830c85f3405439a8a7c85ef26d405d897485e727c451f80ed16850bb623a810885cb269c50980f51421097614281d484072ca433741f180660c720edd0970e99050e0b39096823f05a452b40e583460622067c301203900d60188035006600bc32d86590032005c06781db064e0c8c298825d19e1033e01a80190026310427482f7001a02a426b82e5002e054c019802f0cb61964179825119f2039419383230a62047c67880cf0286286c52e85ab0641039601a801919f20bcc172801704a2004c6208d090cfa0e3417c40359a1200cc017865b0cb213a426f8185006a14cc2988031002e004c18f83231a460dec0ed80e518b62c0c0f7838d15a9039617982e5030a076c1288314806b00c40c28d0909d2139426b82f705e60b9400b800d0026416c0a980a903960394197831f0646076c128803503e230ec5fa8c5b034608e45048a6b017a261a0f8c2f305ca06140ed825103e2291c10181a3182e08e45fe4203941a2a44037894883e30bcc172818504a2139482d83010cb207c41768bfd1936068c2d6820285db08e406080bf182e068c4bc41f18cb619641c68b2514d21454593403585e60b940c281db04a2135c0a9865905ee0bb462a8b631ab20be411c8035144e16a44a540e58026005c0c281691a120c040f880e503b610141c38c551a9a1b0c0218d5d08ba19a21c3c185002e07c40ed832704bb0bdc179800d039612220f8c2f705e6061400681cb0026005c68482e504a207c452f8a5c83e305a418082f705e60bb41728c5516c6356411c860283b7196432a82f305ca09242e8419996c203b44ff41798d1a01f2019c17909fa00cc36c803082f300cc08f80308103117c8154033806640140f880330a82157c0bc8199199e35140b384fb1a3e351c17e8759204e1bbc6384033806607c42af81790332196c32c865709d2) (ReplayFast.packedGroup 6 0x3cd42bb85d70ba609cc0eb82c9042902560b381691e56006479880151d8601ec28580a1000207b40fb81b5012a10142068f350aee175c1f18633096e191c22d855b08e21dd43a58f32812b059c0b48f2b036a07dc0f981ed0016368400c8f31002a3b0c03d80111c96169c2618cc51982147c00083190e0a1c24385869d0ec6415c56386a700fa01fc2ad8091012a024c097813b0c6637c477580c31e7a0864084810f022204940e78e8b0062018c06a80b304aa0db4062823b0dc6088c31082930a95086618c87090e3a059c000845b207a0d8479a84731e65030e0b381691e5601ec0088e4b0aea0a14368861880f7130c0b381691e5613bc79d807b03da07e472581b50186005400c8ec31e62061c09782190e123bac5638a171e7a0a14368810e84c3130432442178abe226449385ab123d06d60b381691e5607e4725838f00323cc2061c4c30142205c0b381691e5601ec0fc8e4b03da3cec000881f00fe1a443ba855b142e16bc79e882500321c9a03dc0a102ce05a4795807b033606d479d84c30a3e075c10a821705920a0c35d883480f7059c0b48f2b1e76002c6d080151d86004472580191e62086412283190e161a9c3849057098600040ca821700f6030c00f880e842f059c06581d303ae05a47958f3b036a005476180111c9600647988219048a0c643848ac70a3e04bc77586f905023cf432180310c6a285c10b806d0fb506d60b38f3b02d23cac00c8f31043209140da421982ce05a47958411043109160b381691e560064798801104c106d60b381691e56006479883190e1640640da8f35048a0f3a0dac16702d23cac00a816702d23cac00c8f31063206d42838f370016368419a84f70e0a3f7c13c801107be0f84259842f09c611241d188ba84f30f940b38f37066a0c2c79741b58e0a19fc0b381691e56028400c8f3103360054005819d036a3b0c13c8da084f71724015424582ce3cec05081691e5613bc00a801900163b0c7988da1030e1c1433f8245033606740da82799e6e3a2c19a824d81aa00aa122c16702d23cac79d83e500323cc427780151d86061c385877f0e0a1c840058da10a0e3cdc19a82450bb209d413885b10a36153c745886b01621f7a122c16702d23cac2838f3709ee13cc7618f3b048a176c79c85a104de3a2c06a87f508621fba122c8eb0862241a121c52f039902860b381691e560044050421d8a0e29e2050c16702d23cac0508219802a3b0a0d3c471154d032e0eb82a103a5028606581670de63cc472584c302d23cac28f80a1104a104479d82450482069c01881f303a6085c0f1800b0f6637c40498da0841307cc10c81d2834f059c7988e4b071e130c40f81671c96069c775820904ee09fc15282a11e7a20c410e85ff106a08fe2608646843b07fc35642098986059c0ea81e9055637c43fe81131d15069e261827d047e041a050c0b90196059c3798f311c96130c000812f1dd6069c05082dd05ce09f412682091e6608741b0845b021608fe15581d4843b059c7988e4b025e3bac0d382091e6609f4261871b0e323f3434e87a9081a02f479a857707be041c1f28111016a3a2a104c16704fa130c0ea82ab0216116c23986571e69069e0b382608143059c725812f1dd602e406586f31e6208dc0b48f2b0a3e00040d38209081a104479a8f3b0aee0f7c122850b04820f8c248803108b611b423984751e663cf41b0871f0f3202840f987df08a6002c82d40a18a3e07b403681d704ee182431985cd08a200cc04587ef0f92028482d42098632139406241a782ce392c09d80cb0de63cc411b81691e56147c05e88df06321c2c3bf81a703da01b43e683bf043a240c2a7890f0b6e0b3c79d82410062085c0e941a782ce1bcc79883190e12415c0658e4b198a33040b48f2b0a3e000443b807d03e607dc0c78031108a099456f82090282222c149828b10b6073c45440cb82ce1bcc7988e4b046e05a4795851f0002101413d83190e121c2c82b8ac70d4e1dfc1e585b503da07cc0fb818f00fe01f456f855b041612c416082431dd6032c05c80c5034e09f414280311e7a090436741a782ce3bac20284c302d23cac28f81a70062090479d86351e7a1b4430a86c70942042a0d3c167198a330414482e7049a17040a0883d109609e413189a28283059c0b4801f04be19ac0d340cb82ce3bac6628cc102d23cac28f8ec3028208fc06586bf0d8200c4373828904fa09e416d883d04be1f92121c00102ce392c3798f31080a09ec18c870920ae16d40f6807f048604bc76145c981aa3a2a2dac1670de63cc4202827b06321c2c3bf83cb0b6a12ec80c808b0746075c1dc81d305860da4150845b07a63cd42398a008b6b059c72584c302d23cac40f887311e201b43e4854f11ce002c1a743cb880a08dc0b386330b9216dc79d427b82ce1bcc7988261871e392a121c40502ce1bcc798823702d23cac1238f3b048609841c283190e161dfc2db87270d7509860b38f3102ce392c261838f063221cc40f870b00da1dfc3e485b70a9e239c1e5821d843a15a2121c16702d23cac1238f3b047e090c20286f31e62392c11b8cc51982147c00081ed03e6063c0188289071e0c6456f85b50e12415c563807f00fa285c09a820b1e7a09fc39388a5108209ec13089a28e4f022c25d83a309c60ee414b84288de7059c0b480191e55))) (q (q (ReplayFast.packedGroup 6 0x15d4309861b0f0a152c35c87510ed23d2c284870115823d1213dc16900ae3d1c03d81d503ce37d40f081e503ae0dac249851f1ea20f4410c827b0abe3d2c35c8503086214d40e085311e9a13e401885bb0c3a07ec19688ed0fae13947264431837e17ac29d427b915e249c3008922843301ec0b4827a842705a402b8f4706d6124c03d851f04322a3c0e982c504e60e0c2c284fd04260eb60b48f5100f62a3c0e982c50a3e0e0c345858504f713fc27e8f4d0f2e3d2a139c16900ae3d1c03d8493151e074c162845b1e86147c23883831e92161427f8f4d04db0f9c32c421982d2015c7a3836b09260f141bb83c31bea10c40e7821904fe0a14305812904f609b4277421982d2015c7a383c308620b140e783771bea0f141b584930d1609ec2778219050e040c136c4a10d3214fc2a68866843305a414f82a304321a642af8f4a847b05a402b8f4700f61b6411e826d058a0a0c163828103a63bf4362827306c6124c21883c3151d09ce1228835123603bc406426d847a1b640b480571e8e01ec0ea81d705a209cc1b5826d077222dc41a891b151e03dc24f810b1df909ce0b4823d00ae3d1c0eb81fb1c9a01ec0ea81e71bea0b440ec86d906c6124c54783c5078609cc33a816900ae3d1c1b181d5048a11dc77e86c50a9a229440180ed103d09ce2e4882b00de239a136c16900ae3d1c0ea807b06d60ee4547849d0c2a3d4413688b30bfe22aa136c6010c0a245a11ec16900f6015c7a3823d03aa079428f81e10062075c36c81fd00ce09b42ae855f1e9609cc24f849d09260dac30a808d048a042c0428efc84e701ec0df84fd02d2075436c8f43151e0f0429a853b09ee141413885ef1e8a16dc3c28da50c260ccc12288c884db05a403d80571e8e07540f38df503ae07b40ec8f4f1e86337467080010a9217243b287690ede1a24380872f0aae156402c8309061a18ec1228385075a10ec245836b0ce2116c23887251e920e4418883d2847b1b640b48f4f00f608f413984e3078610c40e7826d09fe13f47a68f4b0be60c8a218c6cf062b0c5443d855311cd0c562a7854d10e509b603d851f04da06d433e817e84e705a402b8f4706d6124c03d851f151e074c2d5816900ae3d1c03d836b09262a3c0e98f4f09fe13f47a68f4b0bb609cc109831484e717d4138827302f508f636c81691e9e3d0c02b8f4700f60ee42188f510dca136c1bc849f093212746fa823d09fe13f47a68f4b0be618742ed892a847b05a47a88f4f00f6147c37381d301960784018823d1e9a187435688fa847b01ec113859f0bde159411e46e78a3e073c13681b5006209145bb821110ce203402784ee8dcb05a403d83b9151e074c21886d91e9e1b9427e850104791b9603d83b9151e074c28f85ab8b0a0e0a218c6d9050a10c42d546e389a20e0a2d5c16904fe0ee402b8f4706c61b647a1807b0a3e074c2d583830b0a13d427f86df0c2116ae0b48f4f09b6126424e861109ea15e42b8826d1e923d342fb824b07ce23dc44a85ab11fd10c60b48efd0772015c7a383631e8601ec0f386c51bea0e0c24c849d0c2215e42b88f491e9a0f9c21888048db305a402b8f470da20984376836a8da30b4c16481d68d9f23c44938551110919d6478883500de1f6a165c2cb0ce91b0616982608d77185434ec6190ae218c2345c3d1052618ba335c633122605a449185ff14923d4228dc4b30db101c6038806f1021015e28d805684f308cc0fe405782d2000402b82791e861bf41b78b648b0b079c57d85b10cd6060a13cc1690eba3d0a073caf70c4d015e1aa869d02d23d0c6fa83710d161aec000835d0e321cb43b18fdf0d0a09e446680571e8a2b24003808a80af05a41978df507ca1b04006805700f614140bf818303762a2410f885302d2234c12a85310a7e17642c885851e99015e0b48da50a0a0cbc00081d900ae1524010855d0462039c29846c182d23d2c19b86bf801a369235dc1691e861aec03d469d82d23d0c03d869d0d7713fc7a686ad87da3a3234ec07b03ce147c348cafb0b62060c0ea81d3046619ae14f866a8d1700043bd4683850a043228dc169071a0e2428d8e4c8cfb07540e982c50cd7083c0184643893e04aa136c07b030609b40bf4621837a05fa2e4c00100ae1524345876a8b6f06f40c045b5866e0c222d8c1e715f609b40c142ab801e2a9c1f08447085d06d603d81e5036a0aac14f818285570aac03d451b80263d12277c7b90fae14fc3e844e581260e3c6d644c39ee20ccc7b244a190c6202c02787d68863044c74643cb86d6124c1c141b580f613f427f82e705d205a40f280cb03aa0a8c14f82a504fe05ec0c88f5103963d3430e802d10c6202c82781b50fad0e060bf82a703010df60d9817e855707940ea4293854a0752144c29f03a909ee42b88e70a7e23b213cc38109ba0df212ac22311a6214c29f88d6848b05a47a886351e9d088e11185410a7a218a111c22310bd08f60b48f510cfa3d2a11dc55f124d088e2a18922843301ec27e8182836b013c6fa40c38eea41da050c6830e05025611e86e5013101ee0b381691e5600640058f311b4201ec1998f2e80f7059c0b48f2b014201ec28580c300323cc404a824506321c1433f819b033a002c6d0801504f63b0a09dc3330611030e04a80a102ce05a4795807b0a16066c00c8f31002a3b0c28f8405081a) (ReplayFast.packedGroup 6 0x1edc3ea87c30a2a130a03cc55f00ae06c40f981f900f601c40ea81e70282002c05181ed055e00047038e571b663dc40498079071e01f4197905717a9085e0f381d48283015c0d881f703e601ec28f81af028108061be81b5871a0e3c7b641b180e2075a094c4950c5d01c602b851f00e207cc0fb81f9039e04a40a0c1b5006104a602b807b035e04a4005834f015213741e2895302f60aa412a412980ae002c03d8057036206bc157812900c60db42b38019028236cc72b8f651ee20e3c0cac33316fd05060a082011af105061008dad1b560e3c5c1412980f6015c0d881af055e005400c8567069a050410b81951af236b41c78128842f395c10b8ed4836306bc137817a80e30abc02b807b00e20bbc0d781d303ce004400a800b014606c476a8e071cae085c1378269030213cc0cd42179b66024c3d780d51d3906c617780a300f6015c4a981af055e159c10b819b04d609a412081b0842f0bbc2b380a300f6015c4a981af09e6142c0c0827104de06c60d882018abe1f443468846836336dc1918db4832b157c0acc7d1108e008c46041419ada37946ee8e070abe03543fb4129869a01e46d68dab1b660dd45c1407981261ebc3e180250f6d01c60e982af00ae01ec28f81e503c2079c01882b105860a0c16382810592006421880790336004400a800b0a16028c2b381b100e205641d184d109a612ec317812920b60d440a0415980e2015c0cd850b00160054008801909ba135427183bb0c5e04a482d842f028305640ae81950ca6082c0a084a100da205c40788310ffa209428a829d04b105060ae8881107220043ef829d0281065643d806d105501e602b819500f106c672b82171cb501e603d80570362147c0f281e10062006416482c703ce0abc00880a30402138c269856b074608c4038c079103e01c43d9407984761eec03c87c8847701b403888728463395c18a823a8403015c28f807b03ca078401882c3002a079c0d88011014605d40bb8283058e0a04164843120b60804315823107021284277857f0fae20c444f84670ff513be40a87e10f7e119c44444a18faa20bc44d87f908cf01b405d8e38870336d47048e591dae196c7874231910221b4408886b0fbe21fc05d857f1dad080602b84f9002a01ec0d880110146006415785730462162c1c083fa82b31f443dd87c10f621f0c3eb87d50f9a08040ac829d0a2609621c0c0570032137424c84910ad60da40458381062a23c2118c0a3055e167c31784e509ba12541a88369011608c2218c057003201ec0f282af08ce06c40bb81750942004400a84f9086217e42b785fa886301ec0f381e10146136c27184d308ae114422a8430894313dc28585f90bea136c228862f0b45119e02b801900f6079c0f082af0336004400a800b0a16028c2fc86f509b6138c269845708a210c654783a306ce08c61188b2d0f8e2334038837c855f015c03d851f09fa06cc28382af0a66088c1f8843103a608660f082188863073c10943f183aa075c0f281e103ee00c21c0c37d00e21f1c3e8853d0fad0df672883891ca50abe03d80570a3e0aba118cdaf1d323b447b080d504610abe10484fd0426079410c81d703ee00c41118b77078e1aa2111c1b309fa09c40c0421983ca141c0d984fd039e066c161818104ca00c2109c4fd06f9015e03d851f02d2015c7a3821306da0d9c7a18223043213f41ba8df5047b079c348422382d201ec02b8f4704260db47a1836906ea37d40f381d50446019424a860b055d08661de8500842705a402b8f4704260d9c10c823d048b0ef42b2423d82d208647a582130abe234a10cc16900ae3d1c109836706d212d47a1807b0a3e13f410c83990726141427c800d047a0e041a0803308ce124424a8f5109de190412288da847b05a4726821300f636941a7823c870305a402b8f4704260d9c10c83991c9a14141c9807b09fa14d457181bb1b4a02a411ec7c701261b346fa421980f613f40b480571e8e084c1b3838506d212d47a1851f1e8a2dfc19783331b4a07041c0817f0302078454485350a76140c1388f4f00620b2c368888f11b616bc12288cf052e112c214421382d201ec11e821304321304368864704e63d2c1c286331e86157c2aa87750e020c2419883370d7e3d12139c4fd03bd086610c816900ae3d1c10986d10c6608f403d851f06d609cc1e083f10c1a07540eb81d903ca07840f6803108623d2c2af85490aae1dbc3b243f182d2015c7a3821306d612dc1d6c6d10c8d09ee27f83f084e7084c0b480571e8e0dac25b84930da209cc03d421982d2015c7a382130da208f403d83c304320dac24984b704e72a3c0ea82730c8d08661d684c10c8e159427e9062842708f40b480571e8e084c1b183b904f608640b483b9075a3d4403d84e5094213f4280c5010cd215aa250c1691e8601ec28f84f909de1264547869107050eb62818564843305a402b8f4706c60ee413d8f511e8613941d68499043213bc27c850309423d2a277c1690ade15dc7a68f490c3a0f9c47d43ad82d2015c7a38363077209ec1d644e5893a1a2a250c16900ae3d1c1b183b904f6128424e823b0abe19aa250c3b9075b01ec54783ad03a909ee03d851f0aea184430c849d054a0a0c54781d3070618c427f8584842708f40b48f4300ae3d1c03d836b0926084c0ea81d9151e0f141e083c304f6)) (q (ReplayFast.packedGroup 6 0x123c14e8a2f09620b040b1899702ca255432684d902aa13ac17a856916ba153c10583b70a9a0e1c5a48095073a0e8403381a90e0e19c41cf86790d7a027406b8144835310e42218b5506362cf204ac4e105d617f4317843d091213ac17a856916ba15340b289550416153c31a815f145e05844ee8b61053a12c41608163132e19340aa82e3048e13140fe8185035229dc0c78b150176095c04a41a98416007c12f855f035113160b2895509d60bd42b48b5d041605844ee829d02c6265c0af8a2f115a147c0aa806703f2125c2af875920863ef467786b919ed091e27082eb0bfa18bc21e8489169205944aa84eb05ea15a45ae820b02be28bc0b089dd16c20a7425882c102c6265c456864d0a3e13640aa82470746019c0fc84970c3a1d645d48cf2892f02ec12b8a070289091e17a82e3073207f430e815f02c6357c62b812f192a109c12380d2887b057c0b086050c0210f2244c15f02c217fc21bc437146510a6125870f16650d1637d86ff1f9a4064599834520550f2616981fd0a1619221c0c20d03d50dfe24b848885530c0c17e8db884db0c0c17e8fa081f71ad407d426980820012125c1690009031602180c48287059c27840e386d20ee41b540c98d2e113406482df01c50316180838d1fe5023e37f901900e501de0fd81f5006101d61dc8579040615e455384df07c101ce1f4902a80d30bf40a1404d85ba0a0c36886ba804b3f245639076800300041bf40038cc61ca2000c00106c60094001816502c218f2001c069001e000c0008363070a0f2422d903d081a001c18784e709d60d2c5fd8333009901a60008003070a0f2422d800f0cae3212012c4eb09b20004001830f0745000e681800106c6056432584c4800300040b2815f001e004404781ed000e004c1b3836d0792058403480c50006413c1e781d90a0209a418486fb1f9a0c5c2068c7f08ce01da001c0c500d2139c1e483cd0002004c26c800f08560bd4003807305e200440e584eb06a2161403a80031802009463f407597fe31ec012c335081a01d2001c001000e01cc0b2815f0022004c062806909ce0f241e684d9001e10ac17a82f10396023c0f684eb06a20584171800308b611dc08386470492073c01285d10bf615bc2eb84f302fe092c233896a8497103403a8335180503162d4800080eb05940b0816312b6266c4f58a8100920aa2034c0731a1d00061b3836d00e60f240008d2500d20c341f48c7480d707b409040698e020312000c3c908b601a41e680010c0e0e0461b406980d201cc27582f50ad600040018fc9158e05940af855f20ee01d4035894480e709b403983c908b6345c640840f07a61cbc062c001000613c2039c26d07920f3427384d902be058c039826d002a0bc4171824a80e7034c00b8428804b155c25082e305e209441e684e709b210a406283d30e523f347e0802519ee30d464c80731f7900960b28163062e158c5fd8023004a24ca2b1c1651456308c60080730046253a2abc2e305e209441e684e709b210a40b28161185634ec6438ce7081e08e42b140c5879a139c26c8429018a34ec6438ce7081e19cc0c440c585c60bc4128816509420f4c3948fcd0d4a3f040c48c2318fe30040398317129e008406244a18816103464c426d86ce0db435c83c908b6344c1368cfe80ef32145628c7c80e705940af816102c61282034c16502be01cc03b8069127d1316612803b1885128617b804904a90f261bf83c909420d9c27584e1070512862ab84c500260f240008003070a12846158bef18520ccc3d044a186fe0d8c2c5803d0aae0dfc262801309ce13ac1a584a11a41162e01e855706fe131400984e709d611cc1a58cab094312840264557800e13161bf84c5007a00ec2ab44c587920dfc60d8041098901360b28161009a255c02489e68b0b00f46118c2b1866139c178815f02c213ac17a8bef03960d440d18335138603ac5054563929e01244e84557989e11cc61e4501980e33243078ce489df067c56244c585e20bac17a82e3167211cc61044a1894211cc699833318211286657833317fd0f3e0b2816100bd0dfe683837f0086310a1bfc37f09b205940af816109d6004c1ce808f00c2341c0af8161007e011461083cf020d119e5fd819f18f910c62f1859c879f05940b081cf00be30921bfc3c909d613841bf43c982c205942b1805e87771874555438189ce136427584e116de0fa4627437d8d260262191c50714e90c5627384d90a16143421742b189f6178c29b42af9fbe3ff418580b102e10aa60b28163033a007c01c8bee84eb057c0b18a0b01762622137c16502c6299c4c8801f129901360b281610096013449c4269866e0cc46054267820e096624b812a84ab250405d893281b7098c22280db200e027211dc06d057e0512118c267041e063c0e541b184c617720cbc4c502a505661cc8366828310341e7407d879202a203dc369077e01e625a83a280e30f0c5bb405780ae01ec28f82af00e206c40f981f9028207541f881e70ace002c0518019032e05641a6807904ea08c411d809300f901e603d8057036207cc0fc814100e207540f3800b00320abc2b380a3032e01e40acc34d02b1065e02b81b1032e006400a81f303f2002c157856703da00046bc8db31b5a36542af838f15be22642ac80c1133a1dd211dc55f1c0d08c62af8e5680fb) (ReplayFast.packedGroup 6 0x2c1406b82b516ba02141db84b1015e18c42fb83fd0332169c59e848f08860c72057c163132e05844ee815f145e05542bd85930b222d440cc848b087e039a04fc05109d60bd432980998ad22d72023c051040a064c06e8163132e05844ee816512aa057c517809509ce0bc40aa82eb09c20bd416d9079013204f45c780f10f3a0e9459e80af14ee007c3a28b5101da18c42fd81990a2214a40d58b5d02d60edc29f809f155e011c0f540af80a208140c980dd02ca255404a80d7015e0edc5ae420582be28bc0b082c1057a021415a8b148327058402889dd02be28bc17584e1052a0a7458282f3033102be0b1899702c227740b2895502be28bc273815505b641e45c7879d01e22cf41fe80ed16a2122c21f80af073e04cc06c40f1971e04f4221824281db15ec2c78199091e189a06ec16512aa081c1058a7701ae2d72028c09502ca057c0aa8161048e064c076828f1286014426384cb099210fc21c8443088a29345278a3b14a60374091808501e208140db82070416283c1458a50840b139c0af825f04b6283c511859307f903c627382f102be1eb43d2863f0b4e17dc2bd858f01e1048e26c82e30b7a192206ec15f02c20acc15c8a29056a0212028c15f032603b40b28943051e091c178815502c20bac0288a0f003e081c12f8123010a155c5288653076e08141598a29056a294c28a80dd20da027c0568695144641bc1d285e10b0215ec11a40dd84be081c00f815f02c20bac17a8047009e044c17280dd03d61abc0b586db0b01081612f8207003e0b6c146813d0449048e123825f02ca057c0768943040e007c147815509d60bd432682b9051a0b6c089813d013e0edc091405182be064c07681651286091c04a815502c20bac270820500a20b5c12b826304b628a45298a2301ae29441db82b5010a0adc2d385c1149e12ac31f87ab0cf60e1c179c5910c610ade0af816101da0ad4042816512860edc14784e702aa1234568838714aa18542bd8d650c4e1e8c31d867a856b136417185bf0c9101460c980ed02be058402882b505660ae450c8a29010a063e0c781c589b20b8c15b418f831e136417882eb09c20bd4171862f0c6208bc0e286490b8e1d4215bc6490afa191a028c19301da05940af894309d60bd4028820b024715a45284051832603b4102816502be250c1478247012a139c0aa81b701320b6c3d28693027a090c51d81231446014452983fd0af616441c380f18c4e2952028c19301da057c0918a23048e05944a18155040a0a3c04c869305b604f41218a3b0516294433b81b70e721e9441480f10a3e0bac27082b70c6215ec2cc8a4d09160142091c155032603b4102828f01321a4c12380ad02460372028c0af00a22a741f942b783260a3c076809502be05841c38a550c4e15fc29f857b14461b74172428b89d60bd4296856a848700841da80dd044b044c04f420582be194c3288a5101ae294a091c15f032603b40b28943048e0bac27584e105ea008451d81230ca6193c52882fb14a9048e0c9815f01da20a428f824702ca250c07880050e06008451d801d015a0a3c04a84e702aa058427584e105b619dc02882f3024629341838d2d06a6149c29184f914f215e41fc412389d613842458b9f0245064e12382f102ca057c0aa816105d6138417a89b712760adc10289ff0c6215ec0c985910b1e272c4fb828b04b602c421f8be5051a271406b89fb0416026434986e101ba089400e802102d6090c4f6428d803e081c1be80dc832713841758161040a27fc31786310ae2057c4db82b7048e13ac17a89fd098a15ac4fd85630a560a3414589c71396165c27c8193138a1454687419385e20bd40ba81c50326075a295c16102ca24ec105844504c619442bd84d902aa0b8c0db878f0a55158e0b0820513fe138417585018d3a18ba262c4e105d618bc31885710c3208be26c82e30d721922102c15f02c226dc15b81651276091c2758291098a27f42808511040a1114131864f02c20bc40aa82eb036e1e3c2f0857b0afe08bc4e5450184c61114280864f02c2059449d815509d60bd42b589fb041606dc16d813d171e186c2b186148afb15d430b456382c20bd4275856b13f61e943c7816512760edc22282630c9e201c0af89b7012a147c0aa85630c4e133c2be857f026e04cc3ac809b01b21a8c8004563888a136417186230a5706c42d386488a0305840af84d909d60bd417185010c8a02142b185110ad614aa2b1c15f02c226dc258864f02ca24ec0aa855713f6082c1db81b7073e1e3c31185e08aaf13ac17a85688a03193c0b081651276055427585a70a0214442ef878f036e0816102820b138e2c7c4fd4501812a058427582f50aad131630d8161048e025427582f5098a185428085578ad6356c295c55f13f5140604a816102ca24ec0af89b709be3064010801f13da14bc4e244df800e002462e812f1939131630d84e709b20bc417184c50c8a17dc2b88616898b186c0af8161136e091c04a81630b7216fc2de89d301a602ec30b8c9c812b136417185fd0c8e0252244c15f02c228c407789e0886f057c0b0843688c3057c0b0816312e203bc4be443d8136044c06c438781da123c52a424782be05840b1898301da25da0d4c65104c6111423085de81af13ac17a852b0ad5025627082eb0bfa18bc0af8161010a10f424489dd16c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5639682a780ae1d3a144c2a705110b060b9854b057f1d0436442bb86620bf45d54295978a0c320c9c19305290ae6387831682ab0ddc0aa40df81be116215bc60b054a18b215ac36b01c6135a159c4d109a6100a155cb01143a02f44c6429d8972053214cc299144202ec4c74295852a392a14cc0c1017e25ea14ac25703523962145c3df05160f8a148c22508050a3e1688152851b0844054417182e2095e12b8e5885171244201426385a6191a130c4950c51097e1998d8084b71c043978137861a04dc8154257844238b2125cfdf01b5091e02b82fd212e1e6a121c1670eb2409c0cf8a65039225aa11dc333061508d62058130819f13c43ac8701019e0c341ac876684631b2c0b8422f841a07f20c7c2fd09e21c04303845b031d0896248849906d1081e1b7835a828b01140024135828a04d473e414587ce0512102cfff09e2406438681ff86320e144d241f397020c2a0e6c19f14ca06240e4c1d903fd04e60b3813880eb11c414b807506d5071e20084db07fd07161428618836f0cc45ef8aa1061506c61b780688357011472141a982ce0bf47ff875900d21d0c81385890a8605ca0ccc36f13a9065e22e8606832739641f68e2c831f180c1b44187868a0c2a0adc1e90d8505561bc8032828b0fb4718413d86ce0dac1b6845b0cb104e63038069026f116c1b68368826b0f9c1f48e348267056c24b413186061d6a08ec2fd1539046e02188a08233004c155411785fe092a08ac1f30cd103de17f8186812b140c04a40858a06021207ac1c905de071a078c4fd0d5102be16480ae81df0b540cb40ed893a0f42073cb0b0816258206ec45b080a0f8a06dc33706150366156849b0c5d035e27f822902f902c61f58606815f183404fc4b70c8d026e30b86150aea098204cc577083e0f8a04ac4fb0bc614c2042c4fb0bc614ca023c15f02c2042c0238ca680a3157c542404782be0584023805101ee03d42ab89b902c625bc26c82e30136027c04286490b8a1ae42e380d3136a26ac05f855f1921021604f857b013602640b0804700a203dc0b2815f01ea24d42ab89b9076e082c329816312de1ffc04a851f02aa0bac27080850d760ae431789bd0abe121414886271ab61e8c3d285070a0a19ec0db8cfb1a7e10e4221825f04ae1ac204fc09b09ee02640b0804700a203dc0b2815f01ea24d42ab89b9076e082c329816312de025427382f105d61384318809f137a185c042848505220ae42af80af1ab6111428185f71375026e04c8161008e014407b816502be03d449a855713720edc105865302c625bc04a84e705e20bac270809b0c6226f42428291013e021430a82b90abe356c0578439088611144da89af137617dc29285bb09f102be0af816302c225bc27381550ce20e7c3d3825704c618fc4d589bb0b4e2b4204fc4e105d618c40e2409b81320584023805101ee05940af80f5126a155c4dc83b70416194c0b1896f012a05542bd809b137a121414886270f4619ec21f8439088a26cc4da89bb0b26048c4d4808504b6110204dc4e105d618bc04c8161008e014407b815f01ea155c4dc86bb02c2057c27082eb0c5e15c40b28935076e058c4b784d902aa0b8c32485a709f21ddc2c689b3137612042af81a88133011c02880f702c2057c07a816312de136417584e105c6128c25289b5010a192432385c30b8a13e430b86310b2a165c4d989a90162319a028c04702be058402889ad01e6206428f866e80a3026427082eb0a0205940b0804701de24dc2ab89df076e082c0af8099010a193402884a708c202540aa84370c2a12142af8d5b013612241318445073e19ec312878d0bc1026e0b28161126e137c60c8021003e275c29789c08133058402380ef09d60bd404c856913bd026602380ef02c202bc4e4805102ca24dc253846109b20bac27082e30c92191c04d85a70aea1224222809f090a278c318857b013206c42e285c70f06276c4e686bd018208ea057c051008e129c077846109b2058417584e105ea0b8c32486470b4e15d404d8489088a027c24289e30c6215ec04c81b10b8a0f242e3878313b6019c4e686bd0182051204fc04708c21114131816502c203bc49b83b70ca6129c0aa82eb09c219ec3c685dd0af618c430b409b89b20b8c324816502c203bc49b83b70416194c253846105e2057c0aa82eb09c20bd40b182b50246273406989db0176095c21c855f16c6178c3188c95163610da04cc16105d61384242848113c627643bb863080a305940b0804701de24dc230815f05b20b0409a8131057e0af404289c9139a155c15a89df09120edc06d801f031e2702023c05109d60bd404c816300a2265c0238b5f088a098c04f816113ba05944aa815f145e0bc40aa82eb09c20bd410583b7015e066431786310ae2035c04d82950532045408c8b05155e41b42cb801d003e29dc0ba82bb20be073206bc163132e05944aa815f145e0584160813502620afc15e808501b62b2c58a822f003a007c1188a768137035c1db820b073e0b6c08b811b027a2e3c04d812f01b1035e10580d6815f082c2228263053a02bc06bc139026e04cc16d813d171e10f2057c29d091e0edc105844504c60e7c267813502621a6c04d81130239011e04f805102c6265c0b089dd02ca25540af8a2f012a139c178815505d613840c9804704be095c12d8a77162a) (ReplayFast.packedGroup 6 0x5c00c82fd06da08b4640829909de147c61f44ef89de0cdc6874299994232e419b84ee845b0bc417182490d72320465382f105d608b40af816305321bac12b8c3e8dd7015c17e851e8dcf0bc4171824909ce337c3738a7914f51b9e02b82fd0dce0cdc6298c910a3e32e2372c4d909d60e8a370c36b070a004c0088c030dc21b92373c4ef04de31f411c8cd68dcb065467346e18dc2065466646e189de0ccc68146df834a068c65f46dd80ae1df208ec057023919b602b866c8b3f015c2cf46db88b609dc023418189fa0602229c45301a511e62fc847908a20f7a36cc44d08a60f7a01bc4fd006d1b3e0f081b902fd0fde1fb82ba89db06845c1854109d91b36181866c8557141427c429985320aaa35fc2250d7d0ef61de8b768d931b147a98f5507d63a3a362c6c516563a42362c3ed07d23d72361c67f033e0abc01542bb8ae60f820b3c16705751b0627b836907c20f8c24c86bf888e0ad2356c20d0d591af601d8e2c8d77087c58441c5838a133a35bc50904f5096e1f3825a8ca7127c1c145958a06194a15ec1670b2904ce15e81328acf0c043ac45238086159a278c30109e105a60b485228d630bfc336414586020512214c2ff085104662bc81188caf141432b46af82d21d9a218c4fb086119d627d86748d5b043c354c2d103f91a8e351846f0b311a9e1a08034825b04b408746a38b3211a417940b58d3e02d21e3c3c7163d1a7614d8308830307040c044318ade10c2335c2fd148919a6334866a8d27102c349835e8d331c342644697a0ee2b4c59946958e621c0c32c4693870a2f2a335cfcd1f822ccc3358188826f1cc438183e7026d033e17e80ce8aaf015c2ab469187ca168a098c0570261063e02b818e8cab117432a468d878619e2345c4bd04c51a2635c8e9e8cf714dc33cc21b0ad1195632a875c8cef1c0c39881368aaf0bf42ab46758ade178c2cd431d881a117418e452d87d214b2068c38901a107160e286f883933f047fe81c88297015c0a54673808600ec701452d85fa14b2338c27d03a912be22f84ae8cdf12f4320466b833a2db2294c2fd0a5108c612d82308cd315742ac466387d20e640ac836b06da116c3aa80728cbf067457d42bf857e05ba32dd043204e0722323c4bd0c8d07465de81d08cb30fa409b418f87d2063a063c041025e031c81b4657868217b429840ff808204bc07f9036847f08fc2e642c1843e0b02329c5e3012a14dc10d8a888ca3015c0c740c78d4e031a324cfff0c8b1dfc374463f807e37aa125c2fd04961d3a047c79b08ba023a31ec56f0bc61682050c3370346036c050824c8c77079c0c1459d8bc6173206cc5a101b21672317c33f0ad1189e01880770c470a040e8460d85921922301c49d070508f611e81e7079d122e0b4848a8bf708941ed45f39e8213f47d945ef88be01141b783588bd7076412e45c782ce06842e345e18eba177e02b90968ac70bf42b1419980ae0bf40cc45dd866e04722e4c3ed1d55171e57a8bb086b30d64186400580ae00122e1c0570cdd170623b8368839306840e441c58d8211dc0e245bf83b207b45e845bd8086197a2bfc03d06ea044c2bf830c8b770bf41ba803b205116e62af8e708b6f0e3438a45ab80ae0c822d4c0411ca1167e17e902881ff1adc07f459986d60b6c1b44597881e04c211fc5d3059e08fa2cac1dd0ef9164e022845f1fd916461f5902a84d709ac2fd414f858e053a077c4f501dd159e1c589f50e8d050e3978142853b13d456d414b88be181a077c29d029603bc30c42098412159a2c7c5a50e6d16362c684fd09fe3b9a2c6cec509f63b1a2c5c58d09fa162a2c6cef509f63bda2c5c4ff1e5102061f380808b131c8c5b4419987da06622c2c4ff1dd911fe0b4847e8b03015c8144501825e1402263c117098d15fe5368058898b131424d457d870a2b822b1c375205d155e01e80048a730774377439f89fe13d423b825d050a0da40f2839e89230fa4248452f87d20f9c6f1452da05200141b6873115de0da20a0c3eb028114ae1ba8ac08a5300f4336452788e20daa262c3310e1a1c042624525839605ea291c2ff0a71147e0f7868e8a03104406344df8abe068c5e6851c89af3a1c0d4c3ed044206a2267c47706d5132e5608fdf00ae0bfc3a742c18c360b02264c36d03e22cca263c3310e1e1c0c262cb3305362b02252c2ff1759126e0d086cb0daa07260b781c917bd125e17f8268830f0cc41f3818689230f9c75a448f87ce04c2246c2ff00ae122e020866e840b103402b82ff0409122619883e9030d1206387873103fd11f61c78b3288c3015c84c4459866210da222c057202d110e79b81a31e5511061998436887f0bfc21ec05709e110e61b38385086f2ccc7e682ff0803015c80a41f983f2074a1ffc337034a2b1215fc2bf0a910ff61f38e9487f3117c022836f06b21e6a1f9c3330d65094e1f3825287a30ccc1f4825287933f3451e43b586662cca1d2c6eb0df907ce19981f2873f1b7c30b4387881a0c621bec3e707d23aba001c40d000605021afc3e902790d661af86fc868b117c18ec3892079094e18590b3063906de19881a1036e0724129431d881a0c5a02fc05f00c6127c84041e383c6075217dc4b516f50bce0aa803307260d9a172c36b06ce12cc249847c85b70e5c0aa42d980be242c032425f8662097a16bc7430b11)) (q (ReplayFast.packedGroup 6 0x1d20aac00102a904ce00082da82470004179411d80020fc203bc00100ed044e000851a81ff000410c40f980020852075c0010cf9006e000801a806b000401a4033800200ca018c001006102ee021800481670bf4056c5df0619029e05386f1090501ae28485cc80ab0e2c84740538af20f6a028c32b09f1013e2228386808f13ec2b982aa803f0354372869f016500060008cff045a0f3c27084eb0706000667f8047009e17041b48367003e116c0008471070a310c18982fd00a2001439882e305d60bc417a8b2f00e63182028c0ff00d6147a027c047009e329c0af8161050a041a027c2fd008e0c4c05682f102be0584171816300a200f437386b5003e014c1b8804f00aa30dc08983d7136225cc62b80bd01761d444f789cf062a048a02ac3710626155c3818723007a057c0b0812f1362044c2c98c730af22af2029c03d062631bc6258113025e03e436d80ea809f0bf401e865d0d0a013c61f8c371fb2312a027c03d06260bf40af8161025e013c4d886dd02262fdc08e8c64809f05940af816100a626c4027893c80a705940af816100aa014c49a405180a23092091c5cb04a1046617e800481f704bc31a883681d704bc07d86e6808f011c67f83210e51011e67f82e305d60a1c1908046817f0f941ac40518c9608b41e740498442287a00fc007003d00861f48562803f004c6018011015a0bc417584eb05ea0b8c68180eb009231fc00f81cb16c60cd40d1856b00a1007e056816502be00440248c7f17ce00840758d031806019c17882eb09d6138417a8163023209cc35c8c8508ce070c64a86310666251c4c48a0b14ce2a1c31281230ad2007c54284ad041604ca024cd03180601240758d031806004405682f105c6062c12a8249017d007e0b2816312b6266c00f8a8084ab03ac05684e709b20bc40af816105c6101421582ed04920bc417a81cb02ca058413782750dbe413c12a81a31a1d09566518c23007a0ae20c5c0eb023202fc091c2f1004202b426c84e7085609cc35c82f50022070c2818101080a03ac68182ff09d613842b483170a761c3c091829d0002001208cc011015a0bc4171824881d7139c275834a80930ccc67f40219806340c00880ad09ce136421780210daa0c4c02486fd19bd0126189801105e20b8c05682511a2e05940b18411129e264c66f801f031500860088c030e1a04641b0831706260bfc178816502be058417a816304aa0bdc01080231302262c0e1866d209e000402480eb0e5230821b0c3130822345a189c0ad19010466386801105e20b8c0568251023205940b1894f1326008418b411985fe1364189871f02310c4e05684a10dfe323214cc03d0cd9062633f865c81a7125c387847c815b33fc0048c03002e340c17f80d309ce138419980ad03120f94201857306161bec3818fcd000a00041b583e304570e141894189815a005c681800918060ccc63382ff0e4e001438182b907e61014689857307bd02b600b84eb0012139c1a58d0318060ccc63382f102ca058417584e102c6342c1fd83e913d225644cc80ad003e2c1c53f822b02ea413c558804f184903f617f87150311034e0b281611a0e0c040698c25001e310c02180171a060e2c030836d0532423a069c72d01fa116c683803f02be058c00b8d030716148c1b080d30e3608dc00a8fc1201a337a07ec0fd002a337a07ecd07002e340c3948ca705c60bac023828704ee00fc1808c67022e03f4387845f1a162a9c20287470e5b003c621472b87d204c236fc72b0dbe33ba395c19f0346334238ac66d0da90d4618183508a47101400b85231a050d4638a83d281fb03f435a86e684df139c17884eb05ea0d440e5826e8e53057c0b0810885730bfc15c472782be058417582e30002011c08483e10af20a1a38fc0010cd91c5600287308573001415c435d86020dcc14c835c817f057c0b180bf132225fc060899a817f02fc58b80bd144902fe05f80bb14711bfe20684111aa11bf611c8d168b031dfc34743299666001438742998e3a1b9a116c299045a0ca41b584d909d6001c00683a287af0bf41f68580865308b40ec836d00020ca408ec2fd02ca058c08e865d065e3ff43c8803880af015c1eb46cd80ae1b320edc05703b508d602b82348cd7015c335448f80ae123a067c057019d14b602b852c8c93015c324452980ae14a20cbc057032d177602b85dc8497015c125459780ae165a2b3c0570acd1bd602b902c818f015c063456380ae158a2ddc0570b7513c602b84f08b7b015c2de426980ae09a2252c0570949125e02b84968d63015c358414580ae0512058c05701610eee02b83ba8237015c08d40c580ae0312303c0570c0d009602b8024899b015c26642f980ae0be204bc057012d1bce02b8b708157015c05546ed80ae1d4a375c0571329198602b86608cbb015c32e46e780ae3faa372c057206d1b8602b87588d1f015c7ff466780ae3f2228fc0570d1d13be02b8a6e831b015c0c6437b80ae199a194c4eb09c22a3c661422d853208b4190c05700020c8207fc05701fd0a6627584e106f508b60af8161021213ac2708a8f05fa07641b684d906d61b841168bf317fe0e8c02b83850032005c600851f17f508b61b6815f02c20424370836b008e0bac27582f505c61b942b4828705ea0bc400c81c3064e0ca400b831f070a0db43738cdf00ae) (ReplayFast.packedGroup 6 0x1440ba82fd05fe3e641c983030d6a19bc7d2841701721a6428a83c30026086e17e8f1d017239a4274812f104220dc2a6882c82eb1ad4341830305fa0bfc0288f990cde3e9420e84171f6202e401985b70d321454272849309d23c74734812f105220cc2ff883680a31ad417e830305fe05d47cd80511f4d05d60ba821584361a0c101ca8915320d9a0bac0b90d061ad417e83030cde19f40ba86351252157c7d0815f085a138c224844b089a146c2e9415f89a2135426984b30976057c2d141778aa2221a0bac67d00a301440eb81d502ea0f6400c832b041e004c27c800d03fa05dc16f81c282eb1a0c193836a80a31a0c05c85150d6a105c34c84e5083a05540a78013084a0b7416f82e1062607ac0bb817500a20854071836b00020c9418d820280a30f6402844258172145400986b5050e0ba45dc80ca84071ad433782fd07ee080c4f2868d09ea172c21285db1ec9145620b8699083a11cc0938215093e0bc2289c5131242231428b884c8a27145441f85131091145628c85151185160e30b85990c21109647c888d0b0624b2163c425058d174e2e9800d05fa0c0c6dc8f3f1f463a9411080d5005e1f8a360c1ef1ea51afe7678e51025e3c1a35ac6a100ea1a0a353c38103ad1a8e2a9887c8d430bf434fc3031ec51a762828a788d330d9c1b483930b6d1a5e31a8f6a8d1b0bf478d8faf01f6399a341c2fd06023d8233ec2fd0cf70bfc7af40a785fa0c0c1808f9d024e029c3e7449382b2124c093460b8e46182a05fc41f017e026233ac43f071e2f0a0c5c4730315195e234836a8c971b54072464786ea0e961d2830886a7134c25983530659190e1b585b788d616da31ec59306d518c6020862f87d2167a230c2fd08c1168e019838309660d9228ec3ed0165113e0d1851c835b06b40d780308583113c16086748a970dbc2a542a5854a168a229c44708a517561b78779040d006e0fa81fb00361752315c0411b9906e60f081b88a6f0c0429b46278eba0dbc3b9448188161202115c36d07ca0d9c11583de8c4b1b2c36a81cc89930bf413443078e1a1c0426483068c1b13d437380050e3a182e3818abc8323064419680130a0a00340b681ca8bf7016c57645c9855a0e022d9cdc11e823e4c2f984ff1f6a1724125413f89fe04fa2c0c5db0b0216ca2b3c38f01ed0e6e1c480f683130e6c019402b831200aa05dc0bb0acd17de39d84128bab0bac0ea45598ede15622c8c3010cb61b82124c045041503ce1248f68816f08845ed86cb0d421cbc1f58591016e03cc3664537808619b2298c5370d1a14c22e9c4fd0a0a172e33d85308b7f0c4c0ea45b788ca00ca167c36f0eba0c241f2832f0129027e2f184830ba60b3c04f44e7808607bc2db44e1862210d419d4219866208645ac8316892b0b84270437b892a18c2194c2ff0651076e18081da846b15ec11a408988ea02221b0c2ff09cd0926020824882870c0c0a142ef808a0dea171c04306c10a7617782e284df09bc14e42f389520bca2cac4fb0b29120e2b784828a3713ec32b444f89f618f2176c2a50a350ade22782ec84f3125415b4211842209e22cec305090e2ab419c42c7883600ca11ac3fd07d60fb47b1416f87d208d20a8c5d502dd041625c82c7020a05422ccc4bd0c19164e24984b30065025633a87710129161e284841f065915ae22f80c4849307bc12445698a1215dc20f81a7047e106423285fa88330e5c1c9803308a210622b1c3c3163d148e2bb83e28a3f0bf419884cb0d3210f20dcc1b902f510de19a8436897f0cc453e418d88ba0632044c2850df2043c04482d1097d05f65a3817c87fb3a6c1fe8e9e8a37182c094442b89aa138c21544f1860200fc2e144eb86621aca1bfc303054d00960f78024809f0c0c02742c98ba6173c164864680c301841bf806289cf10f41c78a9a888b0cc42228964877f0e541b34087877e021a270c2eb05a2041a120c50b035e09040cd436186de0d8226ec38f0d2d02a60f381d304ba056c02f808304220b6405484dd2101136602186b08987010c36b44b589722dd2256c577083e0a2a22ac4550bed128628285370c5e14ca07cc20f05de0b8407c44838a0616720a1c3eb028640aa20cc57707c20f7c23284190065042608781090546190a146c3750275021e043828c88c70e341b8908e86f7118c1bd447d84ba16fc37c446788ce0cc458c446792c63c82178c10905e20432222c405169e0c2a05fc3df08b602fa066c0cd021d110e1b784ca88070e245e184f087e30e2437543db8e1a1c0434e8b32879f11dc341439186620e421d0cac106120e4619b8dc086b313d4239835907c50d861c586ec85ab0b542c3435989ea11cc190c00107c101f6108807c862b12d41d04313850e0b140e94293852618aa17dc04508c6133217bc2a105070a0c01842f580861332179c31107210a4e156829285e30b1c0a942ed89320f04019409d876e0272175c29f058a00c2171c1e101d605ea16dc4cf08ee0a1404d42b9822a00c4140811c856b0bfc2228b0a8557110c0cf81a51e950a766d583311b5909d6261826f866a0cdc7af4255834236ca128c3330d85082e18085c2813b082c04e4249945604bc82c422d87be0bec1f1421986620c1a000c0010d7d085600082b483170004360416580021a9a0b1c0010d450586000862682bf00042cc40758002))) (q (q (ReplayFast.packedGroup 6 0xe9c26a83c304c602e447088bd086a01f205cc30105fa0c0c17f80b901d610d427084a90e221c9439d80c880e3008c01c80510a4e2a8c17e82ff1e2a3e6c038864306020bf418182ff09a610cc131807d01720ea419d87110e4a1cec07584a901930bcc20a80c900ce04bc31a8b75106d03ae488854d1209032618182ff0952104a05cc8cb0a9a230a03ec2fd06060bfc47988e1117a23a431c86350ac203ac19d405b804601441e0807d05fa0bfc05c85b7068e016c2af8f9480fb0d0c321405b80e20f0401180510a4e2a8c17e82ff000e0dac23585b7096a0adc1318343105a24a478a8f9b1cbe04bc31a8edb08463e62028c2fd06060bfc7c9801306060bf417f8f93001a008c17e82ff06063e4c00c805b06d6398c093807103da01441978f53055201f426f8fa10682059400b81630972032476e8f17025e2082064c4b7097203ec08980c880b7008c1b5805b05fa0c0c011805107820bfc7c980191ea6004c73181ef10ea1ef403788130972059413685650abe21f202dc12700b6074a093c0510782008c1e5405185fa0c0c17f8f93004600e400c8f53001a004c1548e6303de049c17e830305fe3e4c01180390026398c00682a9065a141413683c3078a0ddc709855f00a1049e17e830305fe3e4c00c8f53065a141413685650abe068c43e88490247083c0c841138a9a01bc41b40fb8f961f4c2a687dc819323a4416806f0fa502e61b58023804619f2052c3e307ba15cc159409d8a1215dc20c823e80670354052402380460e5c1b183b900720274019849907b902761b18023002e027401c85fd072e00641ee8451017214242bb823e817317f417e8641049e3da4053c635017224442d688a2814b0bf474180fb1d4d008e00c809d0bfa0e641cb830305fa0d8c1dc8023026600cc7318f531c2612740f7800d0552029404980a70f7a1f6413185ff0fb9008e04e8399072e0c0c17e83630072398c7a981ef05fa0c0c1dc836d01923e8400683410552044c33c8071069e1ef443880231075044e17e83031f420d0421984db0bfa0bfc28d8fa30c52187448c8883121a231c492826309460ecc49883390c6a03ae2fb8710819317f41c2851120ee157c122876d122a21f43b182630a8a17fc49440b9925e24242d7889c813b0bf401c86a1034e3daa023ce6b03de00647ac403985fa0c0c35a80390cfa011c7d3841f0d2e3ec2023c67d06060bf402380b9072e0d8c1cc831b0072048c31a80c91f4a106c163809d093a03ac2ff861d122a3e8c2af85951f4103ae43289251232153c3028883039e22d2064c2fd083e105c2108e6900663b8c24e849f07ee0bc47d68f1d029a187409788328173011c18182fd0cfa00e431981230d6a02e42ae80eb01923e9c31a8fa5083603b42c981130649032633e8047019102e601c81230172154c42c856311d102e6091836d0a921d947e0867d0072049c31a80190171049e023867d0d6a0bf418180c91f4a0b1c32b82e48193105c31e40b98d6a0bf418180b91f4e3d64515841f1f61011e18182fd0cfa00e409180470d6a0db41dc83c107860f1400c80eb01da032405c8fa71eb2107c7d881270a9223a43b285531f8228aa093c2fd0a9a1f2c42188bd004600346df40c987860ee401c86330246049c07580c90a9a153c30088a7039e21d2093c3c3077200e4091892510c223a430088b1039e1a8a075c86101d62162089c5ff042a2452064c325124902761e185630b2600cc42e849d0bfe219201cc0390d6a12f41d64039824621a401c8563125100e635a812310d203b449882fd06060bfc01c8f9b1f2618747cb857306421ad4091886901da24c417e82ff00723e6c30f861d06063e4c023884f06c6044c1ea88f3119624041d5851708760ce42c783ee8073048c4348047109e00e41b18113003223cc46580130a2e0eac17e82ff0bf61f74011833d0e2e1a6c04e806f02ee20dc10686a880731ad4091886901da24c43278047109e0bf418182ff024e24742fd84850fba05741db836b0636232c00080230a2e240419e843b0e261694399870707de129c30e88371b7e032401c412386060bf433e81d903a601c409186b502be098c272804703ba0cac0a78fa71e7e18d47d2850904f63e8c30e89250abe0c947d0831b09fa14d20a7c2fd0cfa07640e9807102be1ad427281d5084214540a78013043602e478f8e6b025e20b429f8832843719f421081d903aa057c28a814f0026107c35a84e505fa074c1318071065618d478e8ee31cd2086c0978363105217fc419432b926214fc49441238d6a19f40af82fd03b2074c13181d50246107c20b842102aa145470d8de71c3237bc0a78635002620dc0978dd0824719f40af81d903a60c0c17e80471c260ddc1bc812316ee112422585130a763e82192c9310a9a23ba10ac5ff0a9a23920bbc54d02ed05d629e886081d71ad42a6855110d21a2c428405181261f4a023c0510cfa02e434186b505fa057c1d680eb082e107c21086991dc6139410a8635126224a430e855f1dc2011c76f40eb82ea1a0c35a83030cfa057c1d6805101720bf476e84271f4a004c31a830305fa3d4c0ce8e6303de2ec444386d3041e07f456382dd05be0b4450b80eb106e0e1403783670bf61f720bac0190cf902e635a82fd06063e9c2108ee480a319f418182fd00a2107c7b140518d06) (ReplayFast.packedGroup 6 0x1baa02ac055073502f62bb80bc805700ac77e40bf84f63ff41358fc1039a366a039c04305a901be81382a680ab3f34135405183de029a015cf0500a200ac7848f1308ba02e480c80731d0101467828f0b00de3c240158133017e01440ae836f04da110c3808ff1027601540bb8d9e82bb059479040bf9e123bd402880be80df3c24099806f1de609b413d87010ec60b3c0ae406f80de04ca0a6c1170b1101be0a6801300dd0546002860a824f06841988389166613b40a84051883e15dc04c822d00a20f7a091c1750da901465bd800d00a102f620f809f013100ae782802b024e02f478485910245072613581c904f5048e4ae81b08057049c53c81231e11007600e802a85f300742c04025803a0092179c01d12cd02ee00e80ba803f007400f42ed803a199214cc01d0531015e00e805685cb007432442d5803a171a063c01d018d0b2e00e848a857b007415e4269803a09a2163c01d07750b0e00e82f8812f007404b42c1803a2ba215fc01d0de502ae00e80aa856f007433042b3803a1972156c01d0dcd0aa600e86e4854f0074370427b803a0a9a13cc01d0ccd09b600e843c84d700742004005803a0012133c01d0db902f67848eed02be02f477b416586de06842af82bf09ce07640b281d303da037a131c3891705049e785826302023c147838f0906de099c021812707120652133c01d0c19098e09980131e0a01be784836f00de093e0218e42848b0dbc16083e50c4e0a5430d821f0861090e3b786688437102c1a84215803a090a099c1331e09076e00e843d1fe21a3c80c837f1fbe11741b7820706120c445d341339e2204cc77e4177800e3922099c01d1dd605dc0998f08834f0ccc0ed4191839a049a0bbc01d1e1210f429b801702da04840bb8189800e366a0bbc00d1aed05d600e866c82db08e476041659c8e001c6ce415f87ce033a0aec4d71e4d0566205866a82af102c0a7c01d079210020a6cf09003a04ce153843d1fbe3fc4783836f02760154093cd9b000e390a05ec0bd20f9048e09183e71e1d048e00e85e08243067c082411f87d202b208cc6450e15044e00e85de820b007408f40ad803a0dd405640fb8aee13f435540f3803a177c1f940eb8ae60c8a072c01d05a9036e06d8aa101c9038627f823c81bf0cdc26f40c183de137205ec58501823bc405e8eef0af6147c2c540c987b610fa060c57b0b16161405e80bf88863bba05ec01d0af6162c2c2800d054e157c6cb8721066e113c00c8ee88173007434740af86d2038c30140a7803a25aa043c267021d01f62bb83e10002148a037c577017d016e00e85c2808f011408c40398db2038200ec30105fa00747b040338b9a09ac2eb4023855a04a41b4401d85fa1a7c00e867d02b20a5c00e8369004600e4019867d003a11ac1b3869900b60fd413c81d4807300cc00e867d06d21a640eb83f504f1008e33e8039008e008c1cb83ad0ad201bc44340478cfa008c1de8047072e016e00e867d0c6e2dd417e8263041a0e14019869900b615a4228801903fa0b2c2298f6b05fa01f40538f1c80fb3d0c72780f31d9900ce00e83670cfa01f418f82fd003a0a5c33e863700660e4c2db8417024209dc0ea820d08d62de4232809d0c82056400c81fd05ba0b7c1658017010e244441b88a301823b32043c017082e0f7c20b85730c5a003404380df0c9a10cc00e82ff08ae17d428880af02ae12c405c88d1117e23d4064859c817312c4326801d05fa03ac05c88d9017a1fb205cc0c9017103ae17e88fd0fe602f630080bd1dc903261d783b10f8902e6243815706060bfc37b859d0e7a1fa405e8414815f193400e82ff103a209c3da881b104612ac0ae83b10b3901f600e8297006611ac33e8465072616dc20b809d0c8218dc0ac801900de00e445c8887058a0a1c038c2e903f901be17e869705fa3da2023c01d008e01bc29f854311a901be00e88d90a822492036c3950311011e00e886502ea215201cc67d00720074341836705fa0c0c00c81590ad201c201cc683003a0bf4181803900320564036806f0c6a011c14b80718d82398a037c01d0d060d9c1c981ed06d2075c05781d311ba0bb458f89310a7a24a2036ce6903de3d5a01cc68303da00741b481d7015e09dc22d8367070a0bf418182ff1f263e6401c8f9b0c6a18243c9876f0aaa007446e82ed0a7a24c202dc4170d31014626a83528073007414b4033803a0da2011c367003b1a0c00e8023007201442938aa305fa0bfc019805b03ae032c0e982870bf60b0c036887510f2204c43787bd018201bc03e406d8072008c00e803300b60bf40288aa30a4e075c06582870586074c2fd82ff00e223843e58821112601b4060807d946a397a038c02300a2149c551801d03ae032c14386d103a6158c2a985511251016e019801d0046075c082836a80670bf417f80131ebd007617e867b003a008c01c80510a4e0bf41b5846b04c600cc27183c107860f141bb832d0b0e1414009812302da17e42898dbb1cca385404980fa8067004c028803900460bf41b585b70a4e11ac131801d15462dd402d832d0b0e13dc282816d002e048c2b286d908f2144c78c8dbb1f56399476f8fa9006604bc31a898480b7008c00c805106d611ac00e81ed065e059417e8dab1e86137c7b2401d803a008c01c80510a4e2a8c17e82ff00b6003478a8f9b00e2)) (q (ReplayFast.packedGroup 6 0x128422a89e50a6a0ef4196410f850a1be4356825c819b012402c802b021e022623a8b4d050a0334044410f8092394c1a1804900b200ac7bc86f904ba08340f68285061e17f40c281fd04020b44169810f08b63a640a18a050ada3df47bf81e38a06078a1a1c0491ca601240f78f6d05e70bcc190c00d1b5d0c7e1c484cc8607045c1814315800a0c0e39182db871212ba11dc405169e08ea0aec04502b90ac620f8099095a0f7c271831516e5078e2f1848312a2173a091c00d1b55042e28182b080bb011423f405985fe0124026c2491ca5012603a804900b2013402e8f41000e3cfc1188da280bb004c026c0590092061402e804d02463bca02ec04900b208bc779832b1be50126024810b08ee1704267805d045d012603a80590092078c0c2804d1e15078e117810b8092016403a8f0a817f06546d0405980b202fc2e084cf08ee078c02ec2850df20974046805d0215078e0c2804d8b820de423b82850df201340f181fc851f17041e7805d04b902fe1818eeb060602fc16d8f05000e0a3a16dc0bf0606004c78340bf860602fc72183031e0a0e3c1478009009e3b0205fcf07001a02fa02cc22f06063bac1178058828f051c0844059860637b402c830305b63c142628f0c85b70c0c02c8f0506060b6c35c8e810d2a409c29c8f0e85b73a041918f1080b3016418182db1e0e0e641af8f0485b7016418180131d090a3e1908d9a80b308bc1818ded00b208be23b82850df209742e482db05a6185202cc05906063c1472184c500763c3400281371e1e1ae42408f10829300ec02d4059829208bc267847700b20e5c14286f9051e043a02cce511c0200ec2e0836d099e11dc1568687063e0bc408885eb00b10c7e26884c10d8d08be1818f0506063c1c6f683031c8600ec1818005026e059c787869d1e1901460cf805082930c0c18f81851e0a170423b810902921be4117825c863f0c0c18f85c108ee04240a486f904ba172416d431f9c8637b4740803b0a590c6e19a844e85870cd40d182c286070f34091413583ae0c6c0ea41238092048c09a8f2f00920b56003829b9b4208c619980c883ff10fc0e3c72f0e1a102c0ff419386660f6a09ac12300923cd479883991e5e0d7c74541238092392c09a81230092009479b41358092392c0248f2f0246012479a80410092045c24081371e761ae479c41238092392c02480411e6a3cc409a8185001a36841558122826b1a74797833b1e7104be08b8480818f0fa42dd404980ea012406381351ec60c84077c0071b610126063813501d201d474d8e5500821ac415b82d50c4a1a947c18db100123b4c18f812f03be1ae407781c71f0a00bc11a804882831c3431240c7826a031c0a08007060105062628321000e36cc6c2832303520d0a063c135068e064c06382311d2a393c7b482690d721cc40a08f66818f10340638e4e832704d41a3840d098a0c0c0c98e9d1cae0fa414d4193869e09a472d86b9032639621a7c70f0e0604dc1c3838506ce0db418683e90d123a821a3c347069e08c61188e4e869f13141908ed5001236ca1a3c3471c9e129476680090c4a36aa1a3c32106060d1c00482ff1af10d1e71c8ed9092e1ae409b8ed68607120419184971c590a6e0208303053613ba0c9c137092e064a1a1cdb70d7236d219ece0b0d723822191c3e90d2500961c7802486430ccc1ed8624863f3e1c76982390a0104d618f801302690c0610a8daa826b04d419082ff039208546c0413586420c8c190831f0a0a29e409a8300842308440e943239c9e010417e8daa826b0c8c6bc819f02690c8e0208005026e19dc1f482fd1b190c86006831e84630b547b241238082048a09ac3cd04ae04d4118431f86460c7c7b882d51ca10c7e190830106460cf418f85a906750cf653c82ff1ce50cee002813686730f9c056432b807a016a18dc20d06350c861908300864b0cdc16143218642072416582151ce2001c6e143218a060c84191c007042a36b2190c321064608546be432380820bf46d6432181d200247288041056e1a947ba86bf14e10c7e17f8e5e863707f416e86a6861308941c143038082167a180c0751ede004c72a82ff8082016a17ec19f0247048c5d840c78472031a16ac04102cf05d424d402b82ce00ac78482d503a23c1c7858efd0a163c440ac8f0485ab00ac28681d11df90b3e1f48371016506460378bda82cf3c240158eeb032207440b38f0484ef0cd4201416784ee059c78342778a1a3bf20e8c1911e121644775419183223c320b3c33109ee09b40b3870d07ca0f7c2028a36832300ac0c885031e2214147838f0904da1c3451e840b1e15064601585050a06141c78481911e063c041c4826d0e1a0e6c75f8eff076a00246cc419183a200ac784827704d63f041368ff10e1a09ec7fe84f7147a10141f1845b0986064213bc5051e0d093e0f78a1683a3074401585050a06141c7848ee91df63be4777838904da025c38681ef073638fc0078ebc83a300ac28381d11df908b619983b50d861c120e8cf0900563bac2828f07071209ec136826b1ffa1c347e08a3d080a0744021819083a3133422d8aa682ef0dc40a6c03f029905761c4815c82771044172402b82ee00ac7848011027505de01580111e12093c2d540ab815609ec13b8ffd03a1059622e80c482bb13bc55984cc827702ec72241338086) (ReplayFast.packedGroup 6 0x38c37183a2840f116c08541719e6a3cbc0b88f3307120b4c0078ec3081a0e1c24783450e123ce4015871d158e15c414286f903da156c319861908b6081a169cf3303b63cf2085c389021610fa0b8cf2f061e0d54169840d03fe3cec0b886b9091e3ce2169c00f1d850a1e294843e825f00142404119807604ba07bc4110472046407b4099882202620f5c38103d6075c170828685a30b7417481fd0195024e01d8092851f17a42e8422f851e08ba15bc38905f5068619881a085630ccc0d0c26b1f9a0c5c5ac81a0853b14c41b2412d88e60f841f18447085e12ec551407f825a01fa000c00107c5093e199867482f30ccc0f44093812605e415b423b871e093a10dc4c9026d0866136870d0e0208620f4c3e90341030619880c082e33ccc7988f370a3e3cba0b6c03d098d03f601e80fc822f0e3c10640fd83460cd408b842901fa1d842a8844e82830cd433a41218e022b9c7484105808600fc6e740a180ee075a01ac0130069026611c82e480d3068c053405187da02b201ac01700a200d403481050142390a034c105003201a47278e5b1c9a2ad404c8e5d0242395c27e823d0656373a090c63505f209b472c852901c2373a082c01700a20bfc05080351e220bfc0508019020a3afc0b682ec820b0bfc0508019017a3bf2050c05100d211cc31b83591546038c11e83970ca60bc204ec0410b5501c60e981d5058a01c4189409980ea014604c80511ca5026604c80510281026604e8069013213f40288f6103de02f47bf841f0aee0f7c1f280ad014e197c701409d80d2026400c84fd00a208f40a48df8813302640288f611ef607bc06f83208133014400c8f4680d3006408280691c9639340b88121006a396a034c019020a01a47958099002e3b0a04cc035017a3cea034c019020a02840f48099013a07bc16580a7033e01a40068d9a813b005c7664099817a086c05e81ef047601a47888509083e15dc04c83df001a11941f28d9b013a036c2c38b731e1a0cfc2db423b80820bf401a800d1b6d086e7b4821b013211cc782421b80820bf409141e99e860bfc77e80698c6e0db4239836b064e01a41ee40358a12107c2bb80990ad20f7c2358367065a2dcc01a41d183160d6427c410580a23ccc00c80511e8e394c0f781048283005c768410580a20bcc7a340bd84720bb2050c0750032014479980591e8d014600b80bb1c7202ec0288577014204140f440a180a202ec0a083550aee142472782b1014202f472b4105808a02247214051828202ec0288e5b047209ec02d81051fbe00fc0ce81d11b9e13f457d41e98176054472741d19c9e07a472b41a182260c2a028c14100a20d54044824903a101ce1b782ee80a3050402885730342005c05e80731c72393c72b80a19c5a107c1ef800d07ca02846bc4073808615cc10d807302a23cba10dc1511ec9068605d8e5b1c9605040908171802e38e2090c23902420572028c14100a2141415390270176395c72581a102e101460288017017638e2106c1ef012d014602883550aee0ac2028c00d0282083411c8f3b1cb601446db420d8282083410580431cb90836153827920861d047de81ed03a6076410681211e5e3ce430e854a841b36d46d5836f058d07a657f815d801a35e2076c6850565027e281809e817b140c05e402381da008a0a5c2df09290516174829c80b305ac02c4141803202ec726410b9fe2081a073c5211fe209b2040c1750ee901a61f28068804f0354013405d800e36aa02cc059010201240f440598296017402c804902863dec0448145005502060a580e700ba0164024814102ba15e4040814281cf042c02c804902ba039a085c05d02163dc20f4c15d1ec1052e0a580491ef201740ae8f8283c7001c6d641c3800e36ea0aec04902b9059e2f5802a82bb059c23e80450055052e0e4805d1eca017402c80491ef6050c74e879b0e0218920a1c0071b65042e0098058810b042c1e3808480bb017412e81d90df207b404480490286052c12e81d90df207b43078daa8297183c6d88daf048e36120a1c00700b10176024802b028601740a5815d1ec1052e02e8143009200ac02c815d028315e40f180818c4a0504380823a80bb012404081431ef2012402e802a828b01140ba862482870124015824900920164073c0131ed902de2ab82a6812b0cbc3b180948103012401580b7008a02041818e9502863d7a040c3f90296051427d873101023a7a05bc0e7009200ac02c8e991ec23b4405b8f6d07a2078a05bc69d1efa02dc0cf8320828305043cf40e7809200ac0e180e7008a0fe40a183031ebd050e34e845f02863d9a073c0490056070c07384fb1ec2077e0d48f7c81cf012402c802b03863d841f481df1efe005c7b680e70666078e0038dae83870f3474c81c309f63a541fe85ee83873a640a5c1df1d42117c02283cd0436052c74b869d07f9055e01d8e1c826b00143918462821f010c01d8e10819b38bc0068d7480b3012402c802b019a043c0248059005611f4066804901763dea087c47d1cad0336066804900b200ac0c28135061e080437c825d021e07b4106845b08ea07f416981c31caa38b40a181571cb2396c2b881e28387116c17a4135819a012402c802b030a0a1437c825d026a043c10681e908b607f416f82d30386394410082f483871414006869d06f6070c30984f50aea)))) (q (q (q (ReplayFast.packedGroup 6 0x44e1368e0d0326068c15d8d6c80e73d8c0398f5e81f703ec2bc8471052e038c057821d0b06014a039c0391bfe056c13684730c6e01cc071830881e703cc7b283ed015a381a079c11302ee0fb407980ad1c3d05de7b18113822603cc0288e0082273d7c01c8dff0226056e1958f04822708dc5518007070a09ac7e6826f166503ce08984ea81db155c7854083807a03b47eb40738e1a0a647828473154615f41ee405f9c1609cc703403980723df401c807300be020c1f68f6d001a0c840548f810346092c10f8f7b09fa18ea02fc03900e6020c0f3805e81073d8401cc039010603cc0ad82471f6a004c02d80431cf9056e0418f6681e7020c03981e700723d9c12381a70886371c01b8fb881070664039803903ce3d8c1f581971ed602c412e845f1e0901ce01c807301063edc712811f1f3d020e0398f6101060ce4701408380723de4039c4f1065200e601a817703ce00e47b68f6100bf3df4136870101e613ac6d780371ef500e601a803900be3dcc783830b1ebd017e01c8177063e079c039815b03a6017c041831702a2022602181aa80e700e40448f671f2201cc787408982ee00e40ca831f03ce02220cacf6b056e3c1201cc0350072044c19d403980723d9c23f836f0712010c0ca8e59000e0cb201cc177063e079c01c808981e60cb401b82e28073022418f80351ed60c5c30e8389029e003c003805d080a00e476683e305160354236826109c60e744cf431f89ea08f218bc11b1c9d05de01a83171c123df47b981771ecd0c5e18f8035062e0dcc1a2851d1ebd0d1618b803f08fd0d0e7b684f11c010cfe7048e07030e3812052c035000e029219dcf7315ce3d7a196cdb5033236aa194cddd064f3814192c2471bfd0c7e7018e991ec201447be43179bba38246ff8b2d0a390bbe1778e2086170dbc02283d68607083c0fe42fd84da147c0c98d8a85d3001c0048e3c85af1d7c25f41c19cbe39c41258d7c8347187416b80b881870e3c06140858382021401b4029834600a2146c11305190a8617482a10a490bee6d680db1ee102de05b8f0a85ef35c41188e1e85e735fc1188e6e85cb0794338407780ee075e0eb81d2831b06347b742e386de0ac408d821905bb050c72b41dd808600fc6ec409f813e07746e840a185ee028215dc21f030106ee0f081bb02f90abe01e847e8037006c0e942818ce6394a0b0cafb03ce06ec0b041d783ae07841408030855b05ac00e429d8022007210ec499070507c601d847e83bb00f472241d18972054a027c7030e1e111200ec01d009e02fa0dac4f5023503260ee8646813f010401d8dee809f002c027407f80820322027c07f06aa00740278d79061e08042208e4e80ff013c729801d043a013e05d801d00fe013c04f8573036a07446d7409f809e0074156838f053a0c3c136870d076a0c6417981f11ec6102c283809f1ed10a761878daf053a10fc33a838f0a161c34137809f1b650ab603f801d04da08bc38681f0809f01fc00e804f055a06d618782af070a2a8c0da42af861e09b438683b5014a3d82156c30f014a36ba027c2ad009e093c7b1404f871e0ab4136804f0e1a0ed400a8ecc855b36ac6da81a91b090a766d882dd1b6d09a60ec83fe82370e2c08d423f829e037418f409f8bc613ec2b7831916661014197809f047e0a72064c03b1bd901fe03f801d1c86366c1278f0480ff01fc064421d9af208c472740c9809a007458e8e4f019200720f8cdaf1ec206961c783b480ff123400ec0191ca201fc00e82370032394417f8f06803b006400e8f6f1ca23ddc0d280191d2e3dbc0c78f5e834b05947b6415782ea14dc0ab40018ae6000415d409386da07c4049404b85c6005c1724029866e1a043808029009616d2062c37504cd01fe05d8f6c803b00647288f5f003a3dbc17d804100ea3db42bc82690c150076728801d1eda15ac03f401d9e623d7c728822f1e0e0104062821d1ee2002c7af8dad04de069400e82b3055e3a5a062c04106763dca03fcf070df20a140f68043055a415c062838d08b601fa15ec37505790bee044807500550be60448e4685eb157c19883a485e709d459942f1822616d20b4c38902d10bbe205840d1bd10bb67ef86591ed10b967bf840f1da10b8e3958f6085ab0694192429b87d215fa147c55904d506367c18f630a563812084c0bf051e04220b8c4f50b9504260b8818d00323cd47458f2b00923ccc79783e9019e3cba046c08d0211063605f818d051f00d47984237806a02920c6c237031a004c0b84237846e00340b84237846e3cd47458f3d011e3cba11bc1711e66006479a8e8b1b423cbc79583e90cc6392c0f780db1e6e0a6c0b184d3002e0eb4761859702620bb479d8405046e0a3a14dce8b1e5e198c72581491be105c605f8f3082d300fc1ae40bf82d202fc79782e31c9505a605f8e4b071e3ccc7978171061e0294775829b1e5609b40b4870d1d860ed40048da0817f3cbc16a838906de001c05f42d59e5e0b5479942e186ee0efa08dc04302360374266418d9c960bfc775407d88e601f2052c4731546038c1d184bb014905c679a81711e5e06341708e4b01763cca170c049045e392c795829b9dd60e3c02083290666002c6d0418d82e23cbc7258f3d05360634799429b9c960e3c14d804f1d850a6e004829a84b7096c13642dd88160d82169c36906d6) (ReplayFast.packedGroup 6 0x7142bd803700a602c201bc04b1ec637fc7b48f05090200f4357402380a201a4025802d00421ae40118051004a01cc27f807705ca0b4c0298259006e1b3c0c080310296075a03bc0d907d202da039c04b1ec63da408c8e4e80a3008c028807302923942039c051004200b40258185004604fc0c5807103b21ae40398375010607c472140739ed23dac04f8e4f010208ea028c02d009604fc0c580231b9e0b2c6f6402380460144034cf5f1ede0fa40654051809600b401086b900460094028800700a702b414683e91b610146025802d00421ae40118f631ed23dac0e3840b0f021ba411c800f1d99009606b8dfe804700b4025813f0316008c700832b1e0d008e016804b004604fc0c5815b065604fc0c5828d0311008e6ff800700e50086025802d09fe008c029809b00ee00847008f5f1ede3c1c72883750c61008603b804b005a13fc01180530136024c02880251f060084786402580a200b427f8069028a07641ba802480a301447b24077809600b427f802300a6026c03b8e011ebe3dbc0108f0680ef00b40118039009613fc029809b01b601a47c18f0d00423d92034c04b04de01a41ed875f02da157c18d8d9a80d33c1407e8daa807313fc01c4023809600b40c280230a1e04fc13687010e5e063432c8f5f03fe3da2011c04b005a13fc0118e011ee23d7c1ba80771ca200ec0f7862f01be3dbc6d6807d028a01a478340779c023d7c1ba8f71009600b403b8f07007a17740f140238096008c1698093014211cc0578f831cae031c7b240af8096147c02840a1830a01c40ec80a11e1a030c7b240a180a20cc41ba80f280a3014472740939c0e37fc0608dce8047012c016802301c601dc003802d030a02840ec80931f063c3414d8f648127012c13780f306da10e203bc56f00ee074c0ea81fb03ea09f401882270bce2c8409480ae80ef15bc27f81e5012601da071ce070a3e37fa011c02d0096061406d800700fa13fc05081d9004603e4036836d01063c1423380e31e1901b61b3836908ca01b207cc56f0bca0fd42cd40a183a616fc0fa80a081e7020c78280e38abe191a06dc04b1c0e37fc198855f07b61d7c18d80071ad900960418f0d004a390a06cc6510329035e70283231c1502c619e83231c09017e004812c8097012c74c80d70162012e02f80d901b600d42d3804b1ef1036606d8f7f01b2017a06dc0d700be00d4105803f064d036635b802c80bf017c06bc0e10059017e02f834281870dd404140a185ce072c06b405f80be3d8402d82811c06001c1468dae8127089c2f380d880d30764041405f80be2cb40a6832480bf13c46ff802d1c0a15cc0a88105000e069c6b6401b8036078407c817e80a3015c0f780c280731b3c01b801b80360794050401b8036060a01bc1bd15e100b60c2802d006e079c119806903a500de01680350072014474f402d807200dc74b80e303ce075411e8185005a017c27e81d303da00e474f8e9d1d2a0cc474d823504a6036c73f80091b0900b611e84fd03ce0754016809281c700e411e84fd1d323a742218e94806f00dc0794053852e11c42bc810101c602bc30b821d00a618442e28598806f00e474f803700720f34028cddd046a02b474a403780a200e401b8112828b1b3c0e981d50c420bac0c140379d36377474a8375006e01d47514037858e147c0ec80371d39044e02880391b0a08c474a40f380723a5a058c4f11bb9014601c8e991d2e05a46ee4039830a01440f3823303a600e4034c01303fa2d1c0a2403980a2079c0e98233030a044c0348051007208f40f381d303da13f40798f7280d3014401c81e703a608cc0c281130162079c0e981ed00d208f2058c05103ce061411981d30162044e00381fd168e06e2058c03900a208f427e81e7042e0614049805f1b623dbc1618f8281270b9c14482a080d30fac27e81bb030e3d940348daa80bf0d6403a8312805b085c0f38289054605ec016904e80a300e40288035030a017c08984fd002600340bb81d9016206ac08f8dbd1cce07bc049826683573e8c73e80c51b8d02c60588e288227017c02881ab022600d47dc8fa306ea00341788dc6835700d47148e2b1c2e0fa4125800d1ae5017e02880390026017c1f581ab015a05f20d5c3eb028d05f60a48e4e82ef074c0ea82c503fa083c0be41478ca237fa02fc051006a38147b1823501590146028805f028e07cc710414787d6032e0bb8f5e80bf014402f80cb0227047c7b340cb807202c60c78e1680bf017c01c805101620fac328815a81630fac328820504da02c4766805708b6393c0a3836880bf014401c80cb07d614446ff832300be044a079c1ab1ecd032e07980cb00a206fc0f9c11f1f2d06fe079805100723e2c2448f6683770bec7af418787d60d7c0c3838503e636ca04dc285099e11dc37c80af05a607ec04d40f380a20fac06580ad1ebe014401c8f65040a0b0c76680091b55032e02883cd007237fc19f8e0080a301440798f85007213f40dd8f671c12080c0658f73050e3c3a065c4fd08e6062c11b808d01c6001c06581d7037e14cc29a85f106950236046823683573e2c6da81930c9503ce02880f283330dd426540f380723d9c7b9851f1f1502362398637011a2a8a039ce01046235b2028c0f300e601441f68195815a3812028c3ed00a205de0568e0080a300e407d83ed00a2)) (q (ReplayFast.packedGroup 6 0x141c04940338076383c5028e18800700641e6829d022a05ac0598011001600dc27e84ff002a00cc0f3821705b2040c1b4836b06da0e1404a8b83000602042c64033853a02cc01b8015015a004400c82d308b611bc23483ad0096138c1e6829d09fe13f427a84f3001610ac019801d04da1cbc37a805b07a600ec1774037853a02cc00c805f00220b4c22d80a1079a0a7437a89531cb2181c02d803b006d02ce008829d001601fc04f80191af202cc28f833703d238ba059ce3302f239c2058c0511e8602c47a28231040a36940048ec8816305ac034404d80220132057c4fd02c102b61cf809c8157157414740699e86004c084806903ce39340ec80ab001a39340568d6b023e360a056c0c5031e376a055cf47001a2c8c05582670b7a376a055cd6b059e360a034c0691c9a3a341f485bb1be901a608481d303aa03841198069169607f2050c2b904fa0472048c19f04a9021610a8db080cb001479540638392008a013c29f0549007e0318065012204440138085003e067435d86c8813f045404e82030426141c0d9853301fe088c08e407f813a08f403f805a813b027c04e80a100323d7a054c30f04de19d472740a1813e027415380111e0a125c727409d813e002c00884fd09ea028404e80a9015600a472440ab85620bfc6cf409d89fa027c0508075041213fc149800b006a0d34008809d01560bfc72c8d7d1cea0cdc2dc861d16f902ae79184671e4a18742af8b7c813b00d4738809d1e41028604f816b014202ac05680190be502b605580a1013e004427e80ad003239c2056c0a109fa13fc7c5821b09fa027c05080ab00323c82055c0a1013e002c00884ff09fa02ac6e4824f1cb102ae050825b09fa3e0a050c51f0142027c27f80191ee5028612d809f001605ac00c85b2813f027c05080211e89028605680ab0142008427f833104da1b1418340ad8156028401084ff1e9a13f412d8f5a8157008427e8f4b013e02840108f45015313d4198826d04321c341158306814300847a1409f8142003400980a9013d028601080130071027e0f3807081370054008808700ee054c268812a812b02cc230837d07223eca049c2230a65021606a80b50551020e7668f631ec20c747b5408187ce02ca03ec0450c7d01e62788f4680ef04340e8810680e7001405f8f2c80d700840068da6809b398c7378d7f034e09b40c98e76803b01ac00c801d09fe396427e826d0e0201cc72f8e69009a35ea039c3e70692097c0e0406b803a13f46bf8e631cf60bc41b78e7700320bca026c4fd00d60ad2016c3eb005900e601c805a807b00d47288d79034e393a014c04d007a3964023801d1c9a04240148e5d1c9e131472b86b91cb608546bc80091c722ad409d403d80e60074084802904f63ff40748e2d007a1bba039c43f0e020084726800b1c5a393c58e86b280d70ccc19a8e64808f008472680eb006a394472785730342395a014c029006a01d4736824905f100a6014801d008e141c27e8100808f0a9c03585790712053c2028b4d00e611640238e4880e73914022823e80d701d4729402980523932001cb830922000a034c2c50605017e11e829c80970e0c0254057822a015a024c0210091015e08e827f05050146002810880970da403c8366800b001400882ac800b3d0c0028051001a36947a380351e923a341f4865500963d447a6822100bd012e1b780351e9219542f78f511dfa1a7412e82691e950016028800d1b4a004c7268005057a37d2002c04b00a214240098e4d006a3d240b580570d723d341f38137027a00141c9839700823bf41178163075a106c1a085e902e201aa02bc051001a369416a8f4a80a33d0c0348f471e8a012c0288f490712076c0af836f1ea23d341318f4b048a076412e8efd08be0b6c2f785d500ae1c62028c04b1e8a01a40288f4680d33d0c02580690d723d340d48e8c80d33d0c7a2816b1e9601a47a480731b4a064c15582d680e700241028ec880d33d0c7a5855f1e8a0cc40648df5009605ac03e8efd01a6393417080070aca36941a680f505562a1202fc16b06de17bc0b3829480af0f9404a405388b20d5c26540518362042c1f2845b0aee0f82025c16b053a012c7a38051001a014c7a88da51e8600d47a4815f05aa3d3434e8f4a80a7014c7a1405583da02aa029c0351e92023c746405182d60a740258f471e8a0144764816b053a01547a7405182d60a740258f471e8a05ac14e843f09b2003c726404b82d60a747a18e8d00963d1401a818f1e91012e0b5829d1e863d3c13682311b4a00243868ec90ace001c726403d83b201c201cc0391c8200ec6f54039807a18aa01bc52f167500b611081a280530164011c109004300b40708023004200b435b8ea1002638b405e80171cfd008e01180210052012c6ee8e971d4200dc74d812f000e1af201bc02100523a5c6ee8023009600b42b9805f055e3a02011c04b0042008c74b82311b0900a60108023005a13fc0148085028a07646ee8e971d3a0dd417a40298042008c01686b900960bf41368ddf1b0e3ab4014817480473a54010c021002600d4011817d04da012c380872f00ae009632c8e548047008401a804b1bfe38141f481468043012c01680210d72008c07d8571038a01a401b8039004a0a9c05683e901d900e60398dfe806f00b401180390096008407d85710d72) (ReplayFast.packedGroup 6 0x42413d8ffd04d63f040e680b920323f7c01a801f0cb2048a008c0010006008408480130017002c0f14001803a006c0028003004202fc1878049030a09ec135826d054e3ff47e0865b039a009c168807103b205cc008821f00521ae427d80010032071c01640299e1a0b2c16e40018006012401081eb00520002016cf0b05963952000c00108d6055403040278006008405f827b1ffa09ac7e081cd000a0a9c32d80b920323f7c00e802702e6087c03382dd00ba13ec32c80ef000601242b9802900da0db427286910619009e0338003004202fc13d8ffd04d63f040e682a70cb63f7c136801d003601240ec81d303aa16fc16e805d03da07d427d83db014e080c197819d0a7614d42f684f7004e0f9411283fb061a0db4036401d8036000c01080bf000a09ec135826d1ffa3f040e6801d005606a402e402b800e36d200ec0050006008405f8049030a01c40ec81730dde095c2528f0e8037000c01080bf003608dc1ac8aa30c6e11cc0c58385072a0db4000827b04d60a9c7fe8fdf1f9a3f0432d831916660734202832f07ba0f941488451061a172c0e1401b8006008405f8049000a006c00e86b904f602e47ef9019003e19647b5802d1ecd007e7c281a91ec5007600182a7003a196c7c1401d800609ec05c81c91fbe406432c8f648037000c0248021017e001413d827904d63ff45638fc1039a00640ff8f891b62026411d82e880333e1c05c901905da09ea008c003030a08442fd807b06cd001600c8e99003a004400280030042042400d8e9d0d723a541fe81388037000c01081090006016413d826b1ffa3f040e6800305822b1c7508ea31b0a000c0038e2d0476003474b401980223a6c00c80030042042474a800300b2006c75d81591d62002c0068d908037000c1358fc104f63ff4160871d08ba130c00d8e37000e07346c7401b80060b0438e845d0986034400d80cd000e004c6c3401b8006067c02a80a680330064015845d00360e24008827904d6053c38e8fcd0812101c0cb835b16660c141d7848718da31ac00f87488057004400d8ea504d63f341c483b51b12001c05d8e30803f15ec1fe80cf1d29006e00d801d80223a6a00dc01908ba000c13c871d098609ac7e0837f1ffa0084084801b1c5e001c0e68d868037006422e82790e3a130c0098e2c8033004400280030042042402c8eb71d663aa40af86b91d7100561c4826b03de046c0da84f7048500460088d85002a3a6400380bb1c5900560088d850006001c0528e2d05963a02008c00300420424005c21500050016031800380b601440058005000600440448f090082394a005c00500160a1410b805705ce0b7c04d400b800a04540058507036613f457d801503ca03fc00c803103ee066c1668086803313f401b8223078e03c200ac0050426002e0028115000600540fc80190016006c18f82d9024a007c01881ad0b6205ec279827104ca0754164802b008600f400e402b84023db46d784371ef5007e0fb8622803700140058019002a07e4001801b003e00ec7118d6f0282387200fce791baa39b40cc8e608037002c00c803f008607746b482771ba500560028011000a079c00581d90006005400d803b1ade09b4386810f034a00640ab401b9cf2375415f83751cc1005601f804303ba0afc1b78dd0800b019402d80031e8e00fc0218e4d000a13fc0158015003e00cc579801b1ea2117401c810b1bed00e627f80390c7500ce0018f47007e001400f80e11bee014c6fe402b800a000c7a3805b008a01f4070802a802b00547a44005800a00547a98015000a000c7a38f4d024209b2002cf4d000a00cc00f80031e8e0c541f88efe8067000c7a3804502be3bfa002c0331bea3d3402383eb000a000c7a3810903ce09740cb8f50808f3d3474780470101007e0288f45002a05ac0348e9102d601a400980031e86005400f8dfb1e8e00fc09a8e4c803f00540018f4703ce01ac0098e4d002e010c1598ecb0cfe039c1b6801e802b00d400a8f44809701bc377404780060dbc7a34039845202ba019c00300f100567a180031e8e00542bb826d00661364726403380063d1c1c48007088236a4007814f0822364a00ac0031e8e053c06e810a8007000c00a8033006a01cc0238033000e08dc0018015008e00cc025823d000e00e2023c033008e014411e804b86b20272023c003002a011c77e8003002a00cc03a8f5100963d3431b836d058e076404681d28097011c0018015006600d42b9800108e63bfc78082b11b31011e1368003002a0a646fa4033800600547a440298ae60fd42d0844b07bd0056019829d022a080c00a809f006e028200ac019053a00cc02f800b022a0054025801100ea080c0518237008e0a4c72c827b0ec600a46e985b91cea18742a389690a8900a60148dcb1aee0a34722404b853a019c11b807e802b0064019805f001600547d98dc51c4e0a347d04015803200cc02f800b0022012c02680151f250136136870105ee0dd41d0404b9cde375c0cc8e628067006414e809d06b2002c27e816b009a16cc00a851f0462371200acfa1028236e2001c0b1053a0064001801509fa00440058f5f01523d9200ac033000600640088e5f040a005471d4033853a017c001801900ce01fc16980a108b611a416f82e7035e04ac019801502fe09040e78076806700cc02d4037835e))) (q (q (ReplayFast.packedGroup 4 0x8b41608ac7000e0044010801505ba3e3c11d8f8c80230014009800f0712000c0938007045a003400d801d0285001e001822d00b23e0c6d8801f000e3e1435c80108043000c02c80211b62001c0084021829e10142b9820707c500560018389045a007c01580151cb1007e136870d16660cbc153902704420fb402580e517b607642ec819d03a614ec0f680aa803b000c1c4800f000a004c116800d00361ae40d4802a8037000c02c8001000a008404582010036394c72e8e51024e395c35c829304ae00bc23d8e58803715dc0998f6d002f005c7bd86b903bd005e00b8002801f00340098001000a3d7c7b18f61003615dc18b800300ba003c0cf86251d9a0644340824d1ece1ae413a401b80023d840068f5f0712000c00980591ed63da407b8ecd012e07bc00cc00f1c9d005e32d804e801b003401a8013000602140028001001a004c0018017042a0fa40d88dae802f0c0400140138046000a008cf891f0e045c72a40018002004400980030172406413d8fdf1ca200141658f071ebe08dc32c8f6e8027000c01080110212004c10a8003004204241358fc102ba000c5d8800d0121004e00280110026000c010810904f63ff41358fc1039a02e480c8fdf0d7200d400c801703de00947274017800628ac00680171b29004e00280030042) (ReplayFast.packedGroup 2 0x1ae47be40099eee023c7b64007801a004c00780071ede0024005801a8013000400180591eee3dd413582a71f82409c0e681e30402083472840078026003c0018059000200140038f811ef2004400a8f7f0132002476840158aee005a008c003000200146d7825104f5001e009800f000601640028389024e)) (q (ReplayFast.packedGroup 1 0x1c0048f5f0026001c0028001001a00240018059079a00047b08f6b0106059400c4009800601641f4800902de06dc1238f7f1ef607a40988311003e) (ReplayFast.packedGroup 0 0x340098001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28332 : (runProg 6 (evenMask 217) (s28332,get4 s28332 0) p28332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 1 [57, 58, 60] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h54 h55 h57 h67 h69 h74 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have good : Claims4 f s28332 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4133,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1210 32),Z5186,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2187 u74 74) u98 98),Z5978,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3109,(R (R Z6983 u25 25) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u67 Z331 67),Z4413,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u85 Z1506 85),Z5376,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2349 48),(R (R Z6250 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3357,(R (R (R Z7191 u25 25) u74 74) u89 89),Z3357,Z3357⟩⟩,⟨⟨Z647,Z4671,Z647,Z647⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5592,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2574 u98 98) u118 118),(R (R (R Z6496 u25 25) u89 89) u98 98),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3639,Z7414,Z3639,Z3639⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4931,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5787,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2962,Z6742,Z2962,Z2962⟩,⟨Z3856,(R (R Z7711 u25 25) u89 89),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z159,Z4223,Z159,Z159⟩,⟨Z1327,Z5241,Z1327,Z1327⟩,⟨Z2230,Z6042,Z2230,Z2230⟩,⟨(R u54 Z3167 54),Z7006,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z398,Z4509,Z398,Z398⟩,⟨(R u96 Z1547 96),Z5408,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2390 112),Z6294,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3418,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3418,Z3418⟩⟩,⟨⟨Z695,Z4711,Z695,Z695⟩,⟨Z1799,Z5679,Z1799,Z1799⟩,⟨Z2660,(R Z6542 u98 98),Z2660,Z2660⟩,⟨Z3668,Z7455,Z3668,Z3668⟩⟩,⟨⟨Z993,Z5052,Z993,Z993⟩,⟨(R Z2027 u119 119),Z5816,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2996,(R (R Z6795 u25 25) u89 89),Z2996,Z2996⟩,⟨Z3876,(R Z7748 u98 98),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4281,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1395,Z5281,Z1395,Z1395⟩,⟨(R u48 Z2259 48),Z6120,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3258 u119 119),Z7069,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z531,Z4573,Z531,Z531⟩,⟨(R u32 Z1582 32),Z5513,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2435 112),(R (R Z6357 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,(R (R Z7296 u25 25) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z747,Z4778,Z747,Z747⟩,⟨Z1852,Z5714,Z1852,Z1852⟩,⟨(R u54 Z2750 54),Z6600,(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3758,Z7532,Z3758,Z3758⟩⟩,⟨⟨Z1031,Z5077,Z1031,Z1031⟩,⟨(R u112 Z2067 112),Z5848,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,Z6849,Z3035,Z3035⟩,Z4001⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4355,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z5332,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2314,(R Z6174 u74 74),Z2314,Z2314⟩,⟨Z3319,(R Z7129 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R Z613 u74 74),Z4627,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1645 96),Z5562,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2480 112),(R (R Z6407 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3566,(R Z7359 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4877,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1897 u53 53),Z5745,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u55 (R u54 Z2843 54) 55),Z6704,(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩,⟨Z3800,(R (R (R Z7689 u25 25) u89 89) u98 98),Z3800,Z3800⟩⟩,⟨⟨(R u85 Z1122 85),Z5145,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5871,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3078,(R Z6910 u74 74),Z3078,Z3078⟩,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4173,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1219 32),Z5196,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2200,(R Z5992 u98 98),Z2200,Z2200⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6989 u25 25) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u67 Z343 67),Z4421,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1519,Z5381,Z1519,Z1519⟩,⟨(R u48 Z2360 48),Z6260,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,(R Z7196 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4683,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5624,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u113 Z2615 113),(R (R Z6504 u25 25) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3645,(R (R Z7436 u25 25) u89 89),Z3645,Z3645⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4942,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u55 Z1989 55),Z5793,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6757 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3861,(R (R Z7717 u25 25) u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4235,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1351,Z5253,Z1351,Z1351⟩,⟨Z2236,(R Z6062 u98 98),Z2236,Z2236⟩,⟨(R Z3205 u118 118),Z7019,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z404,Z4529,Z404,Z404⟩,⟨(R u96 Z1558 96),Z5416,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2406 48),(R (R Z6308 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3430,(R (R Z7256 u74 74) u98 98),Z3430,Z3430⟩⟩,⟨⟨Z721,Z4719,Z721,Z721⟩,⟨(R u67 Z1810 67),Z5692,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨Z2671,(R Z6560 u98 98),Z2671,Z2671⟩,⟨Z3699,Z7476,Z3699,Z3699⟩⟩,⟨⟨Z1014,Z5060,Z1014,Z1014⟩,⟨(R u48 Z2035 48),Z5825,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3005,Z6816,Z3005,Z3005⟩,⟨Z3881,(R Z7757 u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z249,Z4299,Z249,Z249⟩,⟨(R Z1407 u89 89),Z5289,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2273 112),(R Z6132 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3262 u119 119),Z7076,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z545,Z4585,Z545,Z545⟩,⟨(R u96 Z1602 96),Z5529,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2461 48),(R Z6362 u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3491,(R (R Z7321 u25 25) u89 89),Z3491,Z3491⟩⟩,⟨⟨Z762,Z4793,Z762,Z762⟩,⟨(R Z1865 u98 98),Z5727,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6624,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,⟨Z3762,(R (R Z7581 u25 25) u89 89),Z3762,Z3762⟩⟩,⟨⟨Z1039,Z5104,Z1039,Z1039⟩,⟨(R u112 Z2074 112),Z5855,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,Z6871,Z3044,Z3044⟩,Z4017⟩⟩,⟨⟨⟨Z303,Z4367,Z303,Z303⟩,⟨(R u96 Z1445 96),Z5355,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2330,(R (R (R Z6192 u25 25) u74 74) u89 89),Z2330,Z2330⟩,⟨Z3323,(R Z7135 u98 98),Z3323,Z3323⟩⟩,⟨⟨Z618,Z4635,Z618,Z618⟩,⟨(R u96 Z1649 96),Z5569,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2484 112),Z6416,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3613,Z7398,Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4899,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5749,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6713,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3816,(R (R (R Z7695 u25 25) u89 89) u98 98),Z3816,Z3816⟩⟩,⟨⟨(R u85 Z1129 85),Z5150,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2145,(R Z5914 u98 98),Z2145,Z2145⟩,⟨Z3086,Z6930,Z3086,Z3086⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4197,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1235 96),Z5211,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2209,Z6002,Z2209,Z2209⟩,⟨(R Z3152 u117 117),(R Z6993 u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z353,Z4481,Z353,Z353⟩,⟨(R u32 Z1523 32),Z5391,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2375 112),Z6270,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3388,(R Z7220 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z671,Z4691,Z671,Z671⟩,⟨Z1770,Z5649,Z1770,Z1770⟩,⟨Z2628,(R (R Z6512 u25 25) u89 89),Z2628,Z2628⟩,⟨Z3652,(R (R Z7442 u25 25) u89 89),Z3652,Z3652⟩⟩,⟨⟨(R u67 Z968 67),Z4992,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1999,Z5803,Z1999,Z1999⟩,⟨Z2985,(R Z6763 u74 74),Z2985,Z2985⟩,⟨Z3866,(R (R Z7731 u25 25) u89 89),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4245,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5265,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2241,Z6076,Z2241,Z2241⟩,⟨(R Z3210 u118 118),(R Z7046 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z475,Z4539,Z475,Z475⟩,⟨Z1572,Z5466,Z1572,Z1572⟩,⟨(R u48 Z2411 48),Z6316,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3437,(R Z7264 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z736,Z4731,Z736,Z736⟩,⟨Z1821,Z5698,Z1821,Z1821⟩,⟨Z2675,Z6572,Z2675,Z2675⟩,⟨Z3706,(R (R Z7513 u25 25) u89 89),Z3706,Z3706⟩⟩,⟨⟨Z1018,Z5064,Z1018,Z1018⟩,⟨(R u48 Z2045 48),Z5830,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6832 u25 25) u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3977,(R Z7768 u98 98),Z3977,Z3977⟩⟩⟩,⟨⟨⟨Z262,Z4315,Z262,Z262⟩,⟨Z1411,Z5303,Z1411,Z1411⟩,⟨(R u112 Z2280 112),Z6144,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7119 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u67 Z558 67),Z4599,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1606 96),Z5543,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2472 112),Z6378,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3500,(R (R Z7345 u25 25) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z774,Z4846,Z774,Z774⟩,⟨Z1869,Z5733,Z1869,Z1869⟩,⟨(R u55 Z2797 55),Z6646,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3767,(R (R Z7587 u25 25) u89 89),Z3767,Z3767⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5132,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5859,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3048,(R Z6891 u98 98),Z3048,Z3048⟩,Z4033⟩⟩,⟨⟨⟨Z310,Z4383,Z310,Z310⟩,⟨(R u96 Z1452 96),Z5362,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2338,(R Z6204 u74 74),Z2338,Z2338⟩,⟨Z3327,Z7139,Z3327,Z3327⟩⟩,⟨⟨Z626,Z4645,Z626,Z626⟩,⟨(R u96 Z1653 96),Z5576,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z6428,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3617,Z7403,Z3617,Z3617⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4910,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1931,Z5766,Z1931,Z1931⟩,⟨(R u113 Z2924 113),Z6724,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3821,(R (R Z7699 u25 25) u89 89),Z3821,Z3821⟩⟩,⟨⟨(R u55 Z1168 55),Z5160,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2159,Z5956,Z2159,Z2159⟩,⟨Z3098,(R (R Z6948 u25 25) u89 89),Z3098,Z3098⟩,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4211,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1242 96),Z5230,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2218,Z6026,Z2218,Z2218⟩,⟨(R Z3157 u117 117),(R Z6999 u98 98),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z374,Z4497,Z374,Z374⟩,⟨(R u32 Z1533 32),Z5396,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2385 112),Z6286,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,(R (R (R Z7240 u25 25) u74 74) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z679,Z4703,Z679,Z679⟩,⟨(R (R Z1791 u3 3) u51 51),Z5668,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2648,(R (R Z6528 u25 25) u89 89),Z2648,Z2648⟩,⟨Z3661,(R Z7447 u98 98),Z3661,Z3661⟩⟩,⟨⟨Z980,Z5014,Z980,Z980⟩,⟨Z2016,Z5812,Z2016,Z2016⟩,⟨Z2991,Z6780,Z2991,Z2991⟩,⟨Z3870,(R Z7739 u98 98),Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4257,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1380,Z5271,Z1380,Z1380⟩,⟨(R u48 Z2249 48),(R Z6104 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u55 Z3225 55),(R (R Z7057 u25 25) u89 89),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z512,Z4551,Z512,Z512⟩,⟨(R u32 Z1576 32),Z5499,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2431 112),Z6326,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,(R Z7291 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z740,Z4758,Z740,Z740⟩,⟨Z1839,Z5706,Z1839,Z1839⟩,⟨Z2679,Z6592,Z2679,Z2679⟩,⟨Z3715,(R (R Z7519 u25 25) u89 89),Z3715,Z3715⟩⟩,⟨⟨Z1027,Z5069,Z1027,Z1027⟩,⟨(R u112 Z2058 112),Z5834,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3026,(R Z6841 u98 98),Z3026,Z3026⟩,⟨Z3989,Z7820,Z3989,Z3989⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4339,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1420 32),Z5307,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2292,Z6160,Z2292,Z2292⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7125 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z588,Z4615,Z588,Z588⟩,⟨(R u32 Z1629 32),Z5557,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2476 112),Z6396,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3510,(R (R Z7351 u25 25) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4861,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1880,Z5741,Z1880,Z1880⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6668,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3774,(R Z7596 u98 98),Z3774,Z3774⟩⟩,⟨⟨Z1095,Z5141,Z1095,Z1095⟩,⟨Z2121,Z5864,Z2121,Z2121⟩,⟨Z3052,Z6895,Z3052,Z3052⟩,Z4043⟩⟩,⟨⟨⟨Z320,Z4399,Z320,Z320⟩,⟨(R (R Z1487 u21 21) u25 25),Z5369,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2342,(R Z6224 u74 74),Z2342,Z2342⟩,⟨Z3335,Z7146,Z3335,Z3335⟩⟩,⟨⟨(R Z639 u9 9),Z4663,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1657 96),Z5582,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6444,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3632,Z7409,Z3632,Z3632⟩⟩,⟨⟨Z927,Z4921,Z927,Z927⟩,⟨Z1959,Z5778,Z1959,Z1959⟩,⟨(R u113 Z2936 113),(R (R Z6737 u25 25) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3842,(R (R Z7705 u25 25) u89 89),Z3842,Z3842⟩⟩,⟨⟨(R u85 Z1186 85),Z5179,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2183 u98 98),(R Z5964 u74 74),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3103,Z6963,Z3103,Z3103⟩,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4157,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1212 32),Z5188,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z5986 u25 25) u89 89),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3115,(R (R Z6984 u25 25) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u67 Z332 67),Z4415,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u85 Z1507 85),Z5377,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2350 48),(R (R Z6252 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3359,(R (R Z7192 u74 74) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z654,Z4677,Z654,Z654⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5597,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z6498 u25 25) u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3641,Z7421,Z3641,Z3641⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4932,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5788,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2965,(R Z6751 u74 74),Z2965,Z2965⟩,⟨Z3858,(R (R Z7712 u25 25) u89 89),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z160,Z4227,Z160,Z160⟩,⟨(R Z1329 u25 25),Z5242,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2231,Z6050,Z2231,Z2231⟩,⟨(R u54 Z3175 54),Z7010,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z400,Z4511,Z400,Z400⟩,⟨(R u96 Z1548 96),Z5409,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2402 48),Z6298,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3420,(R (R (R Z7247 u25 25) u74 74) u89 89),Z3420,Z3420⟩⟩,⟨⟨Z697,Z4713,Z697,Z697⟩,⟨(R u67 Z1800 67),Z5681,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨Z2664,(R Z6544 u98 98),Z2664,Z2664⟩,⟨Z3670,Z7458,Z3670,Z3670⟩⟩,⟨⟨Z999,Z5053,Z999,Z999⟩,⟨(R Z2028 u119 119),Z5819,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2997,Z6799,Z2997,Z2997⟩,⟨Z3878,(R Z7751 u98 98),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4283,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1403,Z5283,Z1403,Z1403⟩,⟨(R u48 Z2260 48),(R (R Z6126 u25 25) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3259 u119 119),(R (R Z7071 u25 25) u89 89),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4575,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),Z5514,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2436 112),(R (R Z6358 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3467,(R (R Z7309 u25 25) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z748,Z4779,Z748,Z748⟩,⟨Z1853,Z5720,Z1853,Z1853⟩,⟨(R u54 Z2754 54),Z6604,(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3759,(R (R (R Z7578 u25 25) u89 89) u98 98),Z3759,Z3759⟩⟩,⟨⟨Z1036,Z5078,Z1036,Z1036⟩,⟨(R u112 Z2070 112),Z5849,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3037,Z6850,Z3037,Z3037⟩,Z4009⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4361,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1432 32),Z5336,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2315,(R Z6176 u74 74),Z2315,Z2315⟩,⟨Z3320,(R Z7130 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z614 u74 74),Z4629,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1646 96),Z5563,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2481 112),(R (R Z6408 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3572,(R Z7360 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4879,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,Z5746,Z1899,Z1899⟩,⟨(R u55 (R u54 Z2844 54) 55),Z6708,(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩,⟨Z3810,(R (R (R Z7690 u25 25) u89 89) u98 98),Z3810,Z3810⟩⟩,⟨⟨(R u85 Z1124 85),Z5146,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5872,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3080,(R Z6914 u74 74),Z3080,Z3080⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4181,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1221 32),Z5198,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2203,Z5994,Z2203,Z2203⟩,⟨Z3141,(R (R Z6990 u25 25) u89 89),Z3141,Z3141⟩⟩,⟨⟨(R u67 Z345 67),Z4445,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u32 Z1520 32),Z5386,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),Z6264,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3380,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3380,Z3380⟩⟩,⟨⟨(R Z668 u69 69),Z4685,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5630,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u113 Z2616 113),(R (R Z6506 u25 25) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3647,(R (R Z7437 u25 25) u89 89),Z3647,Z3647⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4946,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1990,Z5794,Z1990,Z1990⟩,⟨Z2978,(R Z6758 u74 74),Z2978,Z2978⟩,⟨Z3862,(R (R Z7720 u25 25) u89 89),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4237,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5255,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2237,Z6066,Z2237,Z2237⟩,⟨(R Z3206 u118 118),Z7024,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z405,Z4533,Z405,Z405⟩,⟨(R u96 Z1559 96),Z5417,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2407 48),(R Z6310 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,(R Z7258 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R Z723 u74 74),Z4721,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u67 Z1811 67),Z5694,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨Z2672,(R Z6564 u98 98),Z2672,Z2672⟩,⟨Z3701,(R (R Z7490 u25 25) u89 89),Z3701,Z3701⟩⟩,⟨⟨Z1015,Z5061,Z1015,Z1015⟩,⟨(R u48 Z2038 48),Z5826,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3006,(R (R (R Z6829 u25 25) u89 89) u98 98),Z3006,Z3006⟩,⟨Z3885,(R Z7758 u98 98),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z251,Z4301,Z251,Z251⟩,⟨(R Z1408 u89 89),Z5291,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2274 112),Z6138,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,(R (R Z7084 u25 25) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z548,Z4587,Z548,Z548⟩,⟨(R u96 Z1603 96),Z5537,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2466 48),(R Z6364 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3495,Z7325,Z3495,Z3495⟩⟩,⟨⟨Z771,Z4822,Z771,Z771⟩,⟨(R Z1866 u98 98),Z5729,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6628,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,⟨Z3763,(R (R Z7582 u25 25) u89 89),Z3763,Z3763⟩⟩,⟨⟨Z1040,Z5122,Z1040,Z1040⟩,⟨(R u112 Z2076 112),Z5856,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3045,Z6886,Z3045,Z3045⟩,Z4019⟩⟩,⟨⟨⟨Z304,Z4369,Z304,Z304⟩,⟨(R u96 Z1446 96),Z5357,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2332,(R (R Z6193 u74 74) u98 98),Z2332,Z2332⟩,⟨Z3324,(R Z7136 u98 98),Z3324,Z3324⟩⟩,⟨⟨Z620,Z4637,Z620,Z620⟩,⟨(R u96 Z1650 96),Z5570,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),Z6420,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,(R (R Z7400 u25 25) u89 89),Z3614,Z3614⟩⟩,⟨⟨Z883,Z4900,Z883,Z883⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5757,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R Z2892 u118 118),Z6718,(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3817,(R (R (R Z7696 u25 25) u89 89) u98 98),Z3817,Z3817⟩⟩,⟨⟨(R Z1147 u118 118),Z5151,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2146,Z5922,Z2146,Z2146⟩,⟨Z3087,Z6933,Z3087,Z3087⟩,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4199,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 Z1236 96),Z5217,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2210,Z6008,Z2210,Z2210⟩,⟨(R Z3153 u117 117),(R Z6994 u98 98),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z354,Z4483,Z354,Z354⟩,⟨(R u32 Z1530 32),Z5393,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2376 112),Z6272,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,(R Z7224 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z676,Z4693,Z676,Z676⟩,⟨(R Z1787 u3 3),Z5652,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2645,(R (R Z6522 u25 25) u89 89),Z2645,Z2645⟩,⟨Z3653,(R (R Z7443 u25 25) u89 89),Z3653,Z3653⟩⟩,⟨⟨Z969,Z4996,Z969,Z969⟩,⟨Z2004,Z5805,Z2004,Z2004⟩,⟨Z2988,Z6766,Z2988,Z2988⟩,⟨Z3867,(R Z7734 u98 98),Z3867,Z3867⟩⟩⟩,⟨⟨⟨Z185,Z4247,Z185,Z185⟩,⟨(R (R Z1358 u74 74) u89 89),Z5266,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2242,Z6078,Z2242,Z2242⟩,⟨Z3211,(R Z7047 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4545,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),Z5480,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2428 112),Z6320,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3443,(R Z7277 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z737,Z4745,Z737,Z737⟩,⟨Z1822,Z5702,Z1822,Z1822⟩,⟨Z2676,Z6574,Z2676,Z2676⟩,⟨Z3708,(R (R Z7514 u25 25) u89 89),Z3708,Z3708⟩⟩,⟨⟨Z1019,Z5066,Z1019,Z1019⟩,⟨(R u48 Z2047 48),Z5831,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6833 u25 25) u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3981,Z7776,Z3981,Z3981⟩⟩⟩,⟨⟨⟨Z263,Z4333,Z263,Z263⟩,⟨(R Z1412 u89 89),Z5304,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2281 112),Z6146,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7120 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z561 u73 73),Z4605,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1607 96),Z5547,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2473 112),Z6380,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3501,(R (R Z7346 u25 25) u89 89),Z3501,Z3501⟩⟩,⟨⟨Z775,Z4848,Z775,Z775⟩,⟨(R Z1870 u98 98),Z5734,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u55 Z2807 55),Z6648,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3769,(R Z7590 u98 98),Z3769,Z3769⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5133,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5861,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3049,Z6892,Z3049,Z3049⟩,Z4035⟩⟩,⟨⟨⟨Z314,Z4389,Z314,Z314⟩,⟨(R u96 Z1457 96),Z5363,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2339,(R Z6206 u74 74),Z2339,Z2339⟩,⟨Z3328,Z7142,Z3328,Z3328⟩⟩,⟨⟨Z627,Z4647,Z627,Z627⟩,⟨(R u96 Z1654 96),Z5577,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2506 113),Z6438,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,Z7404,Z3618,Z3618⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4912,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u54 Z1934 54),Z5767,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2927 113),Z6728,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3823,(R (R Z7702 u25 25) u89 89),Z3823,Z3823⟩⟩,⟨⟨(R u85 Z1175 85),Z5161,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2162,Z5958,Z2162,Z2162⟩,⟨Z3099,Z6952,Z3099,Z3099⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4215,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u96 Z1245 96),Z5231,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2223,Z6030,Z2223,Z2223⟩,⟨Z3158,(R Z7000 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z377,Z4501,Z377,Z377⟩,⟨(R u32 Z1534 32),Z5404,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),Z6288,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,(R (R (R Z7241 u25 25) u74 74) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z680,Z4705,Z680,Z680⟩,⟨Z1796,Z5669,Z1796,Z1796⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6532 u25 25) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3663,(R Z7450 u98 98),Z3663,Z3663⟩⟩,⟨⟨(R Z984 u81 81),Z5015,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2018,Z5813,Z2018,Z2018⟩,⟨Z2993,(R (R Z6782 u25 25) u89 89),Z2993,Z2993⟩,⟨Z3871,(R Z7740 u98 98),Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4259,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1382 u25 25),Z5272,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2253 48),Z6108,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u55 Z3228 55),(R Z7058 u98 98),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z518,Z4557,Z518,Z518⟩,⟨(R u32 Z1577 32),Z5503,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2432 112),Z6344,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,(R Z7292 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z741,Z4763,Z741,Z741⟩,⟨Z1840,Z5707,Z1840,Z1840⟩,⟨Z2680,Z6594,Z2680,Z2680⟩,⟨Z3716,(R (R Z7520 u25 25) u89 89),Z3716,Z3716⟩⟩,⟨⟨Z1028,Z5070,Z1028,Z1028⟩,⟨(R u112 Z2061 112),Z5836,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3028,(R Z6842 u98 98),Z3028,Z3028⟩,Z3993⟩⟩,⟨⟨⟨Z289,Z4345,Z289,Z289⟩,⟨(R u32 Z1425 32),Z5308,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,Z6164,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7126 u25 25) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z590,Z4617,Z590,Z590⟩,⟨(R u32 Z1642 32),Z5558,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2477 112),Z6400,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3512,(R Z7353 u98 98),Z3512,Z3512⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4862,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1892 u53 53),Z5742,(R Z1892 u53 53),(R Z1892 u53 53)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6670,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3793,Z7612,Z3793,Z3793⟩⟩,⟨⟨(R u54 Z1113 54),Z5142,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z2130 u97 97),Z5865,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3054,(R Z6904 u74 74),Z3054,Z3054⟩,Z4045⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4405,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5370,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2343,Z6234,Z2343,Z2343⟩,⟨Z3337,Z7152,Z3337,Z3337⟩⟩,⟨⟨(R Z640 u9 9),Z4665,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1658 96),Z5583,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2550 113),Z6446,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,Z7410,Z3633,Z3633⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4924,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5779,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2946,(R Z6738 u98 98),Z2946,Z2946⟩,⟨Z3847,(R (R Z7706 u25 25) u89 89),Z3847,Z3847⟩⟩,⟨⟨(R u85 Z1188 85),Z5183,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2184 u74 74) u98 98),Z5966,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3104,Z6964,Z3104,Z3104⟩,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4161,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1215 32),Z5189,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R (R Z5988 u25 25) u89 89),Z2189,Z2189⟩,⟨Z3121,(R (R Z6985 u25 25) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u67 Z333 67),Z4417,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u85 Z1512 85),Z5378,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2351 48),(R Z6254 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3372,(R Z7193 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z660,Z4679,Z660,Z660⟩,⟨Z1723,Z5603,Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R (R Z6500 u25 25) u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3642,(R (R (R Z7434 u25 25) u89 89) u98 98),Z3642,Z3642⟩⟩,⟨⟨Z936,Z4936,Z936,Z936⟩,⟨Z1977,Z5789,Z1977,Z1977⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z6753 u25 25) u74 74) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3859,(R (R Z7715 u25 25) u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z161,Z4229,Z161,Z161⟩,⟨Z1333,Z5248,Z1333,Z1333⟩,⟨Z2232,(R (R Z6058 u25 25) u89 89),Z2232,Z2232⟩,⟨(R u54 Z3176 54),Z7013,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z401,Z4521,Z401,Z401⟩,⟨(R u96 Z1549 96),Z5413,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2404 48),Z6300,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3424,(R (R Z7250 u74 74) u98 98),Z3424,Z3424⟩⟩,⟨⟨Z705,Z4715,Z705,Z705⟩,⟨Z1808,Z5683,Z1808,Z1808⟩,⟨Z2668,(R Z6546 u98 98),Z2668,Z2668⟩,⟨Z3680,Z7460,Z3680,Z3680⟩⟩,⟨⟨Z1005,Z5056,Z1005,Z1005⟩,⟨(R Z2029 u119 119),Z5823,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2998,(R (R Z6807 u25 25) u89 89),Z2998,Z2998⟩,⟨Z3879,(R Z7752 u98 98),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4289,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1404,Z5286,Z1404,Z1404⟩,⟨(R u48 Z2261 48),(R (R Z6128 u25 25) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3260,(R Z7072 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4579,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),Z5524,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2437 112),(R (R Z6359 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,Z7314,Z3488,Z3488⟩⟩,⟨⟨Z749,Z4780,Z749,Z749⟩,⟨Z1854,Z5721,Z1854,Z1854⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6608,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,⟨Z3760,(R (R Z7579 u25 25) u89 89),Z3760,Z3760⟩⟩,⟨⟨Z1037,Z5083,Z1037,Z1037⟩,⟨(R u112 Z2071 112),Z5852,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3042,Z6863,Z3042,Z3042⟩,Z4011⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4363,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1440 96),Z5339,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2326,(R Z6178 u74 74),Z2326,Z2326⟩,⟨Z3321,(R Z7131 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z616,Z4631,Z616,Z616⟩,⟨(R u96 Z1647 96),Z5564,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2482 112),(R Z6410 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3575,(R Z7361 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4880,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5747,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6710,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3811,(R (R (R Z7691 u25 25) u89 89) u98 98),Z3811,Z3811⟩⟩,⟨⟨(R u85 Z1126 85),Z5147,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2136,(R Z5887 u74 74),Z2136,Z2136⟩,⟨Z3081,(R (R Z6921 u25 25) u89 89),Z3081,Z3081⟩,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4185,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u96 Z1229 96),Z5202,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2204,Z5996,Z2204,Z2204⟩,⟨Z3147,(R (R Z6991 u25 25) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z346,Z4459,Z346,Z346⟩,⟨(R u32 Z1521 32),Z5388,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),Z6266,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,(R (R (R Z7216 u25 25) u74 74) u89 89),Z3384,Z3384⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4687,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5634,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u113 Z2617 113),(R (R Z6508 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3649,(R (R Z7438 u25 25) u89 89),Z3649,Z3649⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4979,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u55 Z1993 55),Z5798,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2983,(R Z6761 u74 74),Z2983,Z2983⟩,⟨Z3863,(R (R Z7721 u25 25) u89 89),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4239,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R Z1355 u89 89),Z5257,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2238,Z6072,Z2238,Z2238⟩,⟨Z3207,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z471,Z4535,Z471,Z471⟩,⟨(R u96 Z1560 96),Z5453,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2408 48),(R Z6312 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,(R Z7259 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z724,Z4723,Z724,Z724⟩,⟨(R Z1812 u97 97),Z5695,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2673,(R Z6566 u98 98),Z2673,Z2673⟩,⟨Z3703,Z7492,Z3703,Z3703⟩⟩,⟨⟨Z1016,Z5062,Z1016,Z1016⟩,⟨(R u48 Z2039 48),Z5827,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3009,(R (R Z6830 u25 25) u89 89),Z3009,Z3009⟩,⟨Z3886,(R Z7766 u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z256,Z4303,Z256,Z256⟩,⟨(R Z1409 u89 89),Z5293,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2275 112),Z6140,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7096 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u67 Z556 67),Z4589,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1604 96),Z5540,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2467 48),Z6366,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3496,(R (R (R Z7343 u25 25) u89 89) u98 98),Z3496,Z3496⟩⟩,⟨⟨Z772,Z4839,Z772,Z772⟩,⟨(R Z1867 u98 98),Z5730,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u55 Z2795 55),Z6632,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3764,(R (R Z7585 u25 25) u89 89),Z3764,Z3764⟩⟩,⟨⟨Z1041,Z5127,Z1041,Z1041⟩,⟨Z2083,Z5857,Z2083,Z2083⟩,⟨Z3046,Z6888,Z3046,Z3046⟩,Z4025⟩⟩,⟨⟨⟨Z308,Z4373,Z308,Z308⟩,⟨(R u96 Z1450 96),Z5359,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2334,(R (R Z6195 u74 74) u98 98),Z2334,Z2334⟩,⟨Z3325,Z7137,Z3325,Z3325⟩⟩,⟨⟨Z621,Z4641,Z621,Z621⟩,⟨(R u96 Z1651 96),Z5573,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2487 112),Z6424,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3615,(R Z7401 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R Z904 u2 2),Z4903,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1924,Z5764,Z1924,Z1924⟩,⟨Z2920,(R (R Z6720 u25 25) u89 89),Z2920,Z2920⟩,⟨Z3818,(R (R Z7697 u25 25) u89 89),Z3818,Z3818⟩⟩,⟨⟨Z1148,Z5152,Z1148,Z1148⟩,⟨Z2156,Z5942,Z2156,Z2156⟩,⟨Z3092,(R (R Z6935 u25 25) u89 89),Z3092,Z3092⟩,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4201,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1238 96),Z5221,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2211,Z6020,Z2211,Z2211⟩,⟨(R Z3155 u117 117),(R Z6995 u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z359,Z4485,Z359,Z359⟩,⟨(R u32 Z1531 32),Z5394,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2377 112),Z6282,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,(R (R (R (R Z7238 u25 25) u74 74) u89 89) u98 98),Z3394,Z3394⟩⟩,⟨⟨Z677,Z4695,Z677,Z677⟩,⟨(R (R Z1788 u3 3) u51 51),Z5658,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2646,(R (R Z6524 u25 25) u89 89),Z2646,Z2646⟩,⟨Z3656,(R Z7444 u98 98),Z3656,Z3656⟩⟩,⟨⟨(R u67 Z972 67),Z5001,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z2007,Z5807,Z2007,Z2007⟩,⟨Z2989,(R (R Z6768 u25 25) u89 89),Z2989,Z2989⟩,⟨Z3868,(R Z7735 u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z186,Z4249,Z186,Z186⟩,⟨(R Z1359 u74 74),Z5267,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2247 48),Z6094,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u55 Z3222 55),(R Z7050 u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4547,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),Z5482,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2429 112),Z6322,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3445,(R Z7280 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z738,Z4751,Z738,Z738⟩,⟨Z1828,Z5703,Z1828,Z1828⟩,⟨Z2677,Z6576,Z2677,Z2677⟩,⟨Z3710,(R (R Z7515 u25 25) u89 89),Z3710,Z3710⟩⟩,⟨⟨Z1024,Z5067,Z1024,Z1024⟩,⟨(R u48 Z2048 48),Z5832,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6836 u25 25) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3983,Z7779,Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z267,Z4335,Z267,Z267⟩,⟨Z1413,Z5305,Z1413,Z1413⟩,⟨(R u112 Z2285 112),Z6148,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7121 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z567,Z4607,Z567,Z567⟩,⟨(R u96 Z1608 96),Z5551,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2474 112),Z6392,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3505,(R (R Z7347 u25 25) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z777,Z4854,Z777,Z777⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6652,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3771,(R Z7594 u98 98),Z3771,Z3771⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5137,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2110,Z5862,Z2110,Z2110⟩,⟨Z3050,Z6893,Z3050,Z3050⟩,Z4037⟩⟩,⟨⟨⟨Z315,Z4391,Z315,Z315⟩,⟨(R u96 Z1458 96),Z5365,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2340,(R Z6210 u74 74),Z2340,Z2340⟩,⟨Z3331,Z7144,Z3331,Z3331⟩⟩,⟨⟨Z628,Z4651,Z628,Z628⟩,⟨(R u96 Z1655 96),Z5580,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2508 113),Z6440,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3619,Z7405,Z3619,Z3619⟩⟩,⟨⟨Z920,Z4915,Z920,Z920⟩,⟨(R u54 Z1943 54),Z5775,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2930 113),(R Z6731 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3824,(R (R Z7703 u25 25) u89 89),Z3824,Z3824⟩⟩,⟨⟨(R u85 Z1177 85),Z5164,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2165,Z5960,Z2165,Z2165⟩,⟨Z3100,(R (R Z6960 u25 25) u89 89),Z3100,Z3100⟩,Z4097⟩⟩⟩,⟨⟨⟨⟨Z141,Z4219,Z141,Z141⟩,⟨(R u96 Z1247 96),Z5235,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2226,(R Z6036 u74 74),Z2226,Z2226⟩,⟨(R u54 Z3163 54),Z7001,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z378,Z4503,Z378,Z378⟩,⟨(R u32 Z1535 32),Z5405,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2388 112),Z6290,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3412,(R (R (R Z7242 u25 25) u74 74) u89 89),Z3412,Z3412⟩⟩,⟨⟨Z689,Z4707,Z689,Z689⟩,⟨Z1797,Z5671,Z1797,Z1797⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6536 u98 98),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3665,(R Z7451 u98 98),Z3665,Z3665⟩⟩,⟨⟨Z989,Z5028,Z989,Z989⟩,⟨(R Z2024 u119 119),Z5814,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2994,Z6784,Z2994,Z2994⟩,⟨Z3874,(R Z7741 u98 98),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4269,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1384 u25 25),Z5274,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨(R u48 Z2254 48),Z6110,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u55 Z3229 55),Z7061,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z519,Z4559,Z519,Z519⟩,⟨(R u32 Z1578 32),Z5505,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2433 112),Z6348,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,Z7293,Z3460,Z3460⟩⟩,⟨⟨Z742,Z4775,Z742,Z742⟩,⟨Z1841,Z5712,Z1841,Z1841⟩,⟨(R u54 Z2748 54),Z6596,(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3719,(R (R Z7521 u25 25) u89 89),Z3719,Z3719⟩⟩,⟨⟨Z1029,Z5071,Z1029,Z1029⟩,⟨(R u112 Z2064 112),Z5837,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,(R Z6845 u98 98),Z3031,Z3031⟩,Z3995⟩⟩,⟨⟨⟨Z293,Z4351,Z293,Z293⟩,⟨(R u32 Z1426 32),Z5309,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2312,Z6166,Z2312,Z2312⟩,⟨Z3317,(R (R Z7127 u25 25) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z591,Z4619,Z591,Z591⟩,⟨(R u96 Z1643 96),Z5560,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2478 112),(R (R Z6405 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3528,(R Z7355 u98 98),Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4865,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1894 u53 53),Z5743,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2840,Z6672,Z2840,Z2840⟩,⟨Z3794,Z7615,Z3794,Z3794⟩⟩,⟨⟨(R u54 Z1114 54),Z5143,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5869,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3075,(R (R (R Z6906 u25 25) u74 74) u89 89),Z3075,Z3075⟩,Z4047⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4407,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u85 Z1500 85),Z5374,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2344,Z6238,Z2344,Z2344⟩,⟨Z3339,Z7155,Z3339,Z3339⟩⟩,⟨⟨(R Z643 u9 9),Z4667,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5585,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6448,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,(R (R Z7412 u25 25) u89 89),Z3635,Z3635⟩⟩,⟨⟨(R Z931 u81 81),Z4926,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5784,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2958,Z6739,Z2958,Z2958⟩,⟨Z3854,(R (R Z7709 u25 25) u89 89),Z3854,Z3854⟩⟩,⟨⟨(R Z1199 u119 119),Z5184,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2185 u74 74),Z5968,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3105,Z6965,Z3105,Z3105⟩,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4171,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1218 32),Z5192,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2191,(R Z5990 u98 98),Z2191,Z2191⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6986 u25 25) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z336,Z4419,Z336,Z336⟩,⟨(R Z1515 u89 89),Z5380,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2359 48),Z6258,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,(R Z7195 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4681,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1734 u2 2),Z5610,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u113 Z2605 113),(R (R Z6502 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3644,(R (R Z7435 u25 25) u89 89),Z3644,Z3644⟩⟩,⟨⟨Z941,Z4940,Z941,Z941⟩,⟨(R u55 Z1980 55),Z5792,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6755 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3860,(R (R Z7716 u25 25) u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4231,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1348,Z5252,Z1348,Z1348⟩,⟨Z2235,(R (R Z6060 u25 25) u89 89),Z2235,Z2235⟩,⟨Z3181,Z7016,Z3181,Z3181⟩⟩,⟨⟨Z403,Z4523,Z403,Z403⟩,⟨(R u96 Z1556 96),Z5414,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2405 48),(R (R Z6306 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3427,(R (R Z7255 u74 74) u98 98),Z3427,Z3427⟩⟩,⟨⟨(R Z720 u74 74),Z4717,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u67 Z1809 67),Z5684,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨Z2670,(R Z6548 u98 98),Z2670,Z2670⟩,⟨Z3697,Z7471,Z3697,Z3697⟩⟩,⟨⟨Z1010,Z5058,Z1010,Z1010⟩,⟨Z2030,Z5824,Z2030,Z2030⟩,⟨Z2999,Z6811,Z2999,Z2999⟩,⟨Z3880,(R Z7753 u98 98),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z247,Z4297,Z247,Z247⟩,⟨Z1406,Z5288,Z1406,Z1406⟩,⟨(R u112 Z2269 112),(R Z6130 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3261 u119 119),Z7073,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4583,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),Z5526,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2457 48),(R (R Z6360 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3489,Z7317,Z3489,Z3489⟩⟩,⟨⟨Z761,Z4789,Z761,Z761⟩,⟨Z1864,Z5726,Z1864,Z1864⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6620,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,⟨Z3761,(R (R Z7580 u25 25) u89 89),Z3761,Z3761⟩⟩,⟨⟨Z1038,Z5097,Z1038,Z1038⟩,⟨(R u112 Z2073 112),Z5853,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3043,Z6866,Z3043,Z3043⟩,Z4013⟩⟩,⟨⟨⟨Z300,Z4365,Z300,Z300⟩,⟨(R u96 Z1444 96),Z5353,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2329,(R (R (R Z6190 u25 25) u74 74) u89 89),Z2329,Z2329⟩,⟨Z3322,(R Z7134 u98 98),Z3322,Z3322⟩⟩,⟨⟨(R Z617 u74 74),Z4633,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1648 96),Z5565,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2483 112),Z6414,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3591,Z7385,Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4882,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5748,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6712,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3813,(R (R (R Z7694 u25 25) u89 89) u98 98),Z3813,Z3813⟩⟩,⟨⟨(R u85 Z1127 85),Z5148,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2144,Z5891,Z2144,Z2144⟩,⟨Z3082,(R Z6922 u98 98),Z3082,Z3082⟩,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4189,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1232 96),Z5203,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2205,Z6000,Z2205,Z2205⟩,⟨Z3150,(R Z6992 u98 98),Z3150,Z3150⟩⟩,⟨⟨(R Z350 u69 69),Z4477,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1522 32),Z5389,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),Z6268,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,(R (R Z7217 u74 74) u98 98),Z3385,Z3385⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4689,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1765,Z5643,Z1765,Z1765⟩,⟨(R Z2626 u119 119),(R (R Z6510 u25 25) u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3651,(R (R Z7441 u25 25) u89 89),Z3651,Z3651⟩⟩,⟨⟨Z967,Z4985,Z967,Z967⟩,⟨(R u55 Z1996 55),Z5801,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2984,(R Z6762 u74 74),Z2984,Z2984⟩,⟨Z3864,(R (R Z7722 u25 25) u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4241,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5263,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2240,Z6074,Z2240,Z2240⟩,⟨(R Z3208 u118 118),(R Z7044 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z472,Z4537,Z472,Z472⟩,⟨(R u96 Z1561 96),Z5459,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2409 48),Z6314,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3436,(R Z7262 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z735,Z4727,Z735,Z735⟩,⟨Z1818,Z5696,Z1818,Z1818⟩,⟨Z2674,(R Z6568 u98 98),Z2674,Z2674⟩,⟨Z3704,(R (R (R Z7512 u25 25) u89 89) u98 98),Z3704,Z3704⟩⟩,⟨⟨Z1017,Z5063,Z1017,Z1017⟩,⟨(R u48 Z2041 48),Z5828,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3018,(R (R Z6831 u25 25) u89 89),Z3018,Z3018⟩,⟨Z3973,(R Z7767 u98 98),Z3973,Z3973⟩⟩⟩,⟨⟨⟨Z261,Z4311,Z261,Z261⟩,⟨(R Z1410 u89 89),Z5298,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2279 112),Z6142,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7118 u25 25) u89 89) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z557,Z4597,Z557,Z557⟩,⟨(R u96 Z1605 96),Z5541,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2471 48),Z6372,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3498,(R (R Z7344 u25 25) u89 89),Z3498,Z3498⟩⟩,⟨⟨Z773,Z4843,Z773,Z773⟩,⟨(R Z1868 u98 98),Z5731,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u55 Z2796 55),Z6644,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3765,(R (R Z7586 u25 25) u89 89),Z3765,Z3765⟩⟩,⟨⟨(R u85 Z1070 85),Z5129,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5858,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3047,(R (R Z6890 u25 25) u89 89),Z3047,Z3047⟩,Z4031⟩⟩,⟨⟨⟨Z309,Z4375,Z309,Z309⟩,⟨(R u96 Z1451 96),Z5360,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2336,(R Z6202 u74 74),Z2336,Z2336⟩,⟨Z3326,Z7138,Z3326,Z3326⟩⟩,⟨⟨Z622,Z4643,Z622,Z622⟩,⟨(R u96 Z1652 96),Z5574,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2504 49),Z6426,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3616,Z7402,Z3616,Z3616⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4904,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u54 Z1930 54),Z5765,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2921 113),Z6723,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3820,(R (R Z7698 u25 25) u89 89),Z3820,Z3820⟩⟩,⟨⟨(R u55 Z1167 55),Z5159,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2157,Z5954,Z2157,Z2157⟩,⟨Z3093,(R Z6936 u98 98),Z3093,Z3093⟩,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4205,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1241 96),Z5227,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2217,Z6024,Z2217,Z2217⟩,⟨(R Z3156 u117 117),(R Z6998 u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z365,Z4489,Z365,Z365⟩,⟨(R u32 Z1532 32),Z5395,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2378 112),Z6284,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z678,Z4701,Z678,Z678⟩,⟨(R (R Z1789 u3 3) u51 51),Z5666,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2647,(R (R Z6526 u25 25) u89 89),Z2647,Z2647⟩,⟨Z3660,(R Z7446 u98 98),Z3660,Z3660⟩⟩,⟨⟨(R u67 Z979 67),Z5007,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z2014,Z5811,Z2014,Z2014⟩,⟨Z2990,Z6779,Z2990,Z2990⟩,⟨Z3869,(R Z7738 u98 98),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z187,Z4251,Z187,Z187⟩,⟨Z1360,Z5269,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R Z6102 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3224,(R Z7051 u74 74),Z3224,Z3224⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4549,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1575 32),Z5490,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2430 112),Z6324,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3446,(R Z7282 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z739,Z4757,Z739,Z739⟩,⟨Z1834,Z5704,Z1834,Z1834⟩,⟨Z2678,Z6580,Z2678,Z2678⟩,⟨Z3712,(R (R Z7516 u25 25) u89 89),Z3712,Z3712⟩⟩,⟨⟨Z1025,Z5068,Z1025,Z1025⟩,⟨(R u48 Z2050 48),Z5833,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6837 u25 25) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3985,Z7800,Z3985,Z3985⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4337,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1419 32),Z5306,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),Z6158,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7122 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z573,Z4613,Z573,Z573⟩,⟨(R u32 Z1628 32),Z5555,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2475 112),Z6394,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3506,(R (R Z7350 u25 25) u89 89),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4859,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1875,Z5739,Z1875,Z1875⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6664,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3773,(R Z7595 u98 98),Z3773,Z3773⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5138,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2115,Z5863,Z2115,Z2115⟩,⟨Z3051,Z6894,Z3051,Z3051⟩,Z4041⟩⟩,⟨⟨⟨Z316,Z4397,Z316,Z316⟩,⟨Z1466,Z5368,Z1466,Z1466⟩,⟨Z2341,(R Z6212 u74 74),Z2341,Z2341⟩,⟨Z3333,Z7145,Z3333,Z3333⟩⟩,⟨⟨Z634,Z4661,Z634,Z634⟩,⟨(R u96 Z1656 96),Z5581,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2512 113),Z6442,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,Z7408,Z3620,Z3620⟩⟩,⟨⟨Z922,Z4916,Z922,Z922⟩,⟨Z1954,Z5776,Z1954,Z1954⟩,⟨(R u113 Z2933 113),Z6733,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3830,(R (R Z7704 u25 25) u89 89),Z3830,Z3830⟩⟩,⟨⟨(R u85 Z1185 85),Z5173,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2168,(R Z5962 u74 74),Z2168,Z2168⟩,⟨Z3101,(R Z6961 u98 98),Z3101,Z3101⟩,Z4105⟩⟩⟩,⟨⟨⟨⟨Z158,Z4221,Z158,Z158⟩,⟨Z1307,Z5240,Z1307,Z1307⟩,⟨Z2229,Z6040,Z2229,Z2229⟩,⟨(R u54 Z3166 54),Z7002,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z379,Z4505,Z379,Z379⟩,⟨(R u96 Z1546 96),Z5407,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2389 112),Z6292,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3417,(R (R (R Z7245 u25 25) u74 74) u89 89),Z3417,Z3417⟩⟩,⟨⟨Z694,Z4709,Z694,Z694⟩,⟨(R u67 Z1798 67),Z5674,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6540 u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3666,(R Z7452 u98 98),Z3666,Z3666⟩⟩,⟨⟨Z992,Z5034,Z992,Z992⟩,⟨(R Z2026 u119 119),Z5815,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2995,Z6787,Z2995,Z2995⟩,⟨Z3875,(R Z7745 u98 98),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4275,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1394,Z5280,Z1394,Z1394⟩,⟨(R u48 Z2255 48),Z6114,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3234,Z7068,Z3234,Z3234⟩⟩,⟨⟨Z522,Z4567,Z522,Z522⟩,⟨(R u32 Z1580 32),Z5508,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2434 112),Z6350,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,Z7294,Z3462,Z3462⟩⟩,⟨⟨Z743,Z4776,Z743,Z743⟩,⟨Z1850,Z5713,Z1850,Z1850⟩,⟨(R u54 Z2749 54),Z6598,(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3756,(R Z7524 u98 98),Z3756,Z3756⟩⟩,⟨⟨Z1030,Z5072,Z1030,Z1030⟩,⟨(R u112 Z2065 112),Z5847,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,(R Z6847 u98 98),Z3032,Z3032⟩,Z3997⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4353,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1430 32),Z5312,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2313,Z6168,Z2313,Z2313⟩,⟨Z3318,(R Z7128 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z612 u74 74),Z4625,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1644 96),Z5561,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2479 112),(R (R Z6406 u25 25) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3564,(R Z7356 u98 98),Z3564,Z3564⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4875,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1896 u53 53),Z5744,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u55 (R u54 Z2841 54) 55),Z6702,(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩,⟨Z3799,(R (R (R Z7688 u25 25) u89 89) u98 98),Z3799,Z3799⟩⟩,⟨⟨(R Z1116 u21 21),Z5144,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5870,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3077,(R Z6908 u74 74),Z3077,Z3077⟩,Z4065⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4409,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u85 Z1501 85),Z5375,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2345,Z6242,Z2345,Z2345⟩,⟨Z3351,(R (R (R Z7177 u25 25) u74 74) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R Z644 u9 9),Z4669,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5586,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R (R (R Z6494 u25 25) u89 89) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,(R Z7413 u98 98),Z3637,Z3637⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4927,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1974 u118 118),Z5785,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2959,Z6741,Z2959,Z2959⟩,⟨Z3855,(R (R Z7710 u25 25) u89 89),Z3855,Z3855⟩⟩,⟨⟨(R u32 Z1209 32),Z5185,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2186 u74 74) u98 98),Z5970,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3108,(R (R (R Z6982 u25 25) u89 89) u98 98),Z3108,Z3108⟩,Z4123⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28332 ok28332)
