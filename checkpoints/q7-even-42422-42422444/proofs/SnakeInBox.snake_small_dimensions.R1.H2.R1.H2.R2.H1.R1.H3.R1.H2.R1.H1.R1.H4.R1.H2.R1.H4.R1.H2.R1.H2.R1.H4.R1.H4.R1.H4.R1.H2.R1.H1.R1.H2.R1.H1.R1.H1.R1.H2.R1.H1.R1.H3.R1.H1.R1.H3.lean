import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s22347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144016570873266234) (lf 57349) (lf 57349)) (node (lf 104465417232526) (lf 76968364294156) (lf 104465417232526) (lf 104465417232526)) (node (lf 16376307908) (lf 134148204068890) (lf 16376307908) (lf 16376307908)) (lf 3408159)) (node (node (lf 221195) (lf 6862900447727854010392) (lf 221195) (lf 221195)) (node (lf 12416639145) (lf 78072707760142) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 108856349179942) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 5704687621) (lf 9371864819434403758126) (lf 5704687621) (lf 5704687621)) (node (lf 466977) (lf 909809593067192342) (lf 466977) (lf 466977)) (node (lf 68727597867093) (lf 111057654333490) (lf 68727597867093) (lf 68727597867093)) (lf 878304192119652376)) (node (node (lf 270353) (lf 675614712641273864) (lf 270353) (lf 270353)) (node (lf 8634004080183119200394) (lf 9076861016248450646038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1139548161054703804) (lf 9002956974950468698186) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 810742501865848876))) (node (node (node (lf 106501) (lf 1117005968225271886) (lf 106501) (lf 106501)) (node (lf 11879686289) (lf 1107962482066227212) (lf 11879686289) (lf 11879686289)) (node (lf 16577650839) (lf 135247849373732) (lf 16577650839) (lf 16577650839)) (lf 3244331)) (node (node (lf 95117487743115) (lf 6420178592157042720796) (lf 95117487743115) (lf 95117487743115)) (node (lf 12752224443) (lf 882783596853903374) (lf 12752224443) (lf 12752224443)) (node (lf 909351) (lf 909835981346619430) (lf 909351) (lf 909351)) (lf 3309941)) (node (node (lf 10256777044238889312262) (lf 74773770280968) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 42336097181701) (lf 82470754353174) (lf 42336097181701) (lf 42336097181701)) (node (lf 69827109511223) (lf 129749754937394) (lf 69827109511223) (lf 69827109511223)) (lf 819744752848519196)) (node (node (lf 10846928735012546469894) (lf 882780298319003656) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 130305886822541) (lf 137447141048346) (lf 130305886822541) (lf 130305886822541)) (node (lf 1056893) (lf 115456103743570) (lf 1056893) (lf 1056893)) (lf 837765199141748782))) (node (node (node (lf 2617434119) (lf 1144050655733727352) (lf 2617434119) (lf 2617434119)) (node (lf 4094074917) (lf 882782500161093644) (lf 4094074917) (lf 4094074917)) (node (lf 67626072629275) (lf 1126007667169984548) (lf 67626072629275) (lf 67626072629275)) (lf 3408193)) (node (node (lf 25840603750407) (lf 6862972508620426952734) (lf 25840603750407) (lf 25840603750407)) (node (lf 12685107381) (lf 1098956382189010958) (lf 12685107381) (lf 12685107381)) (node (lf 62129722466349) (lf 115456103563302) (lf 62129722466349) (lf 62129722466349)) (lf 3408255)) (node (node (lf 10268885128) (lf 1107967980363235350) (lf 10268885128) (lf 10268885128)) (node (lf 47834058006599) (lf 909809593067388950) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905775554745) (lf 9076743947946906239044) (lf 136905775554745) (lf 136905775554745)) (lf 819744752982736926)) (node (node (lf 3959808045) (lf 882780298319118344) (lf 3959808045) (lf 3959808045)) (node (lf 5436448841) (lf 6979731482) (lf 5436448841) (lf 5436448841)) (node (lf 3178761) (lf 1126029657402884204) (lf 3178761) (lf 3178761)) (lf 918841538447507508))) (node (node (node (lf 92919001391241) (lf 6198808653873847435288) (lf 92919001391241) (lf 92919001391241)) (node (lf 135252682408119) (lf 675618012786769934) (lf 135252682408119) (lf 135252682408119)) (node (lf 2089179) (lf 115456103563300) (lf 2089179) (lf 2089179)) (lf 3260747)) (node (node (lf 82209907429036952849055752) (lf 9371720700947792756776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309023) (lf 8707809036785230168078) (lf 4228309023) (lf 4228309023)) (node (lf 69826438094895) (lf 1108019656671526950) (lf 69826438094895) (lf 69826438094895)) (lf 927831143100301328)) (node (node (lf 6241361947) (lf 7382286369) (lf 6241361947) (lf 6241361947)) (node (lf 57729259986953) (lf 909809595080851478) (lf 57729259986953) (lf 57729259986953)) (node (lf 140204578660539) (lf 945864780378947654) (lf 140204578660539) (lf 140204578660539)) (lf 878300894658461736)) (node (node (lf 129754989985965) (lf 1062924286098735112) (lf 129754989985965) (lf 129754989985965)) (node (lf 8929188018558074372242) (lf 1107994367903711258) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3293461) (lf 981884785264377910)))) (node (node (node (node (lf 1204357) (lf 1117002669690388552) (lf 1204357) (lf 1204357)) (node (lf 7583703087) (lf 76972793479180) (lf 7583703087) (lf 7583703087)) (node (lf 65426781003799) (lf 135247849963546) (lf 65426781003799) (lf 65426781003799)) (lf 3522847)) (node (node (lf 13624254603) (lf 7600842268271616311320) (lf 13624254603) (lf 13624254603)) (node (lf 12416622745) (lf 78067876003854) (lf 12416622745) (lf 12416622745)) (node (lf 1990819) (lf 129749620244518) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 1243039680132513796) (lf 7822257255745224917044) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 1564857) (lf 82470754271254) (lf 1564857) (lf 1564857)) (node (lf 1675405039931916340) (lf 1107996566926999602) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 954852741401444376)) (node (node (lf 1315079681447624741) (lf 7231799291609604079624) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 44535388921925) (lf 9076897045045469675542) (lf 44535388921925) (lf 44535388921925)) (node (lf 2089087) (lf 1098989367538286666) (lf 2089087) (lf 2089087)) (lf 918828892922937388))) (node (node (node (lf 565253) (lf 981901277938794580) (lf 565253) (lf 565253)) (node (lf 16174686353) (lf 76972793577484) (lf 16174686353) (lf 16174686353)) (node (lf 5973401673) (lf 111055640870948) (lf 5973401673) (lf 5973401673)) (lf 3506477)) (node (node (lf 112711552868493) (lf 7895918118056491204636) (lf 112711552868493) (lf 112711552868493)) (node (lf 16778772667) (lf 78072305205262) (lf 16778772667) (lf 16778772667)) (node (lf 8121032777) (lf 108859033698342) (lf 8121032777) (lf 8121032777)) (lf 3187075)) (node (node (lf 118208171548823) (lf 76972793536524) (lf 118208171548823) (lf 118208171548823)) (node (lf 1459208065542299652) (lf 882787994900414486) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 7986667575) (lf 135247849963570) (lf 7986667575) (lf 7986667575)) (lf 927831143905607708)) (node (node (lf 57727112241189) (lf 1098953083654012936) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556295) (lf 111055640772634) (lf 61028197556295) (lf 61028197556295)) (node (lf 3195139) (lf 1062964968163213394) (lf 3195139) (lf 3195139)) (lf 927837191689322542))) (node (node (node (lf 1122313) (lf 6346364587667236257808) (lf 1122313) (lf 1122313)) (node (lf 16376070325) (lf 945832894541742092) (lf 16376070325) (lf 16376070325)) (node (lf 16846119115) (lf 1062958370958917668) (lf 16846119115) (lf 16846119115)) (lf 3522881)) (node (node (lf 81605370723245044522893318) (lf 9297942726354516951070) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12685058221) (lf 882783599270068238) (lf 12685058221) (lf 12685058221)) (node (lf 139104396091627) (lf 129749620686886) (lf 139104396091627) (lf 139104396091627)) (lf 3539327)) (node (node (lf 32437673631771) (lf 111055640731674) (lf 32437673631771) (lf 32437673631771)) (node (lf 4899528711) (lf 82470754467862) (lf 4899528711) (lf 4899528711)) (node (lf 16712122552) (lf 1098986069003403332) (lf 16712122552) (lf 16712122552)) (lf 918823944785068062)) (node (node (lf 163830319906826) (lf 74773770420232) (lf 163830319906826) (lf 163830319906826)) (node (lf 7583965201) (lf 135247849472026) (lf 7583965201) (lf 7583965201)) (lf 3260685) (lf 963869287243235380))) (node (node (node (lf 756688309946753156) (lf 6862891440528599253016) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 135252682399894) (lf 7748308128972945932302) (lf 135252682399894) (lf 135252682399894)) (node (lf 1761439) (lf 129749620686884) (lf 1761439) (lf 1761439)) (lf 3490125)) (node (node (lf 79724123619464) (lf 9371765736944066543656) (lf 79724123619464) (lf 79724123619464)) (node (lf 8523341855) (lf 1062927584633618446) (lf 8523341855) (lf 8523341855)) (node (lf 111225898279995991730552880) (lf 945863679390810162) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 1144003925214478352)) (node (node (lf 12617752716) (lf 909835981346619425) (lf 12617752716) (lf 12617752716)) (node (lf 13490503876) (lf 9076707893861119770646) (lf 13490503876) (lf 13490503876)) (node (lf 9372081034554964132026) (lf 9224317901636362715206) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 918826693899681832)) (node (node (lf 3288719399) (lf 1125974681821446152) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369477) (lf 111058056986650) (lf 48933972369477) (lf 48933972369477)) (lf 3375385) (lf 1135007172595253302)))) (node (node (node (node (lf 1335435) (lf 963882481382768716) (lf 1335435) (lf 1335435)) (node (lf 3288670225) (lf 1125976880844062732) (lf 3288670225) (lf 3288670225)) (node (lf 12618104419557713690646) (lf 3355754532) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3309861)) (node (node (lf 24740957921293) (lf 8855247886883911794712) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622809) (lf 945833992576598030) (lf 16711622809) (lf 16711622809)) (node (lf 16443547845) (lf 137447141163046) (lf 16443547845) (lf 16443547845)) (lf 3375473)) (node (node (lf 47830836387863) (lf 8855392017465150701620) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515697) (lf 82465922514966) (lf 1515697) (lf 1515697)) (node (lf 139104933028053) (lf 115456103563314) (lf 139104933028053) (lf 139104933028053)) (lf 1134996726496591896)) (node (node (lf 30239724216359) (lf 9076473698983914684424) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625469003) (lf 108856349065242) (lf 59929625469003) (lf 59929625469003)) (node (lf 14093889002893577470014) (lf 9076861044835752968266) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 954870334929666092))) (node (node (node (lf 13221601413) (lf 1117010366271782998) (lf 13221601413) (lf 13221601413)) (node (lf 168229171789875) (lf 1107962482066243596) (lf 168229171789875) (lf 168229171789875)) (node (lf 8120901717) (lf 135247849472036) (lf 8120901717) (lf 8120901717)) (lf 3277107)) (node (node (lf 7527046280383705464964) (lf 9371729701549977747484) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094124061) (lf 1107963581577871374) (lf 4094124061) (lf 4094124061)) (node (lf 62129453998121) (lf 111057654333478) (lf 62129453998121) (lf 62129453998121)) (lf 3342715)) (node (node (lf 118209782210711) (lf 78073982926862) (lf 118209782210711) (lf 118209782210711)) (node (lf 125907840344261) (lf 82470351716374) (lf 125907840344261) (lf 125907840344261)) (node (lf 140204310192311) (lf 891820485338775620) (lf 140204310192311) (lf 140204310192311)) (lf 1134996726765027356)) (node (node (lf 57727649128457) (lf 882780298319020040) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 7382286362) (lf 13893198023) (lf 13893198023)) (node (lf 3293443) (lf 9224471030620763357266) (lf 3293443) (lf 3293443)) (lf 1080959579020197934))) (node (node (node (lf 40133852274697) (lf 9371648630159615164432) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239992635415) (lf 1098955282677825548) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369947) (lf 945866977925742628) (lf 8389369947) (lf 8389369947)) (lf 3260741)) (node (node (lf 113811198713999) (lf 7822230222052832739358) (lf 113811198713999) (lf 113811198713999)) (node (lf 16980091053) (lf 7748524301755060109326) (lf 16980091053) (lf 16980091053)) (node (lf 139104127393965) (lf 137447141605414) (lf 139104127393965) (lf 139104127393965)) (lf 756694357259911184)) (node (node (lf 50031738740763) (lf 8657453092) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027664488512367419398) (lf 7748515298953851863062) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 69827377979451) (lf 1107993268392411204) (lf 69827377979451) (lf 69827377979451)) (lf 981874339568369694)) (node (node (lf 3288703013) (lf 1107960283043086344) (lf 3288703013) (lf 3288703013)) (node (lf 185823237144659) (lf 107759119400986) (lf 185823237144659) (lf 185823237144659)) (lf 3244303) (lf 1135006073083625524))) (node (node (node (lf 1138699) (lf 7895909108658213191704) (lf 1138699) (lf 1138699)) (node (lf 3825655833) (lf 9076473702282449567758) (lf 3825655833) (lf 3825655833)) (node (lf 1144034166482518174) (lf 137447141605412) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3293523)) (node (node (lf 14161207443) (lf 9371765739143089799212) (lf 14161207443) (lf 14161207443)) (node (lf 17114325179) (lf 1125977980356329486) (lf 17114325179) (lf 17114325179)) (node (lf 16175169712) (lf 909835981346619442) (lf 16175169712) (lf 16175169712)) (lf 756694357796782104)) (node (node (lf 10551816850933027127318) (lf 630578721601978376) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1663051) (lf 9076743922658138800150) (lf 1663051) (lf 1663051)) (node (lf 114852675792889672658419772) (lf 1126008766681907270) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 954870334661230632)) (node (node (lf 7449468967) (lf 639588120282644492) (lf 7449468967) (lf 7449468967)) (node (lf 7852433491) (lf 115455700910106) (lf 7852433491) (lf 7852433491)) (lf 3522841) (lf 927843788759089210)))) (node (node (node (node (lf 1089541) (lf 954876381639639118) (lf 1089541) (lf 1089541)) (node (lf 11879702697) (lf 909804095509135372) (lf 11879702697) (lf 11879702697)) (node (lf 135804116164807) (lf 6979633188) (lf 135804116164807) (lf 135804116164807)) (lf 3506473)) (node (node (lf 80999653353768227677749252) (lf 8855392002071987912728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8254873651) (lf 1098956382188896270) (lf 8254873651) (lf 8254873651)) (node (lf 860231) (lf 107759522054182) (lf 860231) (lf 860231)) (lf 3506545)) (node (node (lf 47832447049751) (lf 9371864826031473524794) (lf 47832447049751) (lf 47832447049751)) (node (lf 1663171) (lf 909809593067274262) (lf 1663171) (lf 1663171)) (node (lf 9298276040563618513076) (lf 129749620686898) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 756694358065217564)) (node (node (lf 2751782919) (lf 891787497707880456) (lf 2751782919) (lf 2751782919)) (node (lf 100344827939109294114897932) (lf 129749620129818) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114816703) (lf 9076897073632771997770) (lf 17114816703) (lf 17114816703)) (lf 1135001675037114412))) (node (node (node (lf 4764803079) (lf 1144034163059310682) (lf 4764803079) (lf 4764803079)) (node (lf 33538661834789) (lf 1125976880844259340) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 945863679390810148) (lf 1794139) (lf 1794139)) (lf 3424567)) (node (node (lf 1171471) (lf 6862945487022662680606) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 909805195020877838) (lf 8389107765) (lf 8389107765)) (node (lf 16846250187) (lf 1107996566926999590) (lf 16846250187) (lf 16846250187)) (lf 3473789)) (node (node (lf 963870386419851410) (lf 78073983516686) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8412634141899923931268) (lf 1107967979624382486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144050111280234678) (lf 9076707919149887209540) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 878296495940796446)) (node (node (lf 101166882300040) (lf 74774172975112) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436465229) (lf 107756703334426) (lf 5436465229) (lf 5436465229)) (node (lf 3449251) (lf 1126029657402867816) (lf 3449251) (lf 3449251)) (lf 819754099167117364))) (node (node (node (lf 79791760605869319544422404) (lf 6641539514444890226704) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 93696104730989123407855638) (lf 1107962482066833420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 1107996566926999588) (lf 6241755165) (lf 6241755165)) (lf 3490121)) (node (node (lf 927837191354310794) (lf 7379535385880762466334) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228341807) (lf 909805197034340366) (lf 4228341807) (lf 4228341807)) (node (lf 9298226494919463764140) (lf 1126029657402867750) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 819744752043212816)) (node (node (lf 10404369013426501148682) (lf 3355754529) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 117661570228418) (lf 891795196571336726) (lf 117661570228418) (lf 117661570228418)) (node (lf 1702429936633724986) (lf 8707773038774536716358) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 1144003926154002462)) (node (node (lf 7315234829) (lf 9076680864566774104072) (lf 7315234829) (lf 7315234829)) (node (lf 133605361377491) (lf 909835981346619418) (lf 133605361377491) (lf 133605361377491)) (lf 3457297) (lf 918834390481076278))) (node (node (node (lf 5033271307) (lf 9371648634557661675544) (lf 5033271307) (lf 5033271307)) (node (lf 8120639541) (lf 891790796242763790) (lf 8120639541) (lf 8120639541)) (node (lf 1925349) (lf 135247849963556) (lf 1925349) (lf 1925349)) (lf 3490135)) (node (node (lf 5704687641) (lf 8855401020266358947884) (lf 5704687641) (lf 5704687641)) (node (lf 12819226783) (lf 82465922433046) (lf 12819226783) (lf 12819226783)) (node (lf 16846348531) (lf 1098987168514752562) (lf 16846348531) (lf 16846348531)) (lf 878297595049787416)) (node (node (lf 104464276177038) (lf 639585916427550728) (lf 104464276177038) (lf 104464276177038)) (node (lf 1486237360156401674) (lf 1098960780235964438) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 139105067245805) (lf 1126008766681956422) (lf 139105067245805) (lf 139105067245805)) (lf 1116985077504344104)) (node (node (lf 104465417232526) (lf 675616916899020812) (lf 104465417232526) (lf 104465417232526)) (node (lf 134154714497220) (lf 1108000964973576218) (lf 134154714497220) (lf 134154714497220)) (lf 3326235) (lf 981891933633462330))))) (node (node (node (node (node (lf 90117) (lf 954873083104755784) (lf 90117) (lf 90117)) (node (lf 12752117902) (lf 76969169600524) (lf 12752117902) (lf 12752117902)) (node (lf 1761367) (lf 137447141605402) (lf 1761367) (lf 1761367)) (lf 3440927)) (node (node (lf 5033385995) (lf 7600770210677578252312) (lf 5033385995) (lf 5033385995)) (node (lf 12416639129) (lf 1098956382188814350) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 111055640870950) (lf 1925315) (lf 1925315)) (lf 3408225)) (node (node (lf 1243022086335823876) (lf 9371900848231422787630) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 401441) (lf 945838390623027222) (lf 401441) (lf 401441)) (node (lf 68727597867061) (lf 1062960569982206002) (lf 68727597867061) (lf 68727597867061)) (lf 900809545872900120)) (node (node (lf 29140078370853) (lf 675614713312362504) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058123378647646346) (lf 1098960780236013590) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139105000128700) (lf 9076743951245441122378) (lf 139105000128700) (lf 139105000128700)) (lf 819749701120606252))) (node (node (node (lf 2483134469) (lf 1135020366734786638) (lf 2483134469) (lf 2483134469)) (node (lf 16174686381) (lf 76969169698828) (lf 16174686381) (lf 16174686381)) (node (lf 135804116066455) (lf 137447141064740) (lf 135804116066455) (lf 135804116066455)) (lf 3260715)) (node (node (lf 112709673787531) (lf 6641539521041959993372) (lf 112709673787531) (lf 112709673787531)) (node (lf 137451705696443) (lf 891790796242862094) (lf 137451705696443) (lf 137451705696443)) (node (lf 974919) (lf 945864778902454310) (lf 974919) (lf 974919)) (lf 3252619)) (node (node (lf 10256777044239291965446) (lf 639588115115261964) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 46734143692805) (lf 1098960780235407382) (lf 46734143692805) (lf 46734143692805)) (node (lf 8121147447) (lf 1099008059235991602) (lf 8121147447) (lf 8121147447)) (lf 837759151358033948)) (node (node (lf 1384489) (lf 891787497707962376) (lf 1384489) (lf 1384489)) (node (lf 129756131049668) (lf 3355754522) (lf 129756131049668) (lf 129756131049668)) (node (lf 1056889) (lf 1098993765584797778) (lf 1056889) (lf 1056889)) (lf 900815593925050414))) (node (node (node (lf 4764917767) (lf 1144052854756982908) (lf 4764917767) (lf 4764917767)) (node (lf 7852171301) (lf 9002893890470824935436) (lf 7852171301) (lf 7852171301)) (node (lf 12765696388745191309338) (lf 909835981346619428) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3440961)) (node (node (lf 43432789794823) (lf 7379481342685233922078) (lf 43432789794823) (lf 43432789794823)) (node (lf 12685107373) (lf 1107963581577969678) (lf 12685107373) (lf 12685107373)) (node (lf 68726792233005) (lf 1098993765584617510) (lf 68726792233005) (lf 68726792233005)) (lf 3441023)) (node (node (lf 12349284502) (lf 2416189466) (lf 12349284502) (lf 12349284502)) (node (lf 5302198343) (lf 945838390623223830) (lf 5302198343) (lf 5302198343)) (node (lf 16712122612) (lf 9224317900536851087428) (lf 16712122612) (lf 16712122612)) (lf 837759151492251678)) (node (node (lf 3154485259) (lf 891787497708077064) (lf 3154485259) (lf 3154485259)) (node (lf 7583965261) (lf 129749620244506) (lf 7583965261) (lf 7583965261)) (node (lf 3326217) (lf 1126034055449444462) (lf 3326217) (lf 3326217)) (lf 927840490224205876))) (node (node (node (lf 110511187435657) (lf 6346382606463792283672) (lf 110511187435657) (lf 110511187435657)) (node (lf 1107989974287310998) (lf 7231799294908138962958) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1794207) (lf 1098993765584617508) (lf 1794207) (lf 1794207)) (lf 3293515)) (node (node (lf 79724190736521) (lf 6715398561528040243240) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341879) (lf 945833994456023054) (lf 8523341879) (lf 8523341879)) (node (lf 62129856946281) (lf 1126035154961088550) (lf 62129856946281) (lf 62129856946281)) (lf 954852740864573456)) (node (node (lf 85837127663781805736280076) (lf 108856349179937) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 8707773012386257649686) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372081034555501134042) (lf 8707809067571555745862) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 819747502097350696)) (node (node (lf 129754184654988) (lf 74774173515784) (lf 129754184654988) (lf 129754184654988)) (node (lf 8929206032956583854226) (lf 1126008766681628698) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3326229) (lf 981891933365026870)))) (node (node (node (node (lf 1335429) (lf 1135017068199903304) (lf 1335429) (lf 1335429)) (node (lf 3288703017) (lf 1062926485121351692) (lf 3288703017) (lf 3288703017)) (node (lf 65426780905495) (lf 137447141654554) (lf 65426780905495) (lf 65426780905495)) (lf 3178789)) (node (node (lf 13624270987) (lf 6715425574329711493144) (lf 13624270987) (lf 13624270987)) (node (lf 16711622837) (lf 78068681310222) (lf 16711622837) (lf 16711622837)) (node (lf 1089999767986520226) (lf 7382384678) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3539297)) (node (node (lf 1237015) (lf 8043618184630142189620) (lf 1237015) (lf 1237015)) (node (lf 1564849) (lf 1098960780235325462) (lf 1564849) (lf 1564849)) (node (lf 1675407238955171892) (lf 1126010965704917042) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 963859940656201752)) (node (node (lf 1315075283132653572) (lf 7305586267904576503816) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 51132458688581) (lf 9224480004834669281302) (lf 51132458688581) (lf 51132458688581)) (node (lf 69827243729007) (lf 1107996566927245386) (lf 69827243729007) (lf 69827243729007)) (lf 918841537910636588))) (node (node (node (lf 4630814725) (lf 1144030864524427348) (lf 4630814725) (lf 4630814725)) (node (lf 32439284441139) (lf 1062926485121449996) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901719) (lf 6979731492) (lf 8120901719) (lf 8120901719)) (lf 3457327)) (node (node (lf 112711552966797) (lf 8855148809891132719132) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548349) (lf 1062927584633077774) (lf 1548349) (lf 1548349)) (node (lf 7047028777) (lf 1098987168514752550) (lf 7047028777) (lf 7047028777)) (lf 3219847)) (node (node (lf 118209782161559) (lf 1062926485121409036) (lf 118209782161559) (lf 118209782161559)) (node (lf 1459212463588810756) (lf 891795194289373206) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 140204444672215) (lf 137447141654578) (lf 140204444672215) (lf 140204444672215)) (lf 954852741669879836)) (node (node (lf 57727112241161) (lf 1107960283042971656) (lf 57727112241161) (lf 57727112241161)) (node (lf 43435743043599) (lf 115454224154650) (lf 43435743043599) (lf 43435743043599)) (node (lf 3227907) (lf 9224435001823744327762) (lf 3227907) (lf 3227907)) (lf 954858789453594670))) (node (node (node (lf 22541666164743) (lf 6420151563962208682000) (lf 22541666164743) (lf 22541666164743)) (node (lf 16376103093) (lf 945832894944395276) (lf 16376103093) (lf 16376103093)) (node (lf 138003407855819) (lf 108859033698340) (lf 138003407855819) (lf 138003407855819)) (lf 3547567)) (node (node (lf 87420906365067) (lf 6715425577628246376478) (lf 87420906365067) (lf 87420906365067)) (node (lf 12685058205) (lf 882783599672721422) (lf 12685058205) (lf 12685058205)) (node (lf 139104396091621) (lf 7382827046) (lf 139104396091621) (lf 139104396091621)) (lf 734170311808974864)) (node (node (lf 50029859676187) (lf 2550431777) (lf 50029859676187) (lf 50029859676187)) (node (lf 5839118407) (lf 1098960780235522070) (lf 5839118407) (lf 5839118407)) (node (lf 16712106168) (lf 1126007667170279492) (lf 16712106168) (lf 16712106168)) (lf 927831144039825438)) (node (node (lf 163831125213194) (lf 1062924286098292744) (lf 163831125213194) (lf 163831125213194)) (node (lf 1728595) (lf 137447141163034) (lf 1728595) (lf 1728595)) (lf 3293453) (lf 981883685752750132))) (node (node (node (lf 900803498022609028) (lf 7379400274593406222360) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1515577) (lf 8707538820807587446798) (lf 1515577) (lf 1515577)) (node (lf 2089167) (lf 7382827044) (lf 2089167) (lf 2089167)) (lf 3162451)) (node (node (lf 96766755192972) (lf 9371783751342576058408) (lf 96766755192972) (lf 96766755192972)) (node (lf 12819325111) (lf 78072708399118) (lf 12819325111) (lf 12819325111)) (node (lf 111225898279994892218925104) (lf 107759119401010) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 734172511369134104)) (node (node (lf 12617752716) (lf 137447141654561) (lf 12617752716) (lf 12617752716)) (node (lf 110514207752328) (lf 9224281846451064619030) (lf 110514207752328) (lf 110514207752328)) (node (lf 9298289549712696230074) (lf 1062958370959196230) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 918841537642201128)) (node (node (lf 3288719375) (lf 639588115316588556) (lf 3288719375) (lf 3288719375)) (node (lf 51132995625029) (lf 1098989367538040858) (lf 51132995625029) (lf 51132995625029)) (lf 3408153) (lf 1144014371850010678)))) (node (node (node (node (lf 1335443) (lf 1080976071694614604) (lf 1335443) (lf 1335443)) (node (lf 7583703081) (lf 76968364376076) (lf 7583703081) (lf 7583703081)) (node (lf 14430134471) (lf 107756703236132) (lf 14430134471) (lf 14430134471)) (lf 3326245)) (node (node (lf 42333143965709) (lf 9297969744653746339864) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 78072305188878) (lf 1531963) (lf 1531963)) (node (lf 134156258156740) (lf 909834881834975270) (lf 134156258156740) (lf 134156258156740)) (lf 3441009)) (node (node (lf 47832447000599) (lf 9371927873127721943092) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222612656) (lf 82466727821334) (lf 104466222612656) (lf 104466222612656)) (node (lf 139104933028021) (lf 1098993765584617522) (lf 139104933028021) (lf 139104933028021)) (lf 1144003925751349272)) (node (node (lf 25841275035655) (lf 9224047651573859532808) (lf 25841275035655) (lf 25841275035655)) (node (lf 59928551710733) (lf 111055640756250) (lf 59928551710733) (lf 59928551710733)) (node (lf 14093889002893577404478) (lf 1098989367538335818) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 963864889196724268))) (node (node (node (lf 1006706695) (lf 1135024764781297750) (lf 1006706695) (lf 1006706695)) (node (lf 168229171806259) (lf 891789696731332620) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973385241) (lf 137447141163044) (lf 5973385241) (lf 5973385241)) (lf 3309875)) (node (node (lf 7527046286980976582794) (lf 6862999529118679597084) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8389107771) (lf 1125977980355788814) (lf 8389107771) (lf 8389107771)) (node (lf 66527500509225) (lf 1062960569982205990) (lf 66527500509225) (lf 66527500509225)) (lf 3375485)) (node (node (lf 819742003801809042) (lf 891790796242821134) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 125908377215173) (lf 1062931982679588886) (lf 125908377215173) (lf 125908377215173)) (node (lf 1144050661371822294) (lf 7748542345840383574084) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 1144003926019784732)) (node (node (lf 89462576903014139050622984) (lf 891787497707978760) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 113813078204559) (lf 134148203528218) (lf 113813078204559) (lf 113813078204559)) (node (lf 3318163) (lf 9224480037820018114642) (lf 3318163) (lf 3318163)) (lf 1116988376039227438))) (node (node (node (lf 40134926016521) (lf 6198817656675055681552) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633258023) (lf 1062926485256241164) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820749) (lf 111057654333476) (lf 6241820749) (lf 6241820749)) (lf 3293509)) (node (node (lf 783713206245908618) (lf 7896017198347805163550) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091037) (lf 891790798927478798) (lf 16980091037) (lf 16980091037)) (node (lf 9298240007368016167116) (lf 129749754937382) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 774708755769425936)) (node (node (lf 10404224882845128286218) (lf 108856349065249) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 963883583378350274) (lf 882787997316579350) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 68727731871803) (lf 1126007667170328644) (lf 68727731871803) (lf 68727731871803)) (lf 1080953531370700830)) (node (node (lf 7315267629) (lf 7305793433487435923464) (lf 7315267629) (lf 7315267629)) (node (lf 185823505580115) (lf 107759522054170) (lf 185823505580115) (lf 185823505580115)) (lf 3260687) (lf 1144013272338382900))) (node (node (node (lf 1006739467) (lf 8043483061248158040088) (lf 1006739467) (lf 1006739467)) (node (lf 8120639543) (lf 78067741704206) (lf 8120639543) (lf 8120639543)) (node (lf 729121) (lf 129749754937380) (lf 729121) (lf 729121)) (lf 3342675)) (node (node (lf 14094090387) (lf 8043618180232095678508) (lf 14094090387) (lf 14094090387)) (node (lf 12819292335) (lf 1062927584767868942) (lf 12819292335) (lf 12819292335)) (node (lf 16577896691) (lf 945864778902454322) (lf 16577896691) (lf 16577896691)) (lf 774708756306296856)) (node (node (lf 10551816850933027127310) (lf 5534662808028219293704) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 50033081294923) (lf 9224317875248083648534) (lf 50033081294923) (lf 50033081294923)) (node (lf 114852675792889672658288700) (lf 1062958371093446726) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963862690173468712)) (node (node (lf 7449468943) (lf 675616911664529420) (lf 7449468943) (lf 7449468943)) (node (lf 7852466261) (lf 1062964968028782618) (lf 7852466261) (lf 7852466261)) (lf 3244315) (lf 954865386523361338)))) (node (node (node (node (lf 73733) (lf 963883580894396494) (lf 73733) (lf 73733)) (node (lf 11879702673) (lf 76972793561100) (lf 11879702673) (lf 11879702673)) (node (lf 118211661586583) (lf 129749620146212) (lf 118211661586583) (lf 118211661586583)) (lf 3522857)) (node (node (lf 81000834017446539126980612) (lf 9372026936926361485336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 67623924949019) (lf 1107963581577854990) (lf 67623924949019) (lf 67623924949019)) (node (lf 860199) (lf 1098986069003108390) (lf 860199) (lf 860199)) (lf 3539313)) (node (node (lf 47832446984199) (lf 8043735281518988918842) (lf 47832446984199) (lf 47832446984199)) (node (lf 1728707) (lf 945838390623109142) (lf 1728707) (lf 1728707)) (node (lf 9298262528114529304756) (lf 7382827058) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 774708756574732316)) (node (node (lf 30239724199943) (lf 74773770223624) (lf 30239724199943) (lf 30239724199943)) (node (lf 130305886871749) (lf 7382269978) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114783935) (lf 9224471026222716846154) (lf 17114783935) (lf 17114783935)) (lf 1144008874291871788))) (node (node (node (lf 1543626759) (lf 1117024659922944112) (lf 1543626759) (lf 1543626759)) (node (lf 3557187621) (lf 7453367388276404027404) (lf 3557187621) (lf 3557187621)) (node (lf 67626072694859) (lf 107759119400996) (lf 67626072694859) (lf 67626072694859)) (lf 3391803)) (node (node (lf 25840603766799) (lf 6420241643651337650206) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094009373) (lf 78072305303566) (lf 4094009373) (lf 4094009373)) (node (lf 1941613) (lf 1126010965704917030) (lf 1941613) (lf 1941613)) (lf 3539325)) (node (node (lf 1253401) (lf 82465788272662) (lf 1253401) (lf 1253401)) (node (lf 8412670170696942895236) (lf 1125982378402299926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2039929) (lf 9224281871739832057924) (lf 2039929) (lf 2039929)) (lf 783715955963707422)) (node (node (lf 12349472937) (lf 1098953083654029320) (lf 12349472937) (lf 12349472937)) (node (lf 5436465225) (lf 108856349179930) (lf 5436465225) (lf 5436465225)) (node (lf 3482023) (lf 134148204118120) (lf 3482023) (lf 3482023)) (lf 837768497676632116))) (node (node (node (lf 84122371432581) (lf 6862900443329807499280) (lf 84122371432581) (lf 84122371432581)) (node (lf 93696104730989123407757334) (lf 675618011176157198) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 1126010965704917028) (lf 8389369885) (lf 8389369885)) (lf 3539273)) (node (node (lf 82208726765350394861289480) (lf 7527109338470707314718) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228341791) (lf 909805197436993550) (lf 4228341791) (lf 4228341791)) (node (lf 69826572574799) (lf 134148204118054) (lf 69826572574799) (lf 69826572574799)) (lf 837759150552727568)) (node (node (lf 1286173) (lf 108856349081633) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 891795196973989910) (lf 1646665) (lf 1646665)) (node (lf 140204713140443) (lf 9002920943954426413126) (lf 140204713140443) (lf 140204713140443)) (lf 774711505823563816)) (node (node (lf 59926403915789) (lf 891787499989942280) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953375891) (lf 945864778902454298) (lf 120410953375891) (lf 120410953375891)) (lf 3490065) (lf 927841589735833654))) (node (node (node (lf 1812062219) (lf 6346391613663047041048) (lf 1812062219) (lf 1812062219)) (node (lf 3825541145) (lf 909805195020681230) (lf 3825541145) (lf 3825541145)) (node (lf 1990885) (lf 137447141654564) (lf 1990885) (lf 1990885)) (lf 3359067)) (node (node (lf 3557007365) (lf 9371756733043346669614) (lf 3557007365) (lf 3557007365)) (node (lf 17114325167) (lf 82466727739414) (lf 17114325167) (lf 17114325167)) (node (lf 16577880275) (lf 1107994367903711282) (lf 16577880275) (lf 16577880275)) (lf 810737553325326360)) (node (node (lf 270367) (lf 639585917232857096) (lf 270367) (lf 270367)) (node (lf 1486237360290619402) (lf 1107967979624923158) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139105067245757) (lf 945866979402203210) (lf 139105067245757) (lf 139105067245757)) (lf 1134999476013858856)) (node (node (lf 12752126127) (lf 8707538819708075819020) (lf 12752126127) (lf 12752126127)) (node (lf 14295908548) (lf 1126015363751493658) (lf 14295908548) (lf 14295908548)) (lf 3375389) (lf 1080966176089964602))))) (node (node (node (node (node (lf 141837671120900) (lf 963880282359513160) (lf 141837671120900) (lf 141837671120900)) (node (lf 1450033) (lf 882782497342177292) (lf 1450033) (lf 1450033)) (node (lf 65426781003847) (lf 129749754937370) (lf 65426781003847) (lf 65426781003847)) (lf 3473695)) (node (node (lf 614411) (lf 8855148807692109463576) (lf 614411) (lf 614411)) (node (lf 16711622839) (lf 1107963581577773070) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 115454224252966) (lf 1925283) (lf 1925283)) (lf 3440993)) (node (node (lf 1243039678521868292) (lf 7896026217641687826484) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 96718788214909369626001440) (lf 82470351618070) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528305913909) (lf 111058056986674) (lf 66528305913909) (lf 66528305913909)) (lf 918823944382414872)) (node (node (lf 29139809902597) (lf 675614713446580232) (lf 29139809902597) (lf 29139809902597)) (node (lf 8634058124478159274122) (lf 1107967979624972310) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139105000063164) (lf 1062960569982451786) (lf 139105000063164) (lf 139105000063164)) (lf 837764099630121004))) (node (node (node (lf 4630618117) (lf 1144027565989544014) (lf 4630618117) (lf 4630618117)) (node (lf 11879653521) (lf 891789696731234316) (lf 11879653521) (lf 11879653521)) (node (lf 1108003719927611542) (lf 107756703334436) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309867)) (node (node (lf 95118293082253) (lf 7379409283991684235292) (lf 95118293082253) (lf 95118293082253)) (node (lf 137451705696443) (lf 909805195020779534) (lf 137451705696443) (lf 137451705696443)) (node (lf 974887) (lf 108858631045158) (lf 974887) (lf 974887)) (lf 3424633)) (node (node (lf 100615582834835) (lf 76968230133772) (lf 100615582834835) (lf 100615582834835)) (node (lf 1459212463857270853) (lf 1107967979624366102) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 66528440148023) (lf 1126029657402867762) (lf 66528440148023) (lf 66528440148023)) (lf 900809546141335580)) (node (node (lf 26940786663461) (lf 74773770305544) (lf 26940786663461) (lf 26940786663461)) (node (lf 129756131049612) (lf 107756703236122) (lf 129756131049612) (lf 129756131049612)) (node (lf 1056881) (lf 1108000964973756498) (lf 1056881) (lf 1056881)) (lf 900827139535339566))) (node (node (node (lf 4765048839) (lf 5756068777307456864272) (lf 4765048839) (lf 4765048839)) (node (lf 12617973941) (lf 891789699013197836) (lf 12617973941) (lf 12617973941)) (node (lf 14698569931) (lf 945864778902454308) (lf 14698569931) (lf 14698569931)) (lf 3473729)) (node (node (lf 43433863667727) (lf 7527055295275178770462) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107357) (lf 7453367389375915655182) (lf 12685107357) (lf 12685107357)) (node (lf 1639378441600868396) (lf 1108000964973576230) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3473791)) (node (node (lf 101165338640520) (lf 8657354778) (lf 101165338640520) (lf 101165338640520)) (node (lf 43435608825863) (lf 82470351814678) (lf 43435608825863) (lf 43435608825863)) (node (lf 136905708437688) (lf 1062957271447568452) (lf 136905708437688) (lf 136905708437688)) (lf 878304192522305566)) (node (node (lf 3959791627) (lf 909801896485994504) (lf 3959791627) (lf 3959791627)) (node (lf 5436448785) (lf 7382384666) (lf 5436448785) (lf 5436448785)) (node (lf 3178765) (lf 1126035154961088622) (lf 3178765) (lf 3178765)) (lf 954862087988478004))) (node (node (node (lf 110512261177481) (lf 6420169582758764707864) (lf 110512261177481) (lf 110512261177481)) (node (lf 135252279746710) (lf 7305586271203111387150) (lf 135252279746710) (lf 135252279746710)) (node (lf 1761487) (lf 1108000964973576228) (lf 1761487) (lf 1761487)) (lf 3342667)) (node (node (lf 97316511015049) (lf 9371729708147047514152) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228243487) (lf 9002956941965119864846) (lf 4228243487) (lf 4228243487)) (node (lf 62129722695729) (lf 891820483057057842) (lf 62129722695729) (lf 62129722695729)) (lf 1080953530431176720)) (node (node (lf 1286284) (lf 111055640870945) (lf 1286284) (lf 1286284)) (node (lf 99135754527527676485877768) (lf 909809595483504662) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9372081034555501134010) (lf 9002956972751445442630) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 837761900606865448)) (node (node (lf 129754989961356) (lf 1098953083654569992) (lf 129754989961356) (lf 129754989961356)) (node (lf 8929206034056095482002) (lf 945866977925742618) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3211543) (lf 1080963977066709046)))) (node (node (node (node (lf 1597573) (lf 1144024267454660680) (lf 1597573) (lf 1597573)) (node (lf 3288702993) (lf 1098955282677186572) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419557713788998) (lf 1126034055449444378) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3227941)) (node (node (lf 111060205011083) (lf 7527082313574408159256) (lf 111060205011083) (lf 111060205011083)) (node (lf 12416524441) (lf 882783596853886990) (lf 12416524441) (lf 12416524441)) (node (lf 16443613413) (lf 134148203626534) (lf 16443613413) (lf 16443613413)) (lf 3309933)) (node (node (lf 17044108140551) (lf 9371864822732938641460) (lf 17044108140551) (lf 17044108140551)) (node (lf 1548473) (lf 1107967979624284182) (lf 1548473) (lf 1548473)) (node (lf 139104933028083) (lf 115455700910130) (lf 139104933028083) (lf 139104933028083)) (lf 981874339165716504)) (node (node (lf 1315079681179164676) (lf 7453160220494521352200) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 59928551710789) (lf 2550431770) (lf 59928551710789) (lf 59928551710789)) (node (lf 14093889002893577470062) (lf 1126010965705162826) (lf 14093889002893577470062) (lf 14093889002893577470062)) (lf 927836092177694764))) (node (node (node (lf 9463472261) (lf 981902377450422358) (lf 9463472261) (lf 9463472261)) (node (lf 1378133375436881971) (lf 76973196230668) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5973401625) (lf 129749620244516) (lf 5973401625) (lf 5973401625)) (lf 3162419)) (node (node (lf 6346382602072256233604) (lf 9371657643955939688476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4094124085) (lf 78072707858446) (lf 4094124085) (lf 4094124085)) (node (lf 66528037642313) (lf 1107994367903711270) (lf 66528037642313) (lf 66528037642313)) (lf 3244411)) (node (node (lf 100615985488019) (lf 78067741761550) (lf 100615985488019) (lf 100615985488019)) (node (lf 1459212463857246212) (lf 909809593067290646) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 140204444672183) (lf 1108019656671526962) (lf 140204444672183) (lf 140204444672183)) (lf 963859940924637212)) (node (node (lf 57728185999397) (lf 1125974681820889096) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197556239) (lf 6979633178) (lf 61028197556239) (lf 61028197556239)) (node (lf 3260675) (lf 1108000964973805650) (lf 3260675) (lf 3260675)) (lf 963865988708352046))) (node (node (node (lf 40133852209159) (lf 6862873421732043227152) (lf 40133852209159) (lf 40133852209159)) (node (lf 1499191) (lf 1062926485121990668) (lf 1499191) (lf 1499191)) (node (lf 137453652033738) (lf 1098987168514752548) (lf 137453652033738) (lf 137453652033738)) (lf 3178821)) (node (node (lf 96217938927759) (lf 6862999530218191224862) (lf 96217938927759) (lf 96217938927759)) (node (lf 16980091061) (lf 9076680867865308987406) (lf 16980091061) (lf 16980091061)) (node (lf 139104396091597) (lf 134148204068902) (lf 139104396091597) (lf 139104396091597)) (lf 734172510832263184)) (node (node (lf 32437539397643) (lf 8657354788) (lf 32437539397643) (lf 32437539397643)) (node (lf 47834057990151) (lf 1107967979624480790) (lf 47834057990151) (lf 47834057990151)) (node (lf 2056315) (lf 1062957271581818948) (lf 2056315) (lf 2056315)) (lf 954852741804097566)) (node (node (lf 163831125229578) (lf 74774173073416) (lf 163831125229578) (lf 163831125229578)) (node (lf 50033618231379) (lf 909834881834975258) (lf 50033618231379) (lf 50033618231379)) (lf 3326221) (lf 981891933230809140))) (node (node (node (lf 900812294115631236) (lf 7526974227183351070744) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825655861) (lf 675618016813301774) (lf 3825655861) (lf 3825655861)) (node (lf 1695903) (lf 134148204068900) (lf 1695903) (lf 1695903)) (lf 3227987)) (node (node (lf 96766755192968) (lf 6862999537914772619308) (lf 96766755192968) (lf 96766755192968)) (node (lf 12819325103) (lf 1098956382189453326) (lf 12819325103) (lf 12819325103)) (node (lf 1974508) (lf 107759522054194) (lf 1974508) (lf 1974508)) (lf 878287699444989976)) (node (node (lf 1302559) (lf 630578717978099720) (lf 1302559) (lf 1302559)) (node (lf 13490503816) (lf 945838392099880982) (lf 13490503816) (lf 13490503816)) (node (lf 9372076526007534436538) (lf 108859033976902) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 927833893154439208)) (node (node (lf 4228243495) (lf 639588116256112652) (lf 4228243495) (lf 4228243495)) (node (lf 64327135158341) (lf 1107996566926999578) (lf 64327135158341) (lf 64327135158341)) (lf 3424537) (lf 900822190994817082)))) (node (node (node (node (lf 1597587) (lf 1135019267223158860) (lf 1597587) (lf 1597587)) (node (lf 7583703057) (lf 76969169682444) (lf 7583703057) (lf 7583703057)) (node (lf 16577650899) (lf 111055640772644) (lf 16577650899) (lf 16577650899)) (lf 3211559)) (node (node (lf 42334217707533) (lf 7896026202248525037592) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228341811) (lf 1062927584633061390) (lf 4228341811) (lf 4228341811)) (node (lf 909417) (lf 945863679390810150) (lf 909417) (lf 909417)) (lf 3457393)) (node (node (lf 30238650327047) (lf 9371783759039157452854) (lf 30238650327047) (lf 30238650327047)) (node (lf 1614019) (lf 882787994900398102) (lf 1614019) (lf 1614019)) (node (lf 139104664330421) (lf 1108000964973576242) (lf 139104664330421) (lf 139104664330421)) (lf 734173611149213724)) (node (node (lf 3154452519) (lf 74769341038600) (lf 3154452519) (lf 3154452519)) (node (lf 59928551661581) (lf 115454224138266) (lf 59928551661581) (lf 59928551661581)) (node (lf 14093889002893308969022) (lf 1107996566927294538) (lf 14093889002893308969022) (lf 14093889002893308969022)) (lf 981879287706239020))) (node (node (node (lf 1543577607) (lf 1144031964036055126) (lf 1543577607) (lf 1543577607)) (node (lf 1482805) (lf 945832893065084940) (lf 1482805) (lf 1482805)) (node (lf 5973286937) (lf 891820483057057828) (lf 5973286937) (lf 5973286937)) (lf 3326259)) (node (node (lf 7527046286980775231620) (lf 8043591149838238384156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094074925) (lf 882783596854001678) (lf 4094074925) (lf 4094074925)) (node (lf 16846266603) (lf 111058056986662) (lf 16846266603) (lf 16846266603)) (lf 3391869)) (node (node (lf 963857191877664914) (lf 909805195020738574) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8412670172896167502018) (lf 82470754369558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1144050661371822262) (lf 909834883848290372) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 756694358199435294)) (node (node (lf 89464347826477860678582280) (lf 74773770321928) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893197967) (lf 135247849373722) (lf 13893197967) (lf 13893197967)) (node (lf 3326211) (lf 129749754937448) (lf 3326211) (lf 3326211)) (lf 1135002774548742190))) (node (node (node (lf 40134926082057) (lf 6346391609265000529936) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633258007) (lf 9003074034455920082956) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369941) (lf 111058056986660) (lf 8389369941) (lf 8389369941)) (lf 3342661)) (node (node (lf 927828394321764490) (lf 8043591150937750011934) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1564735) (lf 9076689875064563744782) (lf 1564735) (lf 1564735)) (node (lf 9298240007368016167084) (lf 1099008059235991590) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 783715955024183312)) (node (node (lf 10404368998033204142090) (lf 129749620129825) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 113263121064130) (lf 882787997719232534) (lf 113263121064130) (lf 113263121064130)) (node (lf 69827243499579) (lf 7748542346939895201862) (lf 69827243499579) (lf 69827243499579)) (lf 1116982328389730334)) (node (node (lf 3020201997) (lf 7748515291257270468616) (lf 3020201997) (lf 3020201997)) (node (lf 185823505596499) (lf 1107993268392067098) (lf 185823505596499) (lf 185823505596499)) (lf 3293455) (lf 837769597188259894))) (node (node (node (lf 1812045835) (lf 8855139800492854706200) (lf 1812045835) (lf 1812045835)) (node (lf 3825639465) (lf 78067875921934) (lf 3825639465) (lf 3825639465)) (node (lf 663585) (lf 1108015258624950308) (lf 663585) (lf 663585)) (lf 3359063)) (node (node (lf 3557007385) (lf 9371864818334892130348) (lf 3557007385) (lf 3557007385)) (node (lf 12819292319) (lf 1107963581578461198) (lf 12819292319) (lf 12819292319)) (node (lf 16846332147) (lf 108858631045170) (lf 16846332147) (lf 16846332147)) (lf 878296495538143256)) (node (node (lf 10551816850933027094542) (lf 639585915622244360) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 50032947060747) (lf 1062931982680129558) (lf 50032947060747) (lf 50032947060747)) (node (lf 114852675792889672121417788) (lf 1098987168515080262) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 981877088682983464)) (node (node (lf 61026049777679) (lf 675616913275142156) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433477) (lf 115456103563290) (lf 7852433477) (lf 7852433477)) (lf 3277083) (lf 963872585778118714)))) (node (node (node (node (lf 2483101701) (lf 981897979403911246) (lf 2483101701) (lf 2483101701)) (node (lf 16174686383) (lf 1062926485121433612) (lf 16174686383) (lf 16174686383)) (node (lf 16577650887) (lf 7382286372) (lf 16577650887) (lf 16577650887)) (lf 3162411)) (node (node (lf 81000834017453136196747268) (lf 6198817663272125448220) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8254873627) (lf 1125977980355772430) (lf 8254873627) (lf 8254873627)) (node (lf 974959) (lf 1107993268392067110) (lf 974959) (lf 974959)) (lf 3178869)) (node (node (lf 10256632915856673923078) (lf 74769206878216) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1613893) (lf 82470351699990) (lf 1613893) (lf 1613893)) (node (lf 2023543) (lf 134148204068914) (lf 2023543) (lf 2023543)) (lf 783715955829489692)) (node (node (lf 3154436103) (lf 74769341120520) (lf 3154436103) (lf 3154436103)) (node (lf 112713566560397) (lf 134148203511834) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204511772862) (lf 9224480033421971603530) (lf 140204511772862) (lf 140204511772862)) (lf 810743601377476654))) (node (node (node (lf 2617368583) (lf 1135039058432458864) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 882782499758440460) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033349713947) (lf 107759522054180) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 43432789811215) (lf 6641611579735509680158) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107757) (lf 1062927584633176078) (lf 8389107757) (lf 8389107757)) (node (lf 68727060930637) (lf 115455700910118) (lf 68727060930637) (lf 68727060930637)) (lf 3359103)) (node (node (lf 1677910025) (lf 891795194289332246) (lf 1677910025) (lf 1677910025)) (node (lf 8412670172895966150788) (lf 882787994900512790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 113643749955258445950812216) (lf 945863680867319876) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878297595452440606)) (node (node (lf 11812544648) (lf 1107960283042988040) (lf 11812544648) (lf 11812544648)) (node (lf 7583965263) (lf 111055640870938) (lf 7583965263) (lf 7583965263)) (node (lf 3547567) (lf 135247849963624) (lf 3547567) (lf 3547567)) (lf 900818892459933748))) (node (node (node (lf 92918464454789) (lf 9371720687753653223440) (lf 92918464454789) (lf 92918464454789)) (node (lf 135802505322647) (lf 675618011847245838) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794263) (lf 115455700910116) (lf 1794263) (lf 1794263)) (lf 3162443)) (node (node (lf 82209907429036952849072140) (lf 9297996769550045495326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341883) (lf 9076707889463073259534) (lf 8523341883) (lf 8523341883)) (node (lf 69826572574767) (lf 135247849963558) (lf 69826572574767) (lf 69826572574767)) (lf 900809545336029200)) (node (node (lf 1946378253) (lf 111055640772641) (lf 1946378253) (lf 1946378253)) (node (lf 57729259987013) (lf 9076689879462610255894) (lf 57729259987013) (lf 57729259987013)) (node (lf 140204713140411) (lf 9076707920249398837318) (lf 140204713140411) (lf 140204713140411)) (lf 783718705078321192)) (node (node (lf 90673421238059478307602444) (lf 909801898499457032) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8929206034056162730178) (lf 108858631045146) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3178773) (lf 954863187500105782))) (node (node (node (lf 122891) (lf 6420178589958019465240) (lf 122891) (lf 122891)) (node (lf 8120639513) (lf 945833992576516110) (lf 8120639513) (lf 8120639513)) (node (lf 1876163) (lf 1126035154961088548) (lf 1876163) (lf 1876163)) (lf 3539291)) (node (node (lf 5704491013) (lf 9371765740242601426990) (lf 5704491013) (lf 5704491013)) (node (lf 516129) (lf 882787994900316182) (lf 516129) (lf 516129)) (node (lf 16846315731) (lf 1126008766681628722) (lf 16846315731) (lf 16846315731)) (lf 819744752580083736)) (node (node (lf 270365) (lf 7748272096877392019464) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 1062931982814380054) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104664527037) (lf 8707809069770579001418) (lf 139104664527037) (lf 139104664527037)) (lf 1144006675268616232)) (node (node (lf 11812593806) (lf 9002686724887965515788) (lf 11812593806) (lf 11812593806)) (node (lf 16376307922) (lf 129749620686874) (lf 16376307922) (lf 16376307922)) (lf 3391773) (lf 1116994973108994106))))) (node (node (node (node (node (lf 1138821) (lf 1080973872671359048) (lf 1138821) (lf 1138821)) (node (lf 3288719401) (lf 891789696731136012) (lf 3288719401) (lf 3288719401)) (node (lf 47834326425623) (lf 1126029657402867738) (lf 47834326425623) (lf 47834326425623)) (lf 3490079)) (node (node (lf 9597722763) (lf 8855211858086892765208) (lf 9597722763) (lf 9597722763)) (node (lf 12416622761) (lf 1125977980355690510) (lf 12416622761) (lf 12416622761)) (node (lf 1990851) (lf 6979731494) (lf 1990851) (lf 1990851)) (lf 3473761)) (node (node (lf 1243039680132481028) (lf 9371765743541136310324) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 1564861) (lf 1062931982679490582) (lf 1564861) (lf 1564861)) (node (lf 68727329169461) (lf 1098989367538040882) (lf 68727329169461) (lf 68727329169461)) (lf 927831143637172248)) (node (node (lf 29140078338053) (lf 675614714251886600) (lf 29140078338053) (lf 29140078338053)) (node (lf 1679437) (lf 1125982378402889750) (lf 1679437) (lf 1679437)) (node (lf 139104597409980) (lf 111058057232458) (lf 139104597409980) (lf 139104597409980)) (lf 900827139401121836))) (node (node (node (lf 303109) (lf 963886879429279828) (lf 303109) (lf 303109)) (node (lf 16174686377) (lf 909804095509151756) (lf 16174686377) (lf 16174686377)) (node (lf 5973401685) (lf 108856349179940) (lf 5973401685) (lf 5973401685)) (lf 3326251)) (node (node (lf 112710479126669) (lf 7600770212876601507868) (lf 112710479126669) (lf 112710479126669)) (node (lf 16778756283) (lf 945833992576614414) (lf 16778756283) (lf 16778756283)) (node (lf 581671) (lf 1062958370958917670) (lf 581671) (lf 581671)) (lf 3449251)) (node (node (lf 100615985504407) (lf 891789696731193356) (lf 100615985504407) (lf 100615985504407)) (node (lf 11953868503918762827780) (lf 82466727837718) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 69826975031351) (lf 134148204118066) (lf 69826975031351) (lf 69826975031351)) (lf 918823944650850332)) (node (node (lf 22542605918217) (lf 74774172958728) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 108856349081626) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 1126015363751673938) (lf 3162371) (lf 3162371)) (lf 918829992434565166))) (node (node (node (lf 79187223900077411688054791) (lf 5829855753602429288464) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 134153036562613) (lf 9076707888363561631756) (lf 134153036562613) (lf 134153036562613)) (node (lf 16846119123) (lf 108858631045156) (lf 16846119123) (lf 16846119123)) (lf 3506497)) (node (node (lf 81604190059559036492267526) (lf 9150368773764572102686) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16980091067) (lf 7748515294555805351950) (lf 16980091067) (lf 16980091067)) (node (lf 1639371844329504812) (lf 1126015363751493670) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3506559)) (node (node (lf 12349284488) (lf 108856349040666) (lf 12349284488) (lf 12349284488)) (node (lf 5839069255) (lf 1062931982679687190) (lf 5839069255) (lf 5839069255)) (node (lf 136905708437688) (lf 107759522349124) (lf 136905708437688) (lf 136905708437688)) (lf 900809546275553310)) (node (node (lf 1342104577880981514) (lf 945830694041829384) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 7583965257) (lf 134148203626522) (lf 7583965257) (lf 7583965257)) (lf 3244301) (lf 954870335466537012))) (node (node (node (lf 110512261243017) (lf 6641530511643681980440) (lf 110512261243017) (lf 110512261243017)) (node (lf 1107989974287310998) (lf 7453160223793056235534) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 2089175) (lf 1126015363751493668) (lf 2089175) (lf 2089175)) (lf 3457357)) (node (node (lf 97316510998665) (lf 9371756729744811786280) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341871) (lf 9224317870850037137422) (lf 8523341871) (lf 8523341871)) (node (lf 111225898279995991998988336) (lf 909834881834975282) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 1134996725959720976)) (node (node (lf 1540253) (lf 135247849472033) (lf 1540253) (lf 1540253)) (node (lf 110514274869385) (lf 9002920917566147346454) (lf 110514274869385) (lf 110514274869385)) (node (lf 9372081034555501002938) (lf 9076743949046417866822) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 900812295390167080)) (node (node (lf 1433647) (lf 1107960283043528712) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 111057654333466) (lf 1744981) (lf 1744981)) (lf 3277079) (lf 1116992774085738550)))) (node (node (node (node (lf 1204363) (lf 927853684363739212) (lf 1204363) (lf 1204363)) (node (lf 7583703085) (lf 1107962482066145292) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419557713788950) (lf 1126035154961088538) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3260709)) (node (node (lf 1155085) (lf 7896017195049270280216) (lf 1155085) (lf 1155085)) (node (lf 16711622825) (lf 909805195020763150) (lf 16711622825) (lf 16711622825)) (node (lf 15906676933) (lf 135247849472038) (lf 15906676933) (lf 15906676933)) (lf 3285391)) (node (node (lf 30238650343447) (lf 9371873829932193398836) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548465) (lf 1125982378402201622) (lf 1548465) (lf 1548465)) (node (lf 139104933028069) (lf 1062964968028782642) (lf 139104933028069) (lf 139104933028069)) (lf 1080953530968047640)) (node (node (lf 1315079681447600132) (lf 675614717875765256) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 42336231399437) (lf 3355738138) (lf 42336231399437) (lf 42336231399437)) (node (lf 115457138711704186634747966) (lf 1062960570116702282) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 954857689941966892))) (node (node (node (lf 13221568645) (lf 1080981569252753494) (lf 13221568645) (lf 13221568645)) (node (lf 168228903354419) (lf 1098955282677284876) (lf 168228903354419) (lf 168228903354419)) (node (lf 5973385289) (lf 7382384676) (lf 5973385289) (lf 5973385289)) (lf 3227955)) (node (node (lf 7526974222789667537028) (lf 9371720694350722990108) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4094124077) (lf 1098956382188912654) (lf 4094124077) (lf 4094124077)) (node (lf 66528037642281) (lf 945866977925742630) (lf 66528037642281) (lf 66528037642281)) (lf 3277179)) (node (node (lf 118208171532435) (lf 78073982910478) (lf 118208171532435) (lf 118208171532435)) (node (lf 117111747322053) (lf 945838390623125526) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905775308983) (lf 1126035154961088562) (lf 136905775308983) (lf 136905775308983)) (lf 981874339434151964)) (node (node (lf 57727112224777) (lf 74770146443272) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197523471) (lf 129749620146202) (lf 61028197523471) (lf 61028197523471)) (node (lf 3285391) (lf 1126015363751723090) (lf 3285391) (lf 3285391)) (lf 981880387217866798))) (node (node (node (lf 22541666230281) (lf 5829873768000938803216) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772796967) (lf 76973196771340) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869909) (lf 1107994367903711268) (lf 6241869909) (lf 6241869909)) (lf 3227973)) (node (node (lf 113810124972175) (lf 7600869293167915466782) (lf 113810124972175) (lf 113810124972175)) (node (lf 12684992669) (lf 9224254820455253835790) (lf 12684992669) (lf 12684992669)) (node (lf 139104396091565) (lf 135247849914406) (lf 139104396091565) (lf 139104396091565)) (lf 734173610343907344)) (node (node (lf 50031738724379) (lf 3355738145) (lf 50031738724379) (lf 50031738724379)) (node (lf 5839052807) (lf 7305793441184017317910) (lf 5839052807) (lf 5839052807)) (node (lf 69827377979483) (lf 1098986069003452484) (lf 69827377979483) (lf 69827377979483)) (lf 963859941058854942)) (node (node (lf 1417261) (lf 1098953083654127624) (lf 1417261) (lf 1417261)) (node (lf 1522266157846528083) (lf 945863679390810138) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3211535) (lf 1080962877555081268))) (node (node (node (lf 900812294652502148) (lf 7600761203478323494936) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825655849) (lf 9002686725987477143566) (lf 3825655849) (lf 3825655849)) (node (lf 2089119) (lf 135247849914404) (lf 2089119) (lf 2089119)) (lf 3277139)) (node (node (lf 96766755176584) (lf 8855256905078282829868) (lf 96766755176584) (lf 96766755176584)) (node (lf 12819325087) (lf 1107963581578412046) (lf 12819325087) (lf 12819325087)) (node (lf 1974448) (lf 1126007667169984562) (lf 1974448) (lf 1974448)) (lf 734173610880778264)) (node (node (lf 17044242358287) (lf 7231754255613330292744) (lf 17044242358287) (lf 17044242358287)) (node (lf 13490487432) (lf 945838392502534166) (lf 13490487432) (lf 13490487432)) (node (lf 2072701) (lf 1098987168515031110) (lf 2072701) (lf 2072701)) (lf 954855490918711336)) (node (node (lf 3154436111) (lf 8707502790911056789516) (lf 3154436111) (lf 3154436111)) (node (lf 5704933445) (lf 1126010965704917018) (lf 5704933445) (lf 5704933445)) (lf 3473689) (lf 900827140340645946)))) (node (node (node (node (lf 873787397950750852) (lf 1144026466477916236) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879702701) (lf 882782497342259212) (lf 11879702701) (lf 11879702701)) (node (lf 14430134423) (lf 115454224154660) (lf 14430134423) (lf 14430134423)) (lf 3424553)) (node (node (lf 42334217805837) (lf 8855355973274968883224) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840795) (lf 78072707842062) (lf 3959840795) (lf 3959840795)) (node (lf 974953) (lf 107759119400998) (lf 974953) (lf 974953)) (lf 3482023)) (node (node (lf 47830836371463) (lf 7896107283534492270646) (lf 47830836371463) (lf 47830836371463)) (node (lf 1630403) (lf 891795194289356822) (lf 1630403) (lf 1630403)) (node (lf 9298276040563618513108) (lf 1126015363751493682) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 878288799225069596)) (node (node (lf 3691323431) (lf 74770146344968) (lf 3691323431) (lf 3691323431)) (node (lf 100344827939109294114947084) (lf 6979616794) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114816759) (lf 1126010965705211978) (lf 17114816759) (lf 17114816759)) (lf 1080958479508570156))) (node (node (node (lf 2617319431) (lf 1135026963804553306) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579237) (lf 1062926485121548300) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901657) (lf 909834881834975268) (lf 8120901657) (lf 8120901657)) (lf 3359031)) (node (node (lf 7527046286980976582788) (lf 6420223629252828135454) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4094074909) (lf 891790796242960398) (lf 4094074909) (lf 4094074909)) (node (lf 15906726091) (lf 1098989367538040870) (lf 15906726091) (lf 15906726091)) (lf 3416479)) (node (node (lf 963870386017198226) (lf 78072707817486) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 7822338331541218279556) (lf 1098960780235423766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117028513516011702) (lf 909834884250943556) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 774708756708950046)) (node (node (lf 89464347826477860678565896) (lf 1062924286098194440) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13893165199) (lf 137447141064730) (lf 13893165199) (lf 13893165199)) (node (lf 3350935) (lf 1099008059235991656) (lf 3350935) (lf 3350935)) (lf 1144009973803499566))) (node (node (node (lf 79791760533807327459983364) (lf 6420178585559972954128) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 65424633159703) (lf 9076861010750892507148) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 1098989367538040868) (lf 8389369933) (lf 8389369933)) (lf 3342663)) (node (node (lf 927837190414786698) (lf 7379517371482252951582) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228341815) (lf 7748542316153569624078) (lf 4228341815) (lf 4228341815)) (node (lf 8855504637150434525356) (lf 1108015258624950310) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 810737552788455440)) (node (node (lf 10404369013426366930954) (lf 135247849357345) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 117661167575234) (lf 9076680872263355498518) (lf 117661167575234) (lf 117661167575234)) (node (lf 1702428837122097210) (lf 909835983359918150) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 1134996726899245086)) (node (node (lf 7315234853) (lf 882780300735184904) (lf 7315234853) (lf 7315234853)) (node (lf 118211795902611) (lf 1126007667169984538) (lf 118211795902611) (lf 118211795902611)) (lf 3375377) (lf 900819991971561526))) (node (node (node (lf 106507) (lf 9297861658262689251352) (lf 106507) (lf 106507)) (node (lf 3825639449) (lf 78068681228302) (lf 3825639449) (lf 3825639449)) (node (lf 12987084339227268874272) (lf 134148204118052) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3424599)) (node (node (lf 5704491033) (lf 9371873825534146887724) (lf 5704491033) (lf 5704491033)) (node (lf 17114325175) (lf 1125977980356378638) (lf 17114325175) (lf 17114325175)) (node (lf 16443662547) (lf 108859033698354) (lf 16443662547) (lf 16443662547)) (lf 783715955561054232)) (node (node (lf 10671546511) (lf 639585916293333000) (lf 10671546511) (lf 10671546511)) (node (lf 1486230763086635018) (lf 82470754910230) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 114852675792886373586534460) (lf 1107994367904038982) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1080956280485314600)) (node (node (lf 91277957943850287122137102) (lf 7231799293808627335180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319301) (lf 1098993765584617498) (lf 134704470319301) (lf 134704470319301)) (lf 3293467) (lf 981886984287633466)))) (node (node (node (node (lf 4630585349) (lf 1080977171206242382) (lf 4630585349) (lf 4630585349)) (node (lf 11879686313) (lf 76973196214284) (lf 11879686313) (lf 11879686313)) (node (lf 14430036119) (lf 134148203528228) (lf 14430036119) (lf 14430036119)) (lf 3195179)) (node (node (lf 86321394720907) (lf 6346391615862070296604) (lf 86321394720907) (lf 86321394720907)) (node (lf 94905178124558541550665754) (lf 78068681326606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 909383) (lf 1126007667169984550) (lf 909383) (lf 909383)) (lf 3277173)) (node (node (lf 10256777031044749778950) (lf 74769341095944) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 46734412161093) (lf 1062931982679572502) (lf 46734412161093) (lf 46734412161093)) (node (lf 69827109511255) (lf 135247849914418) (lf 69827109511255) (lf 69827109511255)) (lf 810737553593761820)) (node (node (lf 3691307015) (lf 74770146426888) (lf 3691307015) (lf 3691307015)) (node (lf 130305886871693) (lf 135247849357338) (lf 130305886871693) (lf 130305886871693)) (node (lf 1056895) (lf 1062964968028962898) (lf 1056895) (lf 1056895)) (lf 819750800632234030))) (node (node (node (lf 4764852231) (lf 1144046257687216240) (lf 4764852231) (lf 4764852231)) (node (lf 7852171315) (lf 8707745985290935238668) (lf 7852171315) (lf 7852171315)) (node (lf 67626072694811) (lf 1107993268392067108) (lf 67626072694811) (lf 67626072694811)) (lf 3375425)) (node (node (lf 43433863553039) (lf 6715398556030482104350) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107741) (lf 78072707956750) (lf 8389107741) (lf 8389107741)) (node (lf 68727060930605) (lf 1062964968028782630) (lf 68727060930605) (lf 68727060930605)) (lf 3383707)) (node (node (lf 84628054252200188107210760) (lf 1107967979624341526) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630279) (lf 891795194289471510) (lf 1630279) (lf 1630279)) (node (lf 113643749955258445145505848) (lf 945863681269973060) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 810737553727979550)) (node (node (lf 12349415560) (lf 1125974681820905480) (lf 12349415560) (lf 12349415560)) (node (lf 5436465169) (lf 115454224252954) (lf 5436465169) (lf 5436465169)) (node (lf 3358983) (lf 137447141654632) (lf 3358983) (lf 3358983)) (lf 918833290969448500))) (node (node (node (lf 110510650499205) (lf 5829873772398985314328) (lf 110510650499205) (lf 110510650499205)) (node (lf 104465954168982) (lf 675618011981463566) (lf 104465954168982) (lf 104465954168982)) (node (lf 1794255) (lf 1062964968028782628) (lf 1794255) (lf 1794255)) (lf 3244363)) (node (node (lf 82209907429036952849072136) (lf 7896107270340352737310) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228309039) (lf 9224281842053018107918) (lf 4228309039) (lf 4228309039)) (node (lf 62129856700463) (lf 137447141654566) (lf 62129856700463) (lf 62129856700463)) (lf 918823943845543952)) (node (node (lf 4093878299) (lf 6979633185) (lf 4093878299) (lf 4093878299)) (node (lf 40136939708425) (lf 7748542320551616135190) (lf 40136939708425) (lf 40136939708425)) (node (lf 139105067032763) (lf 9224281872839343685702) (lf 139105067032763) (lf 139105067032763)) (lf 810740302842593320)) (node (node (lf 103365905588364) (lf 909801898902110216) (lf 103365905588364) (lf 103365905588364)) (node (lf 8043744303020015894674) (lf 108859033698330) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3277077) (lf 963870386754863158))) (node (node (node (lf 5033287691) (lf 6641539518842936737816) (lf 5033287691) (lf 5033287691)) (node (lf 12416639157) (lf 1062927584632979470) (lf 12416639157) (lf 12416639157)) (node (lf 1876131) (lf 107756703334438) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 5704687645) (lf 8043618181331607306286) (lf 5704687645) (lf 5704687645)) (node (lf 499769) (lf 891795194289274902) (lf 499769) (lf 499769)) (node (lf 2007157) (lf 945866977925742642) (lf 2007157) (lf 2007157)) (lf 837759151089598488)) (node (node (lf 270361) (lf 639585921259388936) (lf 270361) (lf 270361)) (node (lf 8043708269824413548682) (lf 9003074039953478221846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139105000128748) (lf 945866979804856394) (lf 139105000128748) (lf 139105000128748)) (lf 783720904101576748)) (node (node (lf 104465417232526) (lf 9076473701182937939980) (lf 104465417232526) (lf 104465417232526)) (node (lf 134154714497220) (lf 7382827034) (lf 134154714497220) (lf 134154714497220)) (lf 3359007) (lf 1135009371618508858))))))
set_option maxRecDepth 524288 in
private def p22347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39f6708837a8bab17543124e7b855a18a22e6c5cd0ca915a61ac8357074e0d6c6f083768acf00bc1b3833a890315a424085669c53069c7144e7983e60722354c01d0d5139de1298e149ceb181c1824e73805600744d84e71847a08ba737cddf000939b60f0879a9cd7098414181349cd3075c0c74e6783de0722090c13d003600d40908e658bce16b2731c5b10c6608ba730c23f045d397e169816a9cbb191c3164e57803616c2725c1d7035e38a600e818a9b9b100c441c3a706b11afe21e835506ae0e9c201837b1c221a1235bc43d0d0a38446f246a9806a16c2353cdff0c211a961aa835b06511a8e1ad83a706a91a5e1f786968d3f08bc34ecdf1031d1a3e042868e8c570a5c32445a78046062a272c31509ea37320e9c4e503a6131a0fbc1f70c56169a34bc02907a23804196468f887a0a5c1bd82330d1318d43324685887a0f52341c2e31c5119fe44186a48cf300bc725416382fa058a2c8c59f0b21164e2cf85928b1b167c2c6458f8b3e163a06dc18101b514f62d1853c8ae316842b840e18302038206ec18101b913ae2d284ea827f05fc09f45738b4215ca2bbc5a10aed15d62d0857489cf169427346598d1219e231ec6890cb1181e34486068b6b18f42da46358c7a18d22fcc63d0bf1178e31e85e28b9b18f42e645c38c7a170a2fbc67f0bed178633f85e08b9719fc2e546678d2e199a315c6970c5519de35386768c731a9c31c463b8d6e18ea023c6bf008d19ee35f867a8d031a3c34f45f58d1e17d22efc68f0bbd171e35185c68c8f1aa434e44778d0a11da322c68308ed16fe3408476860b191c18245a78c8a0c12023c5bf008d00162d380048b6b16d400245a98b520012313c3150c4d05c60bd817082e705ec0b940df8302037a0bac17b02e90f1e1e38e569ca30c64728445585721152729c3151ca50ce618a833887030c641c04337862a0cda19ec31506790f8618d83e087bf0c6c1ef43dd86360f726e3c5a51b8d0cd618a833486af0c5c1ab4355862e0d521f1c31b07c50f9618d83e4870b0c641c2437f86320dfa1c1c319070502ae16780aa8c870c1432186178d4e185a72dc497199519261198631039518a618284770c52192231fc63f0609192e182864b0c91385611981cd0c6338543184e59810e038c058420381c6034a0fec1fd0616080a2e8c07b0ba1379e017836c8b5b16b400245d58cfe1752357c68f0d5d378e041844106f5196e0428de28ba305bc01d80c9000a379c2e845f186ca196c2f84e578b4a084c25884ea8c1308a407644e98b4a13a228ac5150b050ace22885a102f60acc2a9815105b618242ba4e5582560a0c0a14e53891e0cf22ecc4770bb205d25e5c1510aa608ac5e544558b42115428385769bef00146fb81529ca302241bf465b8c96196a2edc6990d12176a727c317005e0d9c19c4e4d89e6122a725c36700dd3736248848a915f0c5c07884f71b99182635d81730b7b16f430446ad8d5a13aa42ec29b1bf521464578851012e2172457c093012a22ba724c305027e190c2f6c6a70bd9391e32183049c5f38bc18246378d7e18da722c08b002d1a1e23b80dd0b761a1a2ecc5ff0d0116ee2dd85d88bff1afc2ff4e399c720caa721c32d1c8338e40c646958b761a5271fc02d002d186e2de861a9c7b0cbc2004e3b8112005a35ac6b70d6938e630886538cfe194a71bc07f06ed38d61ea866f800a19bc34785ac9c670734310866c8b831aa42e04e3188360d626e9c2431ba512ae255832a8a7f0c1429f8e2f8b72190a716c2f30a7138ae162816691d30b14471c2eb06252226188830903f1220e05f80bd10f91af627a848a8d4b220c05d88888c831904182433b862a0cea345c6bd060919a627c85328c5316f434545b98b721a920b4c8e905ce238a055c0ab02d1077615e8457098607741cc86290d1219a2714c26d0a4e0c142ca86bd8c7e1aae35f86bc8bcb1aac2f24c5b98ce10f462d4e2782b219b42f9c6a30be538961e580f29c4713e42454e218592091a70fc32f06dd387625a848a9c3707cc6454e1985d60a8270bc5f51c2b1a3c3114de386ee378c0e54e13891e122a708c65f0cd9383e35185d086a70c5c1a945958b3e16522fec6b70bf91ab618286950d2e1912262c5a10b4a13122d7c00302b217d42d7866106f519d635186ac8ce31afc33a4359862e0d622d9c3d30ce2142c2d986a08bcf1a3c2f34de99bd20dea6e8c0811c1237422d5c5ab00093836042837b1bc60732705c07d03de07326fbcde70be5189e0438df68b6f16dc3134e098c4a16c600285b30b61173e35585ce9c0f106c09c465f8d46197a326c64d0d5218b2309c5b70c25381618c8031073a0cf2701c60b0c3938066ef866a9bb300146ec818e8bbb1aa42ee4df9846237e41e94dff8cfe19c26fec68f0cdd37ee1ea82331bf319c433f86329bef00c400b4df582ba00840844df384a608ca6f8c62d0c171aa43054def847a08c22e2c6a90b8937b634786309bd70de46f4c0050cbe379e35185aa9bcb02141bc4de19bc20ca26f1c6250cc719fc3314de18cba377e354864c81af021c07180d69bbb06346edc0051bb3182c35485a69baf057404e4dd5810e005a6e9c027031d374604081cc9b9f020431281cc8c431a8c3104dcd88360f9230ac6ab0c29372e04081f10399372620183ce9b8f0f1c10984b109d1) (ReplayFast.packedGroup 6 0x3f1e2508fc589362baa7e1cfbf09422a5a7e0c49d15613efe556849515513ef67dc86730d093eee24d8aee9f73020c2da4fb7887a3bf271fc47f08fa38fa7b3c44b1ece0e12769c6551da53ed631a85b5033e08ba7d9c49b15d92b66552849b15b13a5e74b819d039137ae21e80831bd53b4e769832a9f63065c1174f09847a3c227d7c2991c053eb604082971d5637ba701c1d71c063d627d5c24d0a713ea614b8dee9f4f0e1c7794fa58466156412685890a713e5614d843f1bf13dee21c8f7a9e6f3cdc1c24f7b870e0e0a7b1c1091ba6056c0e780b48cdf19bc1e94f0f8b3e3c3a73ac17f1ce91a0e2cf86829c9305fc72446ad83021ab229fc17f0a7d39de0108f629c6f01fc71b45d580fa17522fec2b10bf918de0408e7684df09bc31b4f5181023dea77bc0891ded176e10a85da841308247ca4e678046399a74ac39b1d293bd60168ef4837f116c7a841bd837e0c440de4f4b886e3d2a782c0f11e090dfe044837e9f470a0c78c4fa18522152a153c48f054d3e7e14881429f3b007c1b1832a9f370a340a14f99847606327c0c30b0622097a2edc3c901ba176c7c04f97842e07e27cac4df09d13e4e10c820185e608027c8ce3f01d518de173842d0226149c0c8825b827e096c31b85e89f1f108c1ab4e49886e09f47244f8d8996122a7c5c4fd09151ab610a83c90d593e266fa85dd000922d60a488b49f0f02241c14f85807637a27c1c4fb08320f927c0c21509cd19ee25b8089073e0e0a2fdc67b0bf53b767048edc888711442a984428a7f09f421b853e9eff13fc2a54f7d811e038273ac10f04e239d40ba4f7b83e239da77bc39d1ebe3bda7bcc4991eef127c6354f7586aa0d641ad84031e8d3bfe77f866c9ccf07540c5495f8942129c24d8d6c924301f473348a582fa06040bd884f00c6229204cc17d030201dc04c491f92be24840d4891e92bf069c0d7895e92af259c11e89569d4f03ac75380ec9ee708840774f7180f616d27acc1d71eb2072a7b7c0810b69380e701818e9edb0b241224e2789f212d42b645d58baa07320f2c1e5087e389a7b5c5ad0bbe37b4084814f04613cc600f8f309ed30cac3288dfd1ec90dfe1ce837e86eb3d941ba832c9ecf11947464f6587de0f4a7b1c1d51bea063c2ef860e9ec300b46ea4e959d2a3d7e22f83829ebb101c1288dfa9eb7068c0344f5980061a727abc23b0d3b1a741184f55847608c27a9c2e902e53d4615f85729e9f3c1c319404d8bc2194c2d88107009a0caa0f2c43f07a9078e0f1830f03c938de01f83ab1c6e16aa7a6c0bb05ca05d21c5c389071611da7a5c27d0a793d2621f83d29e8f0f44700ce010655145616685149e8b022c1d983809e8712e47114f418bc6195279fc36f06ad2ae655c8f3f075a0ebc6784f3f9a0a0eac67b4f3d8a062d2a55ccabf156e0ea455c4f3b843603440754f3986ba0ca279bc45d06b13cd621d8e849e6733d41af8cea8b87170c32a4f3186be0ca2708c43b1c213cbe22f846507c93cb62258e8c8c87190c0d94e1186f638441ea4f2b8c9e38de32f8e369e53087c16183129e4b3c941964f2780fa16d2792ce0107a53c8e10e84ee9dcb0e347724f21810e038c0168e59015e3c7e16781669e3b0a142a54f1b851e152a2fec45b0d6a17f42ba829d02c53c6609381429db7083c2734e9587363b6a2c2c2d109a216122e7c291028d0aa62118358854f0e8474a40c98076173c2f280c91b9a048a125c2a7060e0aa2124c24b061a092278bccd5073e28ba78ac6a707a53c4e31a82309c8300ac720832a9e230ba42c94f0f85d218a2786c6ab0b253bd6071806a8ceb0dec1d38ef506b1155e33a86210396130c2ab4f0b853a0732784c251045d3c1e329832a9e0b106c1f24e59805a3962781c0271de13c0621e83d29dff197c77ec08306f53bee01583289df337b4117485d887e21722eac5d501913bde044839d07011afe04186be9deb100c1ea4ef380560cb2778c243031937963318de49ddf38240e64eed87663b7a75bc07b0b610f3e75b83ce9dd71ddc3be84dd0eb93ba63db84db0f613b9e1c38ee5810a0dda2d3c1d50c16169a771c6950d893b8625a85629dbf12dc044839f07013b7603b81c89db712dc1c0406780ce0a340a34ed985e63b5e14182609dab036406a821b01dd39de14b8e769da70d6c1ab4ed18d6a1902767c01b131d3b361c6832d06f20f9c21c83e29d9703c45a44e57806a395a764c2971a353b1e1f383dc9d8b0a842b64ec385820a82760c3a71c613afe70481c89d770fb42854e8b9d76193c32f8377074e3a2c1ac468b8d16164a75ec65f06f13aee192835b06ae3a2e2018e8a9d730f4475bc35b08060d5a75ac2971c293ace00f899c9cb7127472d4eb1932a0a5c4d74eaf8b563a2432f86a28c9b19341184ead84663aae6f685ac816f006c01489a0816702dc00380b29d53376c0c54ea7805a01ba752c29704653a8e12a82329d43125c6d04e9f83963a76318823084d30d9c1ab426584d20c241324e9b87ee0cea737ce6f06593a6601485b49d2f1894329866306521a8e35183769d2b00c419c4e93892e325a748c49106713a3e004833c9d1b13f41f24e5b894a396a745c3d10cda19ac32f8ddf06ee1a8c1924a1583b22852744ce6f06513a1e01a801b0b593a161bd8e839c220f4a740c3f107a139fe11d8ded0461)) (q (ReplayFast.packedGroup 6 0x12646c343439d1216d41a1409d8042285a01fc03f1ef101d6631848d18bd00fe03a85cd007e03c47c4403f807e0f5403a85cd13ea075403b8023072a11e40078bbf1e8e057430885cb013a0e1c80b83828b9b0e5403a803f047a1734078869d0046075404d818f008a183c6f68def052e2be234ec23d09fe27cc01382971bde380c316869d091e27dc4fc89fb87ea3f5a2e6c395047a0f54600802303aa026c0c7860f1bda37bc14b804517550e5603a83d5007e27ec4fa802300ee07544fe80f115f62d2c248848d02ba2d1459e8b47072a3ce42e6809c93fb0f547cc89fb80ea00fc4fd8a0101e227f451a8a058046075414b8f56940334f44fdc07507aa00ac4fd81d5140203c411d818f0c22183c3298ded04620a5c6eb8f39160928060ea802b0476063c308860f0ca637b4118829717e23ce45f9848d17ed27ee03a83d5007e292203ac0752055171668c848d1a3901d6021803f00ea171411e809b093227ea04dc0230135171603a823d0086042c01f802b1f5a026c2e28499206517163198f091401026e03b81d51bb101d6021803f0136171424c80748b8b17145028081004e3fa2502ca0d092228122e2c6110c6640945048491091a28fa04dc4990086171401580771fd2026c0ea86252042411204dc02b03aa01dc6ec823701351716015803f09322bf430885c5208712345284afd82163fa40409032946b2c2c2488afc93eb28d407889f498030f5401f90429493126452480f113f101d6011823b208e12442478c011b6e01d40edc1db1bb1411e011902703b6376403a8bd09a7b0f5424c8da3092234f2822cc01091a2ff2821c499149127f64fe849113ed0f561ea902b893e126468d4f8989322d127acc2431a453d1e0ea8dd296ff0d3c2da8fd0960f01d41218f8894ab3fa414b902a869f0d3c1a48f46948710e41c143d587aa3de2505c10b01e52826504848f140a3ea45214a0994163ea452a49fb947a2824248848f052e29445268def047a3d621eac3d5004600fc24f8499149d1a765bf8b0713f608f414b81d50d3937c66f88230a0832ccc2468b369baf2c1c2468b0a87ab3fdc0408499093e129c01f8479001e3cc46ff85b1069e0f5421c8383070e020479885cb149e07546eb5033960a282403b8fe89e633cc43088a2903aa063c11e8ccc9e63184424685c503aa40ca2e2d0251499026e34686110932127c25385b5000a19542e281db072a062c2638efb1e62026c1088dc7036a40fe30d869a9e730e5479c503d9eca3dec7794ffd87de3f4201fc03f09223ff20c4c60b031140ee0ac85f70c6540e614b88d4a06f18cc1184557853a155a469c3f511a540d67558f08984b009c61250338476063a469c23f11a540c61c38f629f9b127c6d44f99893e344201fcf79093200fa34bc0271f3100fe19f8697007e3f34222800f08f20ed41c2403f807e40527cec4a7093e332a34bc6971f393afe00e8ebea05f08ec45a403f8932129c0158c870932129c11d8bad007e40b63198f4ea05718940e550298c4a248275bc2971e2500fe01f8eb6a04f35242468d4499df2f5c14b8cee8d2f11e477b8696a037009c80d5025804e08ec73446978d2e40527acc6311eb1408e24890149f0f08fc7a7469788f21a5c7c3800f202d408614b81ca9fef127c24c8bfe8d2f0e1c19f8ff7007e127c24c8f790d2e00ac744807b17fd407e09d81069fef3f347bc83b500563fda34bc3470d2d40661ae89a49ffb3ff480c501d985606ac608501b84763eba80cc4791f0e003c23c901788be0e02765cecb1a214056253849f1931404e667849519b9404661d848f18d1403e1f68f68a01b04546fd500b847e041a358c6350d6140268048fcc9ed716d47b5867307a540267fe8f20a00f3c8477a833106d13bd607180091de9401624c8b528cdf10f4041866e9deb3bd47cdcf9b00d9400e24c89a4a003009c12183f5020e3d047794d3f893e34fa7ffc49d1b493e7624f8da09d7f00d46ed8e4a96b712545ad45c3805606bc01a813d06c63e742e180589af3010475f4d719ae212546bc4ebf83e23afa7fec39d073e124a7b1c009001e090c7b14e59839e39627fbc3ef1fed3fee6238ff9892a312a7fbc00f08f23af61c2838108720e1c792464f9d7a193a056c16701591a8e32986630d463bea7fac6531bfe3ae675c832a9fe7106c1ab4fbb894a3eea7f8c38d1d5d3fbe111822901613fb622e83849fd7075c0408dd89fd3010c2d84fe78582091a7ebc02b1fad3c3e0bd8f0e9107220c77e490b87623b7a46aceab04610dde1af8e88868719941a18376916b0a5c70148b3858e3862451c8b3116a228c0a788d4916b054445a48b39166242c0a588cc9e9f0a5c1184a7988ca0e12482c29711a73d3c118488b920a232c088888a911f29ec54083a914f121fe43f88d3021e223a530ca61052e296a43fc119022621fa577caef093a125c5754aef95de125457a4fe59576125c5614fe3843603b2560c24304762b027f0c21b03fd3f7e0c68ef99df2183a0adc15b01693f767a78dee9fb710f435f83d306b638027ecc495157d3f5e3058ddf0c8e063419584b30a11397672e850a9fab10f414b8df89fa710f41bc44ab8056182c6ef84ab1e053f4601486730caa0f441a3832a9f9f129457a4fc59f8a2ab27e6cfcb0942127c5514fcb955a129c5694fc99f7e) (q (ReplayFast.packedGroup 6 0x74e01581d303ee0b660208fac83ef074c11e803f052e0fd450b8ca483a7074c01582d903ee1316020903485b313fc01f8077010a0fd45038bd917ba40242e1899883ef00fc5d341d3805600fc01d807d0b6218cc7848fad174d06b63088e6882b7056c0d685c50936396464441ad9ef602040d6802b136e075c51a41ad936e35e4517815b00563c5c1c686a30c22189434681d703a6062c0c781cb0392131c2628959035a090416c84e303ed3c5e78b815b19053c5e6bc8a2f02b6411c7ec89b69af3056c7bd802b007e33d404081d7146a3202517c15b145e171424d815b1af239662468c8c9af3056c5178c88996f0e9c653c1f30ba128be4db802b02b6125481449b782b600ac6bc415b9ef6056c0408251008200ac2d88633047608b614b822c82b73dec653815b1e2e283483c823b208e32dc041906b136e12344dd8297046200ac319862d0d46182c1c3838f031e396451749b7941a056c83c9047196e020c835823b136e0a5c83186a3206d418e1c3838f20c541e6555848d155d2bb6574848d15d93c5e6558f7a94870e34351415b80560024007803b00f605bc83c823b1bb2073c5218cb71e2e123414b809b1d5e37dc0ad8a2e9e2f00ac6ec81cf0012003c14b809b1d5e37dc0ad8a2a948701ec01585b10c4a16b42fa8479001e41fc24682970136056478b8a42a0ff01ec669829720fb07cc0e6415b870e056a83dc60b2049329e7bd803f194e32ae015902e994f32ac2468ca6a0f301ec015803b0b62189462f50779ad612346b75075883a0edc1ac507389363e22838c4a109363682835c6a9035e359630886969ac735942468d629afb41ac6be904715c141be01d85b0997b32f4836c495198141ae2468d81208e2b92688c4951a2141a61ad86bea0cf306424a8c1c895712ac7b18a28a0cb125466d503ba07608ca1bac0030ca637fc1ba5031a06230aa831cf211455418618581e08c9f193c196505f8942126c6da505d892a334a441c43d0ce61994342840311053bfe21e8eff1ec930162508c04a0b716d47445059a0aa346265bccb7091a32ca82bcc73091a125463b4c73892a31ca82ac4951a41414e5cd8495172d414662a84a11829413e250849b1b0d413665a84951961412e2508be897ef32442508d2a97cf2fdc5f34dc98ce61954737832b070e0d6c1c1835708723722814c03b185e322c0eb807d1f9b16c48144f7b9f9a126c7bd5049a09240ae24d902aa093346c2508c869a4f409c5e043cf9a3a12546934325871a10f45b1865d0cc2377c6fe83cf0649411e23c903d801e2dfa802c38d200940ce8118cf4a0631254617502b892a322a813c4951789408e24a8cf6a043112479c4a35808228d26bccbc1185602040eb8d1b1af2321a80bc4a11821405664184a11a0940160428e8a9fd3056408c82329fa717d40ac4fcd975a3e262508bfe9ef712545d84f79894231aa7bbc2971b953d3e7a784951eaf126c65a4f4f99623d062508d869e730ec41c24f3792be3c1a798c4a1149d34f63298dff1a7a0cb2783cc6919493aa65f28bdc9d1319cc32a8eb89c070fbc0148ff49baf041c08983d098c734346318c6a9b13125c63c4d85933a12844d34d3f801e194c6ff903c9a7b3dec1e94d1380763dc2687cb7f152d343624a849b183931a624a849b1951300623c800f16fe2a4c01d816f03e630042ea4c638942306262fc1d7141130061d38f3697ef12545f44bf3892a2e6a5f8c03b1e4d2f9624a8bde97330f2c5054b7f87663cda5b1c0831fa52d1e5a380f11a1d2d161f883d294ab2d2c0788d12807f00fc8154a3583523aa24fbcbbf01e22bea1a1cd0d01e22d12021c3a919d900fe7bc8043146a00fc1a1848f16c603c47e64343807e010c1a1900501e234fa34ec49b1b3d00fe11d8a5507e200fc7ea8b7f091e28d44fb403f96fe123c51a803f0d392dfe52a83f104760d0c01f849917a23f5469a4a55946a29525b1c49916e928d651a8b1f1fed2cf624c8b3096172fdc0788b0a8087010c59e848f094e12646644b3d86864052591c4991f3929561a18499072b409c248848f1b6d010e51a823d072a010c0138a54963f075c57ec297141218c46f74a5583ae02146ec4a3589320d0c24f90231b750d0e24c83431eed2806634848d18d90d2662880f116310d1662e80f116390d0e01f8a0106860d1451a8349093229221a4c29700560fd47d68def0c660d247834a4993ea03c451fcb75091a2de251aca010686126450ccbf101e22c1250bcdef1fae18b24f9c9f301e235f42468d80868b00ac0eb90250c22183430586530cc618845048a17010a0e3477283450009285e5f280f11601040e0be817f020528260409020868708ec0158a09010a3fa43198f4f06852836664848d19990d0e24c8043005608ec50480851bb2075c00285dd1fd218cc308904507ea3c241a190311e612826021802b007e28245068fad0932183a506c03f14192826015803f03ae2824506c49917cd0d161a283289413020452a4a01893200ac1f78a01005608ec1f7803f17ce02047b58045196128060428b7e93fb02145f349f789322ff203ac07501e227dc2468b2293f32e642468b9c93ef317c0788b1e93eb367c2468da293e72d8c2468b668d3b12646c2460f9b0a12346c445cd87da3c022e5cdf51e820cb21eac02b004a28621cac03f093e) (ReplayFast.packedGroup 6 0x12746104a49892a3062091c5e7024526b614c89ac945f12545144a19892a321a4f9cbad092e2ed24a2cc2109e6307a484c03d1e4e27b2469c4a5170923462ca864182ea17f62de86c88be300a41f78f748b97129463c4575894a2ec22b4c299176d142e24e8bc887ff128424e8bb4822b056408a82328693127465c4325995e3b941c685ca84fb12e4810427b871a020c2b441d38536234a0d6cb0d04a22ed20afc4b91f1504361d68ca6820f108c20c80f2809b2d6c5ac404b807e012c0268bdd007e012c5f2804d809600fc0268cf5009a00fc0259022809b012c086803f009a03c4083815f20ee0fd411f8d6101020a5c7ea839682bf00a4817804b007e311a083c04d01e2012c01f847902be06b411d81d307de041c69f902c820f041c7ea8d59091a356a0e9c23b1ac60fd4083cfd7020d06b602680f10096043401f8c45035a0dc4624848d01020a5c1cb8c4c835b0fbc025803f1892310c2468fd502c308fc626415f805240bc01f804b1ff10136025810d007e01345ac41078c5a3ea2026c03f021a2d6c025c04d009617c45e0404b81020c942f881d307de06b4078827d00560134086831d0b8a13fc121850b04920ffc4f68e0320b6178c3508109020e37d475d850902c2057c13d804b086e04fc2f586b50bfa15d4484854d04950c962f881d307de01341928641208e0d2455d803d190d19060268d008be3013481545c3892a2cd2285c27d00563bc430989ec89532d942508b2c869309f40158479001e16d46e44345807a3f321a1c49d169909f6026903083a706b4078804d021a0d0c0268d10835b013408681ad1c4a0d0a0d6ce25009a043424a8eca82071254584404d809a0434014827d0476074c1f789ed1c06178c30986350d42040c08481070d2e063c118822f056209c410582d7035a409482285090a163d1c2d185fd0c8106b635081a9035e06b44a28e49175e14242468bb284fb01345cb804d17e5074e026810d1432125403acb0901e22fd2026c3490106043401f8029052e01d41fa823f046218cc31685e10ca601343238107065a0cac284827d086a04fc1c484a90be101d62e18029021a01d411d88b51492126c0e980f1208101d62e1810d068a01d22e1c34900520fbc7ed44ab874e3bfa1a2c0290692020c1c68569095603c42118345064b0fbc1924345821a170c1a244ab869200a4041838d0ad2043458e80f30832125c5924349869204340408297072e12ac4f68635046208ec468439780520fd411f82310c6618b42f08653009a191c6fa810702120cac196850902c210d41e0839689570a5c0408029069204344f98075208e08ec2558a2f091a08c431985b1007a2cdc0788cc2945f04341a489f3208e12ac03a823b052e020401482310c6618bc2d88621007a41fa255cd7d01e229bc2468a6a872f09f409f83970cce17ba1a4c349095628bc539c9ed1467184c8124a2f93da00a4833904713f23f0a255c029205e04341a2899901e212aa50bce091c150d260148348940f067c2d84349821a0d244f68613140e409460a4a0793da16dc24d8c5f18a50d26817834893f300f47b849ed805226de1f78e8893331254590496d892e25b2351c49b1ef1056e1288e62821b0434020815b007e00a43518b91184e256604082970d4b094475646a382b61a8c03e8081010a2e4c8238a728d4704344cc8251005201040ad85b10c6639844ac8999021a010401485b102b61a943518625052e382c6e58c55208e2a5a4accea513f11a960428ff0821b056c01f8ffb0d4a0214505815b12b22e346088c1b052e12341248c1f07ea08fc086823091a3415c500410d805218cc31a85e10b623b4c08383d7021a11a4468499982b640c24acc15b0d4a0214014838d0ad2282c20c895918de25b624e8c6a92b3282c0ad86a5071a02140148569083212546c4490ba0ba3322352c6a502b600fc23c800f121625646138b7f151525660ad803f1ff6056c23c800f16fe29cc6878297092a3002485c15b20a11a960ad803b00fa2e346088297005230742d881f31b9d1a8e0ad90528d1b419466645cb874e1a922e1c49718c9131e630849518b912ae24a8c608927126c6bd42d983ae07220e9ccc3091a32fa0adc15b03a60b6424980410102170a249c4c705b2074c0ad802b0926020c12183f50b8600d42e58fc9144626bc07184ab070e3c822e5c38f0b9512ae1fa8243005600248008e4302763d6a249c4c709560b640e9815b09fe0c7412183f51906411c73b89ed1216124a2e1c3f500562c1c1fa8243005600242d885b5000a39bc30886550bba0e1c778832b020e3d8c0d1835b027604f42e144c785b2074c0ad802b0076344c03d8655098e00ac00285dd0b621844004824307ea2c1c7788e6f0656041c0d181a7070e0d6c09d8f630b8701bc4b644c7807600ac16c807b000a17742d886111a2619540e9815b0012090c1fa8ef10656041c0d1835b027604f403789ae89570b640e9815b098e020425544c782b6074c01f83f504860b64085803b006a2adc4e18e77200e28ca255c3f5005600fc5838e6f0b62001451983870c2217747b142d983a6349a0fbcd111781074e0ad802b1ef60b647bd80811ef6056c0e9823d005607dc01d82971bde18cc31685e10c163f240c7904703aa131c351838707ea12aa263c23d13f632c20fbc02b1f59)))) (q (q (ReplayFast.packedGroup 6 0x66c62c8327207a2a0c54d419b852e02041f78029087a1a3c3378f65033638ca484c4b518f231f44848dca96df01ec14d869c96c7127466f4b0b80de01ac11281ba960f31e424a8c6e960b125c6384ae983e601f47774ae5853200ec03e89f39d563a8a2a9c10313e6154c8334ae187de00a475e4a998af2146a0fac16f03ea22fa541c03d1e4d0f46252849b15050c9e1f78029001e19cc32a8f6507a210e4201838306ae0e1c1ad83269213242431240c982de0322541c4a11b791a3e21e82970d1e37346fd4a7f847608bc31a89ec940f12846df495982de05624a2c43d1d062d8a484cdff1e9124166f786351d1123fe338849b1b7d1a9631a88828d3b0104352468980822562338ccdf092a3342329c5f31bda3fa2328c3ed1d110fd61c78e8a8207282c08141d387da3ae2081c0290ce219447c7835b0206074c025801500261a2424584f909e61a7414d88ff047608c4319862d0ca6182c195869707ea06a46d148ff99860fd47ee469d86b6331c6d8823b07ea39040d48da68d1319c432882a9074e040c0e981f711fe1a743448905096e0ecc53f4905853608ec11886330cc6378c2494689853632fc25b823b195e08c43448de28d3b1a7466348ff896a36a42508cbe8ce3040c5ee4651820619365838b6e8207074c081855384762faa1cbc6710821040e009804b002a040c24584f309f2074c3268f8f06b6154c1cb835b181a0fb411e8e410352300a2a9cbb30aa62eda326cb0f072f08ec602410383a607dc326810301e60aa41cb8651096e126c11d83ef1f2a36e2328c3a702061934328868184760fbc7ca46519dfe27da1cbc0f305520e9c0e981030c9a07dc47f8bf11891040e3268397096e040c3288d01055119462508b9082070e5c25b864d02060aa45db83a71a1e2ea2081c103160919360fb804b002a004c7a184b5072e19344a282a9074e32c2326c1f716660aa41d38eff19650e5e0fb823b13da184c31a8697045e065c5d741d383a607dc02580150026329c1548f8f074e0d6c3288681091613e4279864d120a24241b8903d05363114040839715c924166d8823f07ea2412326cbfb161608fc1fa832b05321932340c651194e0aa40e981f70d02281c25b83b31b5629fe6228ae0940f074c65382a9074e19443408bf3140e1a72484c29b010224241cb8d80940f3d3c484cde30cca16dc5be469d894236ba340c65103a607dc25a869c8ca3329c7c7835b05520e9c0e9804b002a004c53f848b09f213cc574903d0d02194421f8c4d1eca19cc4fc8a988ca30fbc503823f13da0cac2f186350ca204241188dfd029e3d92340d03d12122a0c2a9c3ef047e27b419586350ca208c46fe86811eca154c75d4a83988a2a0a484c909150d2ba65748cd9087e0fbc7b28f950cda08fc32f8de318ad336677f8d9b047e2fae75b89ec95d32ba466c8beb047e301614c8f1313d92ba65f78c0d047e27b40428fb494ff329c15481d303ee301468884b70766126c53f83ef1a4e3d2433989f915d1349e2508dc094ff301c6228a7e9a23074c6538c0505520e9c24d8d0107de3bfc4fb829b1e9219b43108dcb1b0d34061d38d012096343e21d80851cfa3d92680c4a1181533661f7843b1ed1301615483a703ee012c00a80131e8612d460281f719633bfc2508d8e9957005400984f91c39173683485cc994f074c621c49b1885311601e829900fa285a621c4a116ed2df631a8085053216d4119819b039929de2db8882928b12845be41d394ee074c6218c45182e0aa428e81f7009600540098c4911fe122c1f78cd11f2a08fc4a24c4d887e403a47fc3b3096e0df466c8cd31556092c0fe829703e610fc47f4c49874e3bfc6584c4583a62eb2621c1d3166117361f68e010b99074e53b804b002a004c7bd85c305523e3c1d3835b17e2122c2798c43198e074c6614c4387de0cac24a865119be37f47a44c01887a32ea5f8d06d17e23bfc7a74bf183ee12dc82e4b9196ca2e1c04285f187de17c421d83a71d0929de0fb804b002a004c27c848b096a3324009804b002a13e424584b503ee4172539c18b03260722521c1f103ae02040e441f783ee4122519c0811e150d261a484a1094a36521a4c349196907de0fb8cab18c527de2508d968aeb2e441c6cea11b5907de539857503ee2f1428583cb13ee318c0158419071a0d6432a83b317e229da2bac1f714e6318c519865507fe0e36631802b00960054009841909f60d641ab848b06b60df4763832a83ef318c0fb8bbd071a2e8a1ffc3ff0aea30220fbcc63047607dc078802b1486300460c81d70d3d306612a81ac9803318c0fb8c0114661952521c1f701e20f2c5218b009803318c015841909f60d641ab835b06560f9c22f83dc94e7282c5398bdc97e7128403a4b91892a3ffa539ca7320912d6e69484971a350c961288255198907de5c881f717220c945ad8be8864b2e441924be59df21a5a192cc63005628cc3328655071a0c924e6c4a113992f7603a84a11755290e4fb8c63010a4094521861097230fbc5399005177929ce5398c6296b712546bd4b0987660d62583c49516d9048e03d803b02de048c2d6462b83ae02043154abb892a333a503c4a11b8519260eb8c5f01020a5c3128a070c910d1603e8344871b075c015838d010a3a5c7574ab780f600ec0b78fd30b5929be235853294d7) (q (ReplayFast.packedGroup 6 0x251c4938953010207544318099010e078c2e485c705a20b2425d85df0b5621dc43381050326011c3598454813f05f40bf805b030221140bd885f019a219406b8863038221a417a80e503fe0c4c163846301c6098c04f824b08de13e477041ff82fa05fc02d8181108a05ec42f80cd10ca035c43181c110d20c3470c40d782fa05fc0c0805b108a038c0ff830d01ad07fe0be817f00b605ec42f82f503022114072831305860b44071826303c605f40bf817b10be060442280cf10de0334432846308de389c43c8bd709c225aa06bc31103bd016e02d8164813f070c4aa81d51255016e02d8fa3005a016c17a809f01c601a423680d7043207ea04fc05b03fe314404f80a501ce00b417a817f02f204b410082cb0642343c37981c10ded0c8637a81c10df10b2e37f8701002d07fe016805b05ea05fc0c08c0100d221247c9884b0382314442641c586060c0425883c7207e06da043c22103bd016e043805b02ca038c06982f302ce0c3c0fd41c383ae0764492408780b6021c0b2405b908e214c031806100b63c7c0b2808f013e039c05381c503860c1c0b341dd8e861d1400b41c3850623a423a830302f6093418982d3059607fc0e181c10e861d1446d88d9117223740ee88cc83ff0a0c0bd87370e72005c092825e838b214c0b280e71e3e05ec0b38307059607140ff88ba838b214c0b2884701ce059c183828311d205ec19081ff038a2302190c84710a6018402d8165014e039c04f808f00c611d4181817b049a0c1c16981ff0e7a231446188b70e7622f446481dd802e060c0ee8125125a24ec1908bde90a706040bd885318a2216a42ac2c50541214e78f817b030221540e088571f26214c0b382cb12862162423c17f030205ec423887b059e02940b5487b830205ec0bf884710f6314444081c110fa0bcc7f049438306250c14b894e9a23029c0b54d0f81c6039c6874c0180d20a046004d0f85ea05e40968f909977029c1d24bdf80762f7a0aac43d02a932be0c18b9298b70b2c1224c01859e0c4c10f8c0098a30b1470c4c01844201a25efce6517bd2f5e0bf817d10e621dc2a7887893ef0b940b948e384fe238a445c9f7197521fe43f888a92b301ec4ac4bcf94fa2b5c2208ae6972b2e545e6cbcd087a10fc69d4bcd9a8611046994b9597ae2f3c21d8bcc972730045d08b9508762e4a600cc5b088210fc6284bab99be2ec42208cb497532ea46638bab088232ba5d4cc01087e10ec5d44c0198022eda680c2ad04ea18fa66cc22901d5330e27b83e2997f0bcc10e83129967135c26982d10b0532c627b83f707c1329e28b82cd04890de603c838f06f13286235838498e30a442a44c6988ce15b262bc45d07c531363de87c306821f22624c1ef03e63302606c1d5068906861288041034130161708e748d5b1694356415f8632057a601c4b91ecd2fc62538bf097e712646344209877a08224b8c4b71d2921760f78a968c2b12844bf41a180fa16a40ad861503de06840c183448237046c24c8f9d02351af618b8dd48d63126c4b8468983de385208dc02902350fb64d9849b13b5046e1f6811b1e9d1a1624a849719b919b63588cce8ca70b0c15045f38af2158a08dc297087a020c08d8fbd0b56194c2d6411b887a020c34481590be618bc336823302361a12344c11720191a0624686bc87db0fb4344868110ba404c204825502462bba42ed0130812095442e86b1029a12e460246b1893a332a340c68918060fb634490670d0211e479b814d0d123f24040829707da00ec2d58621039a317c0f98cdb091a334a340c3190d022fcc7a184b90d623f2468989ec8d031a243408670980b125466f4bf38d123c1a5f4c297046218bc3108a0896ff10f46ce4ae189423712482cddb1c510fb61f682971209246e0418eb482b701040ad46b180222dfa2abc4650a710d3e18c8e44865b1284611414d81162dfa00ac015029a0cb47fe83ef00520d3c24f8be90b690cb635880151d51053600a832d180a0532196c32d002a2b820a6c4a3093e302200ac5570d6240cc2ab80150d623fea00ac01504760fbc0148ffd0bc618d40848231029a246a00ac23b17e60fbc014832d0d62012c00a80131892129460684b50c923f546ac4c499faa3282606cfd51c4635725f9c23b07de00a419684b917e640b2602c32d009600540098f4295c31ac4025801500263d0c5704c03995212746564bf3801e34f2082c17d02fe04125efc17b02fe0472196cbdf065a3fda5f5c22709e12f7e358832d1d512b865f0849d17bd155e1f780290aad0cb6014832d07de155e2ab8fd092370d3c7b5432d865a1ac46b8432d865a10fc01483ef1eca19cc2abc34f1edd0cb621f86b100520fbc7b2866d0cd6377c5f5832d123612542ab491b853a092c21f83ef07960c74570844d07f6246a570c43f1eca00a41f7866b1bbe0cb41c3800f096e3d7c5704bf1894212946bb4beb8d6233d43408c4697d302145f445579ae602042ab4bdd96ba127c5c24bb3887e357a358c3cb0d612ebe2bc84d297232c9424e8b2096fb12746174a8389422a7a2bac1030ae9242624e8c8e8aeb07dc2ba8d188d63040c824457583ee41522acc6b10ab1066e03f85b08207066c08185748aa7369424a8dac8337154c081819b0d1f08ec4f686130c6a0c9e7d88696833712941f7802903ee31d45cf82971212) (ReplayFast.packedGroup 6 0x1c24439c0f50e5521c643586930e3d21ae07b86930df5219623481330849218614a8297053217f60b885fd0b2121662d282130c7d141628282790a79105e20b8859082e117c235846d08ca2184432801310d621c409c884c90e31224009848504ca04d442d828304c20bac3d0856d052e0a646074865802621945a6886f827221b609a886985d63b5a430c41708ca11b4235845f074e042c020826510c221ac4348ac310ca0a4c0fe85d50f5a04643cf486b83de07c457a4861882e21661db8bf0882f12240098863082e0d64430886b08c605dc1f2826510b209443ef87db0fc221b45f0843d1acd21b620383a91b592166431886b02ee105c1ac885890d7105c1ac88630022036442d8bdd082e004443180d910b609940f380d50436218405c808504a21d0470a82db052e0a640b986070d8e16443f582fb03f5218620b835910cd105e431801108ba11a423380d501b2086c0f3841710d22184432c489090a15b44324869821609940428489090a09443f087410fd63854149855502a215b460744178022218c23480d901aa086c233845d0912121420b88610ad9219e2538cfa882f1174125886710ca2e2c6078417052e36cc21e87f690cf117438b8865161a0a6420b87f708762fe2431c1fd10c5219669787171791218e43184a710ce2b545618af5083e07c4432486790c6129c0f787a9075a35dc694841f10cb213413282510f3d218e253835915aa07bc0fe87a9075a35da430c2ed03f5217e1d0833c90b7004c09a8ed9027121662538b5c90af1224009832090a712240098413109f0d941ac484d9672126c5bd484b83aa008c76e48498092013c424418f805638e40c74849837a1d7a349c0ff0d25211e244847f04920a2465348458026002c00887f7029607721b5c36b095a211c4d089a306ba2112423c4ad0356304c1b18845901212bc40344ad8eee1de425687668e8b200427087a08e7b08fc5ce405f80be30cc14b8ba0815f002c00881e3058602ba39cc30b05411c5e220829d0fed02be057822103c11c0663f84a119d91bfe11d8bc68df303dc37d46f58586077a376c28d0016004405a80af043e01840dc46998476090c68e469381f21baa267c2d1099e088c0f0469184763d6233ac30f0541198e121829d0f75196e10b81fa8c7b07545154619844613ba2e9ca2f145917262e48d25053a2f0a2e4c299052e301a2e3c5c714720a5c50845c7853a0a6450140938122024c3c4453185420b2a275c54d054511d64da89e704a62722239c047123e252c0d5891c88ab0b4c0b343c7878e267c11f89a8878f08ec12189ce86ef27944d2823d13910d9622f83e486a72fec14c8bbe868f12e40a6432198ae0f82181c47b06033c1420d82fd88be0d62164c0a91ee5099e09a8283028d098e1b38ff283ff09243dd41c989fa0f720e2c39b096e134a0e1c29d12b106d62208ab68327075457e415383de1dfa098c1d5039104b625a83151c2504ae2d88d64824b075432d4105870e3792073c48f09b1039611d8be481af37bc00e8eaa819f033c48b811111ad033e089810f11bd032e01c8376814737fc3318674805f0da41b6802f1ca502865528aad07522a8a02fc29d05322e3a02ec3fb1d220ff202dc05b17b22ecc6aa405b80b635a42208bda80b710f421d8be2808f011c1418f1900ba016c0be818102f6213c072805f05e607ea02fc17b02fa016c024804700ba22940c0884f00c2227402f88ab01ca13ba02fc17d02f6228418183010962017c0ca81b480bf12c430b86930412371c45384dd08d622b202ec04700b611d4181817d030205ec024805d00be213c452806119b2227445584b10142229c0758f3b0442228444f80a30c2e1a4c6e384eb03e6076449140a386060c040da81b703de075449140a1896206040bd817d109e11d423980a1115a0bdc05182091fc22282051c2f705061a6431e8365068222a4095853104cd0286258847506060c0417e84db09d21a4434d86ab0c36165425281b4813311d418182fd09b613a4771859280bb0264236804700b605f40c0817b109e229403080e7113a017425884ef115501760be805b02f6011c0c0884f00c2227407388a500ba0124050817d02f6227423a847306060c040da86190c7a0d1c1b2405d8132011c02d817d02f6017423288a8814308040ca88a0813302640be817b00b6011c02e8e551151027e0f789608133100c1ac804700b605f40bd805f114a229c1a08933008e016c0bd817d01321c5438b802d049a027c01d893d024a005c4a389630112246c4b4409f830205ec0be809900fa031c2e985f5128e258c14b8152813307bc4ad405f808e017617a812702f1011e02d817f02fa05ec42f82f5008e05e402d804702fa05fc0bd885f00ba1bac0c088450dda04b400b805f10c6088405080ea80bf05fc0be805b008e0604422805f01d60c3c10d886503823864434405f82fa05fc0c0805b108a1bac376817b10be04b4023805d002e01c412680a3011221b4231846d10e621bc1b989351292017c75a896480bf07bc4ae405d82fa05fc0c08845009200b402e805f19b2218443588750962026443181c3038a07544944099844203aa023c17d02fe016c3758181108a05ec42f86ed009202e407180cd019e032c432886f013e042c0968131002e21c400c805d00be218443583530682))) (q (ReplayFast.packedGroup 6 0x26aa251c23b13390aee242801107f60cbc1c0836d05921224242835908ba11a4233841f0ac60a8c15d826f0faa043c3a1443580ba03442a0828f05160a141aa84a30fae1d9c159843508ea14c40d4899e8947128c02a80510da1128e1aa84350a62274425189c28a6311dc11d84a7134511de3dc875f08ea094c0d489aa886b0d544de84a313650fb64d1901913410b26321899e8577203c14b84350352266a159c04f00aa1b72137c993131a1c5c4c0405d81a2004c0058011051e0a2c1428291061a0c2402e82c906aa09bc15987030dfa1bec37882bb045614c21e1c4670ac50aee3c087d10c850ace068805d051e0a2c1428291061a0c4418482bb03c2077c05280a910220a8c159851110ad0ace25d82c904de0d54009847f090a134c30480b90566117409b83c301ea1ef462683ec87870d5439287d907d90ace244801307ca11a41e1847701ea1c8c39782b30e29204623f84850af213bc26942bb861a0c2415082ba901f0a644df48058fa227044e1835d13911f46799836106c633923c0c99f184e0d8461547219356094c4ce4643935e06a44e44435935a267a15dc0d100ba0b24147828b050a0c340b382bb0e4a1c7c38c87210e461c6c02a822b0306267a15dc17f01a20174164828f05160a1413582bb01ea03dc3dc875f0f861eec3de87810f8a082c16b8435077614443e885a108b618a2164c85306d909be005847f1d35033e0a48afa814f1d740c1877e80bb03442a0848900221214147828b050a0a4418683110612017416480ef01da029c067842506b20db4321846308de03341c282a10ada21dc07a826e90070d0402d46458ec601543eb426f8f721d7c3de879d00aa09ba321c0d106120c4407680110bd1109600885ea819f122400884850df61bc43798183019e119c22e83850e1a0a842b68b92819f1c1c37e801306b204dc385836d0e060d046278b1704aa309a02ec0d10a82004c005847f051e0a2c1428291061a190c19c835500ba033c2348137084a1bf437d87030e0a1c243858707063e0d0443d8b4f04a23392212c35508fe002c19c8013026e10941f688030f790fb6402881300aa0fb2212cc4d100620443ec816b014a203c212864510271d8c08987728c8b01540c19002884b1e341a08792819f0d5423f800b0672004c09984250c8a05ac05286eb0e56033c626880f100703e4401480f90260d043b6880f0f19204e3b98793101f01540c18982819f10943958805019d1cae40987df021e1d3a375c01302660d5423f800b06721bf438187050e121c2c38386ef063e0d0408c8b4e8c8b19141aa80130266109423f800b06721cac067880510fe204c40786ea902704440898740900b2d3c5ac83631315033e21280cf0ece20144358b17034e262a395c355084a1cac6264811901e0d0407b8818901f03dc41347d98e4a1cb41a087288e5703e443946eb8d261caa322c6fb0d261c22321c0d100220c4418480ed06da0d642f5c4690bd307ec06c44778f961cfc15987ba87871f4438880f50e6103462a084ff0026002c147828b050a0a44135830d06220124034806f0c86144443a889f06d20c7419783f710ca04dc0688645078620cc388877b022610b4435813f032217a43da85ff1112033405c875705c205d21e1c00b00d20c3418882b908ee0f0c382870708ae0ee42f586eb0aee0e6433386b88dd712ec25e84c309e2078444345eb811e077c0b586f3012e1baa23bc30d0622206c4088457077211dc2bb86b90cce0e6404781df02d61e4c04b872c88ef0c3418884bb097a130c27881e111f10f0e0bf804904d60c341888113085a21ac09f85eb0bda1ad41e1845708b61da4393819102d61e9c07188888787168423b8577097613c41e1880f077a204a1e1c3b90786207a322c6fd0fb21fa43ef87db02fe115c1dc85a1057210b432286b50aee12ec25e84c309e2078447740d189120044242830d0612117c236846b0ac60e0c151816701a2220437e80f50e41220644088a081a3034444448a18dee03d438e489f90a619e41fd489d8ec61e3c65787e091031214244856304de21e63bd87750e6a2f2c3b2426f83222ea441c870d04de20b243ac00b00de012413587b90df61d7c3e8887506d221e43ce819111020d643e4846b04de1f4a440c79d0fa21224242846508ba119c3e185630f961f4c270854f19bd21e6188830903f521d62d086fb02fe1ee40248013065e0d9c1fb87bf10ca115c09b87c9022610b409f85ed10d611dc0c883c30f3a3c8c3e7486b96562ce42028b2e8df30da442983fa8c870a44005828f00d2150423f828b050a09ac186885710ea0cf443580e31112190c37c887911021ee43ce875f03223a4c64e4881910203e437e488190f603e443ec6f103221bda43dcc13047631fa37cc0ff0df121e643c81670e3d21e6005806910f203e4378487981f21bf437586f703220294379818307de305a3c7c783014a1c82321c00b00d201243ee87c50ede1c243d5817f040e064416f80f50e5602943c78183056a2534321486b8522002c147806f00d211fc1458875067a0da442b8489090a0c34188830901d6077c0b58f45076e0d6422e8467054215b443b886b0f8a1e3c3b78caf105121de38d871f0e3232bc3974875861a21d40b5887090eb002c03480a710e10aee15882bb056e23b2438c8710f8a) (q (ReplayFast.packedGroup 6 0x29c3d484db03c202a43db84d30b2e160a23aca490912004c0088485032203bc3d884db0f6e165c2338461070a1ebc1f28b92889f0ddc60e8c2f04a22c821bbc377035236ec11e8d1a86ef0ddc66d41b7809e0a2c142831106121ee43ed81b7086a1f940fd879f09be336c60e8377847a322a0dbc291050a1bf43ed828b00a60144027800b051e09ac186831106120ddc0348543086a1f940fd879f036e06a421284df10b91096188830903f61224008842501b211bc29c4435862213ba1bbc28505161ee4029804f09360dda104c21304161e5a0dbc7b90fca1e7c10982090d36186c0db81830f06077c07a878e88671ea440f84dd10490ee62428011070a207423b8ab8826f004c0998469026d03be3ed81910f51015643e86fc80a7014402782910092015407786cb00a6033438140ef80aa0124028804f056603362a1836d083a0d6202ac311009203b4008828f050a0a44186830900aa1bf42f4846f08690156188804901da01542128051042603bc219804f0912004c0088485051e0a14186830902fe113c2378463019a0a841c283e50ada160c1dc84750946207441687af1072137c34144a39752069c5c9447581ea2272227c01106220c242f443b9855a0ae43ff4055862201240768051009e0a441dc844f00aa13bc403444f862213bc38744358912004c008848508d2118c06682a1070a0f94386887d0ada2ea2219c04900a2013c145829106221bec42480550dae1ef41dc80ec884b004418883090bd50ee62a1907506d9083666581af183903e64d789bb047a2672028c051009e150a028c28b051e1d7c148804f050a0834145828f0ebe0a143b1804f061a0c24028859708c211bc2c182a310f10146148800b051e0144037876d05161d7c37882850ec6013c2448011090a14e420e842108d211741b48735070a1dd408783b906e61da419780f887732d9c58c823d16810146028828b051e1d7c02783c68743094c1cccb3f080a2d0a028c04f0a860a44142828f009e0a2c3af820d00921bc4008831106120dbc20e846906da1d9c02886d10bd203b21b7c76d0912004c008848506b214e43b9836d0b2e11843b383850eea0f94401420d891211ac2ab86f10ec6004c235846d08ca1df4099872b0ee6149c02ecb4d164a08f45c4404f8912004c242828f050a0a4418683090a8201741068589009e1d8c378845f08da11943ba83e502661cd439587730a4e2d345b88861079a1d943b782a30a22158a068c0510ecd013e02e80d10a820a3c14282910622004c23684650266013c37e86ef0e16046415d404f88ca11b439582bb0162013c32286d906da0edc07640b18162263a15dc0ad08ea02c64c181a9130902b605680b1162206bc59840b1834e02c2106c05d01a21504147828505220834244801308d6117c23684650e261fac09983e50e5620d415d836d10d6203402a82c904a6264215dc46d0eb20c4418483b703f603b43db86e9032202ec0278978841b11ac3be40b18356094c63740ada03a069c0d78c8680bb03442a0828f05160a14148830d0622017410686fd0df61bc43658707077e02c438280ad0de607840ef83a106de0aec18ec0530e0502b6148820d00ba1c1c36583bf01621c1414786f105161bec14286fd01a21504244847f030602b428d8e1f06aa1c0c02987210f0102b6148820d05161bec0e7805d0016004418685110e1202b41cc42bb89460b22058c2910d960a3c378828b0df60a1437e80d109fe002c008826b061a0c44184838705761444384831d01620e660b58692863b004c005801103c2133c25d85790e1e0a8c165822b05ae0ab416486ad035e407215dc6cb04220604135830d06221c442d082b908ae0aec37981e103be12ec04785770d721aec2dd864b01ba0b7c05c88890ded0aee1c3800b08fe004424281cf0306025426180b109b22872106c05d01a2150427f828f05160a14135830d062210d415d87630ebe1db436883bf0732077c3ad82b5041a0ee43b480950a6214443bd831d098628ac51b825314ad0ee61b7836d065e0d643b7845d08d2119c21987750e6a1df42278f0e87330a3c15d876d00ba1b441df828b0ebe0a143b1843501a20c34188830907321da41b7836d07420d6427881e1084a11a43bb875b11121cd42d2820f056a190c3ae4399811e0a3c368828b0ebe0a143b1817f01a213fc005801104d60c341888309070e02c40f0831d0a2215e4267876f05461ddc21984530eca169410a86f8863b12ec18e877a85770aec21a805d01a213fc005801105160a14135830d06220c2402786d90dae1b842f7808f0dba1b7c05883b903c212ec36d85110dce0c7615c84570aee0dbc35c831d0cce0e6236dc6d702fe122423f851b0dc615e4267843308a60a8c37286db0b4a084c37cc2d71cf51b7637086d9061a0c44184836f06da0e841ac84f103c2109423486e50da6222436785a504260ad436a8643818a30122f7c6d703be1b4c0c1901d04560a8436d42bb886a017415d44778fc21f2c11587f6857703442a0828f05160a14135830d06120aec28884770a631d7c07cc0f90edd11de1648477094603e43ee447785921ee436b87c308ee1f141df8211137a10cc12a80f7027e1c7c2f7816b0b763df215dc48908fe146c15d83f70df10aee15d87630ebe11d4251849b135d128e25182530476) (ReplayFast.packedGroup 6 0x1b4077817f01b60c5c0d98227049a09bc151824107d90a8e18a8317054612644e942a3835e08ec3b0426f93ae30ec69a8d31003a00e404285b10c6608cc14b8bd0844f00bc18c831501660c6c12e806d01de0c5c1138c97094e34c212ec51107f101b6077817f005e0c5c18a8369001a036c267825d04de13bc114806d085d09be12e826f03061f1c18f87c084df1e4418f878a84bb1dc418f876a84830c5418b836106c630d2113c22702fe036c017826f06360c6412e844d048109be243848304ee15b422e853904dd09de2cb826f886a152212ec31b062a0c5c18c8b9506ba016a120c7cd0ff208ac3f14227805e00340bf8317062a0da40d9816982d201b20d9c315062e20120bfc02f062e0c541b487ef09de088c10e878703821e920b4c22909dd04ee11d8243169503be11384ee805f00bc06dc2cd048d02ce26683a2814f1b04300858d0eb21edc7a686e880ab1f4c3e1873f0f3a011e1728540805f0a940238055009e004c2a4842508d614ac296846f06b213b409c84cd1f3e00bc3754055809e029c244801300160044242813b0a921094235852b0a5a0f842cb846108de166c09b835909de3284395830f043a08a415180d900d20ee41b784a304dd011e15280470912114c02a85390276013c05384cf00260044242854b084a0f842778f81026a11b423184ed08aa0e142f980b310ed015609d8453009e029c005847f00221214297854b084a04dc232841d08d2117442b84ed14f217cc266857d067a00bc2ab805509dd02ce07a80f70f89015623f800b099a0cf40bf84cf00220c2c102821d04523fbc15180d91cbe0ee40598b9500b62e4c5d4859f00aa1d7c0b4876f0ed21d9c13b824080ab0acc10680ef075e1ab2023c2a508a601547d08f9f0842011a02ac2a508a6013c05384cf0df61bcc378818309de087411480550a5e011c2a54055801601a437884890a7201544ce8053083a0db2053c2270375011e24484530a72147402785110992042c12e850f0452087402386d70f921f143e986fb0f3a109c7d182e70e7e3d342a086030f8619dc22f840f079a1f2a023c50f043a089c11482050216133c00880470f361df43db86e90e260ad40c1827503023e8c069875905ca3d3405d85ff125e18fa023c59f0a1e089c11482050216133c02380a70efe1eb43ae87ab0daa1bdc15a842704ea06047d181470e76012417483051c8e196430b8411094e06ca023c59f0a1e08a418782050216133c173844f1f46051c024804701b609d4275850d056a060c1e0864b0c2e1b240d981f10b29143639b8f4d0da513ae13a859f0bfe181c68086c70c861644275878481b7089c114830f040a1d6c28686d10e6a181405d85bb01b6023c048816b0e31143e278857d0625143611482270da23d3439a444f802612241f0800b08fe0044242813508da118c27784ed06b21c1c1c285f30e1a089c266844f0aae13845c98bab08621bc2264cf8109dd114e0278548885f10bc1f6836306be311a217c9a1187606ac60943c18b3e0b9c72342df8b3e1a2a0b4c16905c60b7c4724241878210bc22982410c510836218820d137110c60d381a913c50a9621882a509f213bc187850d0992161a286c2a509e715e427642a588620a9427984ef06e70c3c2c142a5854a0dcc264c4c91f190dce278830f0b010a9628786e281670a9428680b3122a23c40e088fc816702cc47088eb03822392059c0b306e6246447a81c112010dce42885450322288c50983730456060c4794545916203fc4814373944e284c1b9818311ed143605988e7121a244c48388fb121e21440c88373144d10c621884350a8a1434371c48b099213b2289c59f05ba3c3468044318a1e10c41888544848f0a2c28982468dbb0ba42c846db89ea123454c46d988be118c06c45f389ea12d42f9437b855213ec22f8f04822b0fdc66140fb8536020c220837b0cc219942fa8ded022a055c11880fb1f711b2e0078009074602d22f3c5e7023d05560be817b02a91ae6044839d070519462da86508d5b25f44b9897b023625d234fc00305323a7a34dc3191c751a4e0148021003625ba058c0b106b11a0e10b81e11dbe077a333c0090c8b1064427464384160ad4182461b85da3ca213ec08904f917be16088e28bd7022460144e5897213922f4ca29092e28c20fcc307061e07e22d2c07d20f91626007897083cb01ec0b7840703c915de11e802303aa1a7a2abc36900dd151e23d884e8a8711ac1ac4541818a13844684531851a06e2282c36706a9132e1d6807f1f09130e11d873c88ef129c5db433784a6398a19ac337066a002423d83e288eb0f741ef847b1d1d113e19e8de7066910c626584f0884b14442a5441585b605ca1d4c51f0b210dfe2888546863b10c428242c9828e0a0c232813885230a440a2428f8522151a0dbc5270b2103e627d841507c903366248aa6816311741bf4051875207c4706404f850a1224027805108d6119429c854280a70acc18e86ca80a3014c028828f059206dc027828b050a0a4409b80cd01620d5412880f913661bec626810f08d21cfa147c1b700a2013c005828f05160a14148831100d2150c2778137061a0c44184842503f603ac22786fb0f861f3c3ce84df03222cd408781130e7e11a43e4444f83f6113c23a8477032207cc54f823d155d11de23f84850f62))))) (q (q (q (ReplayFast.packedGroup 6 0x42c42d8139026a1cec126828305ce0d842b2856d03ba0dfc21c87550a3e10ac1d486c30d9216e433b840f014e323c0f88d28814f0f4c3398635045e09e4156853d12ae08f432581e91841027e3ac874f005e1224009848507ce0f84053809f0ada1d441e6818110da09920c0c74f002604e43a085271a2a037e662825116e1029e3ac874f005e122400984850aca1d5c053804f06c204e43a0852701be13fc2838fe70e7d037e1f3848908fe037c28d817d85820912053c75707ce1d3c244801308fe145c3aa85010a3e029c06f88690271037e6968ce104ca2e241288740814f004c09a86ef04ca1cac5c4409f802612241f383e10e9e1d64017800b002215342af81dd05ba027c3aa851f07521b0c2dc831d0e7e029c09a86ef04ca1cac7a583f116e1029e1f38846813f1d64009874f005e027c293874104ca31c409a409f81b61cfc00980110016157c0ee802f013e04e43a0822b169a1cac63886ee813f004c008800b0abe0774027802f04ca098442d8135060e0c2c39d828f0af207840e0873680cf0b1c150402f8cd2029c027802f0af6152a017c02f091214e4242845f1c3215b2017c0a7091214e4242802f116615b202ac1a7155900be33480a701b6122429c851d0026002c008854d0abe00bc16a830b05e6036402a81dd0eb21d2c39f873b09c2019c39a82070a26027c49b4067809e06ea02ac04f037605ec06d8055100220943e9877d0f6e081c06280671a0217fc20a814908aa1cca033c931094224e202ac17b0b3e1b7436386ab0c0e015404c80c509c2019c54b8aad157e1eec3b28239034a08dc31f40998f3a1d740be821304161ec4267877e80cf03142708415052e2afa02ac7f10f861db43d482071a0100be053855f0cd2036c02784890a7214742a6825f021600bc033817b0132037c2cf82e90dba1b1c355860702ea02e40fe828b00aa0b4c189820502fa011c3f88d010ed905f63d08d010eb9037e40087d30e661df416d82ad05a609d40be84cf197e037a0bec82502f620fc42c85ff02ea02e406281fd0f6d026603380a70cd2013c2a6809910021ccc1698313043e086406fc79b03821eda04cc4890a72013c12f810b0a3a0ba436e86c70c0e05d405c8f9308aa0a2a033c669014e036c02784890a721474009800b002215340ee87590e2a1d2c39f82dd05a6164418986ab00ce1cd410f82190e6e070439d4067840a167c16e8d01030211cc04c86cf04521d4a017c013091214e4334804f04be04d408580a70abe147400580110a9a00bc0be80df00ce14742a682e90dba052436387f10c0e011c0ba87a1017207f206fc54d0a3a042c0178013026a19a400580110746019e0ee82dd0b221b142dd874b0022173c033804900c61cd436780d5077e08440fe80df017e1cea0bec0a70eb2157c400814905b6153415884890a7219a4027825f021605c4300863b053e19a40be82470fa60ee428880ff105505f62bd82cd09861f4a017c02f106a1d644008825101a0b6c0a48341085205c420886770c0500be0df802f0fda05f43a341bf8e9e1fd40bec149074500be009800b002210a40be81dd0e960b741a0802f0b2105f621483a30dba052436187f10cee0d0420840a78cd2013c24485390a3a12142a685650ac60bac12f810b014e117c1ac83c110aa0cbc0df817d101620cc3ab882308520d0401786dc837f1c5439687d90e4a1b74214802e82fb19a424284890aca158c29c82eb009e097c053845f06b20cbc22d817d0782167c085851d0a9a0e9436e86c10d6a3dfc0df43a58e9e1d2c1d28746865f013c244847f05420b042a58369065e146a1e0c4850912158c3348539009e1594175825f014e117c1ac810b0a3a20d43ac8843104a05ec2d082a105820b143e9873308b60e9440680ff10560cbc1b443a588520d041dd8397872e16fa053c4890a7212142b282eb0cea029a1d1c2e90bf9029e053847f090a12242b285630a720bac32984d903f613c422f836f88663ba427084df107d029e1f68669009e0e942a5800b08fe0ce42a68669090a12242b2853905d6013c12f810b0ac6194c1b784d9002604d428e801109fe13b42e78e2b00c60e8c22f80d5054207f415580a70d6a15cc3988799107a1b9c41187b5012e130405f85da874b121424485650a720bac1e082a108fe122416083fb0a350dbe02787490f12205415e83a509fe3c6c7f3836e87db122424284470ac50f0633483b9809e152a1d2c817102a3c4436086b5037e215439343a388ae1164398436f8e92205c3b487bf0f1205ec174827504160b7a1b6c845029e05243a843638ad611842b2436185d60982028ca6100a10d760b684030e56046437e428b8e661c74023872884ef13d42bc86db091a145c1458276863f19042c7428b85163db2182c40904ae1f7a028ca6714da297c0288a6484ef12d4246857909aa13d428b830504ee17ca182c48d09ea12d42bc84d50db611842b282c105490b667cf846302710ace5ae8b69075629c2152c73909dd0a8e01686bc84df1564751425d93d6076454a4241852e08f472e8dee819301ec06442279e2a374a0d9c289028505fe2e18b3082d32cf459540ef8052009c60940b38af20e92036c07d05b100be361867708210036006824b09e610d42a5400d81de00bc0068317062a0da40b4802f06320c54059831b04ba) (ReplayFast.packedGroup 6 0x1d3c01782f10ac220b40a5855d106611442a6813b1062013c12f87df05c23b0c3e482b904da029a09dc09f0e9e00bc1788561105a052c2ae883308a2153409d87df0e560b84139870b02c2029c15582b9048a1f22053c5a102f615cc35986bb0bfe192c0b98205017207ac05341618b4205ec144828d0f921dcc15c85730d661aec2ff864b02e6081c10580b90f5a3e5c3c9413b8aba20cc2d082f102f609947c0825f050214742f781fb04d60a0c3b987c90f5a1c2c15c82e5040e38bc7a540fd84ca3e0429685ef01bf20c428187c8813f1d3c01782f10ac220b40a5855d1066037c07e87df09fe027c09d414b82960a84162872c82770b84228854d02e2180430186b50c7215cc17f8e5b04b103f6017874f01be1f7c04f82f101fa045e09d8b1281bf1584416855d10661144178817b091211fc2a682651f02097c29685ef03f609ac41887c90a321eb428182b905ca045c59b409f85c21584416855d10661144178817b0a9a027c12780df04921f2415c8117047a128459041178b4215cc5c186bb03e2192c3d6820503f5037e419845101be03f676187c881bf13fc41985a102f6122423f8235057214642b9804f0d661aec2ff864b02ea08140f480b9014f0c4c0fc87ac813f150c0b4409984760582017ce5b005d018628f85250fd5017642085270fcd00be017805d191e0704433405d813e00bc009805d00c202644378293002612241f0854d04ca029c3f587dd0fbe1b74363860701be3d4c07e8407079a1f8417e813f195903f609f8cc481bf153413287df014e045c3ee801309120f842a9808105260f3411986330bee16c407e81568133004c244805d07c2027c017800b08fe093409c80df109a04641288099023605bc64e8ab1067a0e1c35b8cb908920ed42384099805e004c126813903590186009805d013e00bc23f854d00c209341708139035a02645928b3903020a5c04081e70fea20043f984270dba1b0c33b8411008a06147778023005627fc7028b56830b2ce4060c41716d1026608c82970fe9018624284890aca15bc02e802f001611fc04c80c100c231640c2822f0c5a191c0c38d910af236642bb8ebb148e217c69c418798b218ac5f64185813200bc030817d84763162030c02f082e1534017809f02fa01845da417d882e0512060c01309120f842a9409980ba027c017854d0132030414b87d510020994174810b10b606040a2c0271841030623f8b9f004600ac5078e0517a9026604f802f0a9a01845cf8bb5013206840f783a3161a216c3db4099890a12242b6802f002601741f08bf9176a10e404f854d150a0d1c5f08099082a181c36386dd0fd6099442d87b703e2302204cc8011eba0e8a030c29701021f54400823304ca0ba436e86330216216c36385b10f42181c060817480bb027c0178489002612142a6805d00c215940a281390fd61f7c36e86c30d8e1b2435585b90c0e1f54430835d03661ee415682e90b3e05ec14b8f53017205f4135828d1112192c0f5809882fb06cc3dc837f0fce10ac13c8b9f047a14f20a2c485091201842b684390aca01741f3809f005e004c2a682650216216c09a828304c20dfc16a8307061605140be8181852e20043d081f103de0c7a0bec56f18420a5c1208ce10af2335c0f081d70f0905160bd83a302e220d43db88011082180c2ff85a3085616e433b840f07a619cc31a822f055a09e431f853d03d208f46104061805e004c437829300ba027c017854d04ca1fac36e86c70c0e029c0308f53176a04fe03e868880c301740178265013e1f7c1ae81b30f72084c04f816f005e09943ef835d0fd60ba40bd854d0102128470a81e703d20182043c23704720b7a030c265002208cc34e862f0c42021c3b1828d028a072c030818701a62a6a043c01104ea061416f8a9b05560adc15a80d30f061e3c04340a784ca1fac36e86c70c0e0ba459c8175017207bc0be879e80bb027c0bd802f002609341708139030220d408c8b39049e029c0c8879b034a017409f87d2834b2c940eb81d11282153427f81a510860af4768857083232ce400882c30ca60c2418582ed03be1edc0c881ef0efa29c410181b8834b2c94163857905422e0418581d71cd9029e053880083030f9c24484850a9a1b7436185b9034a2ce459283a30302093c43085650fea15bc1208b890a221ff4215853c834b043c08c82510e1630840d9823b0f91060636e86c70c0e0b8459c8b2502ea02e40f7813f02fa08ec3ce417d85da07e4150413f85820a841848244813f00bc2a6874f0eb2027c132874105c6149c0db86c30bda06fc0c081a50dde1cac2168271027e2ce459281a704761cd439f828702f906960178759013e06fc0c0874f0a9a09943a082e3036e1b24293859f03661cfc11482650e8209b449f8b39164a08e432581e903a2069439d87370e6a0a3430d42298e9e09943a0852704a2084e11d8c2083031d3c13287410a4e004c5a681c119f6101c0c08211888e3a320e0cc8f06b2105c1d88d08837f1d3c2a68759005e027c132874105c606dc36485270b3e1224009800b002212142b281dd037e1cac37781b30e7e0ab4136822b12ce323c618864b040a07440d287370e6a133c29880610ea6085436741bf8026004400581dd169a029e14b8b0c813f027c3a687590b3e1d3c01784890026002c00884850a9a)) (q (ReplayFast.packedGroup 6 0xa404e40bb83560b1c04940b5847e0692048c02f08ca0242057c1ef18390246033809102960bb404940a982a62a5a048c091012700bc244848508ba31a2048c091005e119c0d5836f058e0a92048c011090a02442248384812302441c380a900ce06ac00880d906aa06dc7e580bd016a0b1c2c382a106120c2c7f38093015e0a9c07540b5983a129c62540af847a353c6ba8d93005638da049c79d0f86031439f40918022019c06c80a5012206ac23f84850b0e0a9426b4091814a002c23f8011090a0c3c16382c509b202d404980eb012102a605482c7035502a60178067014a0a84184830b1fce004406c8403090a059c054838708ba38f453c8857015e02f4076806310e102be5408adb0d6e2b8a054c01101b2002c05a80eb017a02444f840a784a204fa052c067005e1224008848502e602ec11080a9014a029c232845d08ce06ac2b684cf05a202bc1508e1903020c241768e2101b20dbc076806300ca21c4009813300220364242838108020ff433c80f9036e0344067813b04a6095459a413b8e821f6c062879e814f05cc05d80a90442002c23f8339035a06fc053813b00de0c3414381e102c206442004161801606b4053806f027605cc05d80a5050e21c2053c1730176029405481ad037e038c0178489090a1bb4232845d08ce06ac0fe856d099e0b4470c836f02c214d46658d1b15d62ffc6de80a70c6d06fe017804f0a9204ec2108142836f2ae404f87a8835b06b40178489090a196c17682fb08ba15b20d6c0bb044203b4033802f030b004423280d882c30584256415383e22a2205dc1ab099e019c0178489002202ec10f81bb05020c24027846501aa3e5c05e815308ce14d20a9c0cf08ce0dba067cfcf155902ee0d584cf005e02ec0db8309030a15e42a58e2108ca019c017801101aa07f40d6836f019e054a0dbc1ab05a206ce0178489090a06b422e8ec4835b119c017415188ca00ba06ec02b068902ee0d582d1099e05cc04786d10176085c0d681e081771ddc1e4821500ce1cd42a6875d017603742eb86ab0bfe06cc2ae855b0eca1dd40a889f683673bac788877c835b06ac26780670e6a05cc047802f002212ec0d6875d03fa119406a41ad8eee1b4405d85db09be11943b6415388ca054a0b9c1e302e613440d5c02f0912121422e83c282e712242428173099e088c37a8362830f050c438417383c600bc244847f090a134c16881df061611742338ec4817b02f43a586e101761ea20b4c1f30f51033e05e8aeb019e2ab20a9c7c302e60ddc635405580aa25fa030c4890a6a0d541b781bd02d21df43b18779095a1484030409383c627c404981531459026604c8cf90486309a017c02f00cf1224242846308de061c2b182ef00cd034666e88631b29014e02986d101a21bc20d2c23b18ed0646244847f0af214620c3c489090a118c237856c80c301846de40fd841a03f460e81ab18d5061618390608127287c0eb8a52812302440498788830311fc2428bae82e72084257881e80c31284667405d80c201744184169841a0dac635406180c220d429087de82c3058441d84b11011058625784b3100d03f64d384311371024e04880930e350256140813a8123025404880fc812b1b3404a872681fb1b7c049c093012e1b4a05fc16114bd02f605e873b017e1b3a05ec0c5017a1b52067c1a9152d028643580a1195a101c66240a18812102c651406984a6095c1cc402f8026033c09c8069005e004424280fd0a8611ac2cb84610b3232840a580d902e61d043ed879f018a02840b48181060a102c5684181882e2b720b9c17302321d2c55c825104aa0c942038cac82e721ac1d0884c82d311ac3ed8741002216640a5879f01b203140b0c1f114d9052e00881fb03fa086c06a413b80162c2a07ec0130421037e1ae872b0ddd033e0178013019e0a0c09a859704c9033e01782f7019d01a6017801300d204e409a82f70506033e2cb8260814f07bc0f98cca813f029c04f8a9e814f07bc70d4069805e165c034409f83e22afa034c09f0fea09943ef80691062029c06782970159033e0348831014e2d342528b26814f09943ef874f021e3e7c385406984ca1f7c04f87f50e9e00bc03480cf0ab620b405381511831033e29d82650fbe1fd4244847f1066033c3e485190456140c06f40cf8e9e09943ef810f03661c2a034c069013e1fd43a7802f01fa156c0a5813b18b6033c396413b906614ec244847f02761f220a5c2650fbe1fd43a7822b0f92316c3968149015903f613287df0fea1d3c41680a702a202b657c8253161901a63a7809f0fea0b6c244800b06120c44186804f106203f4385814b0f9209fc14387df0e5614dc3b98161015a0ac4157872d0f26077c05280690575058610381fb0f5902b62d180ad1c91052e07e870b009e20c42d1831106121d3c04f87f505b60ab40a58265050214743b981fb0f5a081c29f84af09de20ba0a5c23501fa1c2c0278831013e1fd4017848908fe1f7c39585370456029c2ad88330277146479e40fd809e20c404f87f5005e122423f828305121f7c29b87c90456029c2ad88330a32140c5a580df991a095c69640a78fea1d3c416815117922bec12b8ba2813f00bc2ae8833013e029c07e872b0e1604ec027828901bd04ee04f802f0aba20cc05380fd0e561c2c27f8fe70f92140c7d08830814f) (q (ReplayFast.packedGroup 6 0x195432b8a01072a00ac01a847b08f20d7c06480ca811700e405886550cae28041ca802b006a11ec23c814d011641dc1af8efb01930cac1c383e707020e9c1a8840307c20fbc4fa40b188f20324576814d016241da064c0c9023b00f450640c994020e5401580c88213279424689e081933dc482240bba0862932058c4a7141900e623c803300722bb40a6907680b30fbc21e8f2480af16ac2da865f0caa3b32025c48d0a3613641f38fa6809307cc2d280c90c3d00fe1ce803f0762394201fcef706fa02c201ac137092202ec0b0803f18da2e5c6358c2b006a04246294035826e124405d803f18da00d458e8c2b047e03c462e83f10492012c5cb848f02c213b421e89450d7e16cc25e8333122100fe05d8d0c806b02ec8298161007e042c05d8137035a30ac0798035133e09a420c8497186100d609b848f09da00fc05d8c2b009600d42718c2e806b042c0248141003604f401a803f017611ec02b815508de226c04085a90bca047408f824d0806149c29c8c3080af042c024813702c203cc0a0813d003600d401f80bb129e30ac4a8804b02de2a2c8238c2901023ee400286650b8206041ad83310666016402b8897113206c41e2839107260fcc3434181826e0d5c1aa83db07ae0e9c773833482ab042c024813d02822212083c16f00f604f42f38e86807f00fc083815482c300fc0aac0bb1ff5041e08384951732041c05d8137092231b462e823f04922e5c0aa8c5302c206cc0c68a9302de0eb44674161826e02ec5cb810b020e05546298083092231b411f804b17d23e1c0ec86331436395c0db89a482ab04dc05d8b97092231b4084d04702aa2a4a083c0bb18d6362409b8491017631dc24784ed0216012c23d8b9918c2092420c835704d208fc1988333134e05041ee813d088e15fc4468891097a224a025c137091e02ec0258c73202102ee05d8181007e33dc24a80bb030200fc67a40ed804e09a420181ba817702ec0c08bc10176060481340bb81da075c0838081030204dc2488109139e272405d8dd3004e271c30680f10c42261c0e58a351d610426084801d01da02040c08137092202ec68e8e4b0c2216c401b8c8c8213007407681d7010204dc2488109006a3afc34c8dd8821300740768181026e124452a82431fd600dc08480f1190904260c08b2681db041c04081bf030204dc248848f1a32348c3488abd139603b482386111a0637fc0848161168d041e09b8269020e06fc0c08fe5026e0d9c1db8354837f060409b848f20b206fc013807b0302075c05d8dd30c22183431080a520de3b2a0dfc181035b04dc24883ce835706b402081aa835b06b452f803712e506b601e803b035906ee1f882431d0206ec33581a30bba407c33c41bb9e061a9c74041b7826e0d9c77a41b388d211b41ac41af835e345c2208cfe835f10f421f8d0a831b04dc232835706620ccc22f84748303063424d8180835b00cc4c241ab807600d44bc41a586ce1afa0c0c18d034a060458f8f88834b04dc24881a5199a04dc24884a11b75069609b8491093641920c0c1370922123c0c081a519a906060c0849b0319060609b848f199204dc2478bfd030236d20d2c1370922123c24d8db68323075c34f8fae831b04dc247890b031a08ec01388b51759063624a823b004e22d45d8412b8352009c09540a3814618ca0c4c23b1be21a5a0c3c4a1182505567c38297026704cc317413782aa012c09b8495193106067bb86311f0d05ce2508aa082c303b43548610821310f45a240bb87e2090c013808103ae374c05d86110c1a17843108109029e072a0aac49b026d054e01d807d1e4e16b473186730bbe375a0a8c387128904de0258131192d04ce31085a4826312846a340fd847a03b207cc5430a7103b60d7801d0319038603b884a81a309c412d40ad81a202b2065c01f019503460858c1881770fc411340b381060552057c079026102a61748174814b01f473c4093891e0712048c02b0655021e27d866680cf02044fe406588d214e2007c00f1da9018e0fe80bc805f02a40a880930172021c0328091014a019c0178011090a153422e8467035629e42f981fd0eba1dfc39d87a90f6202f41b787b704120ef478886c50d2a371c27384e90f46130425787a701fa1ecc65d8063009e1524297842501b604dc0c34093805e11940438091014a019c01780110152117423380930be602bc06c82ed029502be0fe877f06de2a5c0eb8af281530244017845d08ce024c05d85f30e7213c2047c25d03aa075c4f7408780220544047802f090a1174233809314f20a4c04885f30022019c0f380d9014a153404384ed06dd021e5568195010d023e0f980b9012202940178011090a119422e846714f217cc054841d1cb60342032c091014a019c0178011090a15340d1808f03ce119422e84670126036453c85f305262fac1b78087017a0894076806506aa02a605781ef19a632d465481d707561e32043c09f01522b6c5798aad126e02140eb81ed03d2072c3cd861d010e0622057c1f3015d023e0178011090a023c2248a78811f019c07c873b014a1dfc048802f0a9a119422e84670f5217cc3db82e917d61ec41b7820f077a164c36285bb0d2a023c76d84c10f4d023e0de8049017606ac04880b3011e038436a822503760c240d940f9843207ec18481ba819f0a5c777409d804e) (ReplayFast.packedGroup 6 0x118c679832307d607746e882e9018601042ec405d87ce3d242228cf2801b01140e5848901ba03dc0a3846302f60034299885b04ca017408b400d8022010c242838106b2072c06a821d029200341ac802f049603d404c414986d20e6c27840f5805e053c06d855101ea20ca06dc8350682203206ac0450022010c242838108c611141ac81cb005e122423f81fd0296035418382f31a221a0c29c80db09aa17240a48551107e12fc3cd4149802604e441987e90e621d5c050806902922f2206dc04f008a004c06d837f05b221c20bdc02f01ee051c1ac814f0f520d2c3d6414788be011208bc29d179103de22e804481bb1184022408b8f521eb41a087a2808b00bc12580450fee045c021848500220e0c0e581150f2a161441b8551194220e2022c1cb008603dc045804501ba07aa08ac02f03aa075c2e3867b0b9103de24280111e71037621f8f988117010c02281cb005e092c5dd814f19e610fc3fb40458912004c008848514f20f92021c04308be022c02281cb005e092c244801308ca0f940ec87f7029e0edc04f81fd0f5d022e0228cf110a6022a022c0430912004c797802f089a03dc0454043805e010c226808b028e129c022408b805e11341258bbd01ba06bc3fb4045839600bc125814703b21fdc0a78359083a129420b4043839600bc1258043011604540a380450fee11044298bba828f072c017824b0e2e2e8a022c49b00890456017824b0912004c6418cf101ba3c147c18b4104ca342412b87d48117010c04580dd01ef072c017824b0e2e07aa06ec1cb053a2ef2045c043005e092c3fb84a70396320c2208ba280870f2c21c846108c6117442988570086320c2538cf0808700bc12580430fea053c24c804583960a745e0404383960f9c0218045005e092c244801300160044045851d0a66013c2128369013203d42d080dd03ba1fb40bd834108522eec613840d010200ac33b838b0c9d03d6017824b0ffe202c1a0814e81bb00bc07b40998fe220942a888228117072c017824b011602643f888250aa2149c28f88230fb62084142837e81330d2c2528c808117105c6474043808a072c017824b01ba2ee467387f10e2e1134429804319c901160178013008a022c6148099089a117465881148117011404581cb005e092c0c6844d03b207843fb881d01ea20b41ac80f78696053a07ac1cb03b203dc3e580f50e5e059c187830d059e06e43ca81830ee903d6017824b01ea1c340a08129028e0db41468ba3034e1dd207bc02f04961fdc0e581e91052119c41c8551106e115406d872f108e03dc38641e9805e145441b855108ce20e20c6c04503961224009832107ee092408a81e103f60f9208ac249039600bc125801308c611740c68141022a07a439f87c90df6044414e8afa83d3045c0e5829d03d9045e017805e822b0924009800b00221eec0ee87f50596044408b408b839600bc1258013132e271438b829d089a117465883c703fd01160e5802f049607a40458099022a076402287f683b310ec2208bbe808b07640f4808b013204540e5802f0496080c38b8115177e2e8c0428045080609a42538bba808b38d402285051775080e017843b08820d4a08ac1cb0912004c08a83e5049207ee0fd82030f96155423387d28407072c017824b04861c5c37f41fb839600bc12587f70f7611040f6c243178d02660e5802f0496004c5de829d0fee06bc08a824903da341a045c1d903d2072c017824b00261134231845d10a632c4124809901162ef43318d0683db090c3dd4099849200bc125814f01321eea045c1cb005e092c045829d03d7129c5d1408b810a092400887f10fea1eec1d5834d1582022c06c41e9805e30440f0844d10a607a20ecc02f03b211344298027182207a62538c2683c3072c017824b171e1c5c61441d9839600bc12581d9004e1c5c5c741d9804e30a20e8c2f30295072e0178bf6839314cc78e853881cf12dc07341c5884604e20e0c29b046106fe24784b7196506ee0f981f1154906de0f880cc836303c470341ad98922b8a058c4fb01610636133813883033d5c6c34163888e07220b0c58b04dd05562c5829b04dd053e0a78297053a33f20a7cbbb05322f8a09ec3f709ee0f7209bc3e507be13dc2004121857e11440a784430bf6058a08fc29d1466385c4ac411d87ee09da032c46f00c904266a5849b193d041e67780dd853a0a645dc40cb8532029a064c5a70c3902ee2f484a509422962058c5430a65022e0f38eee8113094c14b813e80b30164576811d141a00e4307805915da01fc5008395005641140f780cf0b89016650680390c1e0e5423f847d006a022401b81091ec202ec1c7804520ee010451f830313ea280401580592089022601c860f14020e54015803508fe11f423d808902123d8405d838f00f216d4737866507ce0fbc4fa83e308720de2044c4a720ee280401c860f072a00ac04489f507de19bc82240898072183c01a85470606100c51f808901064112044c12104a2171201cc0390102411201cca0108f2283401c80bb01122bb40a69077008a026c11d85c4811328040ea80dd072900e601c8109006a022471f402d805a1a6a01cca01072a00ac01c808b011202ec50681d51209022e0458aed019241dc0588a01072a00ac06589b713e9032e01c80350606151c8228a3f0806041a064c0390162)))) (q (q (ReplayFast.packedGroup 6 0x8c2de81a102e1022e017824b0f4207bc0f98bb080d30174006802f04962a1c53a829901161e82030c05d005e092c0fe80610f4201a453a808b83e22a02034c1fd005e092c03087a1008a07bc023805280c301740fe802f008a0194006804708d60184037810b094a01a2037c29903de2a1a034c00d0e7621843db4065801a00bc2b4405d801a0a5c022802f04960044242846508be11b402387f50fee0db4391805d070607f43d08065079a1fcc1fd839d02c901960db81ac80bb00bc125800d052e011422f87f7008e11ac232848900a6017438b843f15ae022409f8fab1b050176022804700a6004c008802f0496003414b800b08da077422f87f708ca025409c824d027e2b7c21e8bce808f12240098f2e808b00340228297008a00bc023814f001a0a6423b4047808e214c1ac8469083e01ba028c4a5181d011e023848500220e14022800d005e1114230846308ba20943a583591036053c0fe87a9014e06dc203840510c1011e2428011070a0114017845d06b211840a781fd014e0dbc023801106d225c4276404781b613840454045805e092c3f88045002212141c281fd0f4211743fa835908720034009800b088a118423188010e8a07740628ad300ba2b8c0858405008d01160fe8051005e118422e82fd00260044125800b008a07743f887a10e8a03147e5405180a2119c017824b00260044005804503ba07f404c4063805e092c3fb800d0912004c2c985950a9e147412985210ffe2ea43fe837f07c501460fe802f0496004c24483e500a61e840f88062808b00bc12587f1001a122404f8053008a06cc23481790fea0bd43ea806504a201a41594045805e092c23187f7008a027c23788010fe21224094812706b21fd429c87d500b6149c05e805116fe36ca05eca8507562fb2028c717087e360a022c02f0496004c0058011008a014405f80d503fa02f43f881dd0f421d1423187f71756018e017824b03de018a05ec04501790356009846f08ce04d205fc051008a004c0b6813508ba119c0fe8099017b029c006802f052e0a645f78bb7150e07c41d687a8814f003401782970532302a04cc02f04961fc43d08745018a018e5408adb0e2e2bda028c045005e092c009800b0022026404f806305961fc40ee80a70fee117442987f5022207f43d080c500a1029e017824b0fe2004c008809f0016077405387a1018a10e405e80d50faa043c05f871714cd0356017824b0fe2004c008809f001607743d080c509120f9413284671f061d14447871715b502f63f887a1018a00bc55981f115ed029e21c8013002200bc125809f001607740fc80bd0faa043c05380bf801a004c58080ad14b60eac7c18afe814f0db40b3872280c702640228063014e02fc05e800d005e0a5c14c8bef150e2edc12887db0756214c0a740bf814e10e404f800d005e004c14b829917de2a1c5db825103de04ec3d482651f060eac0a740a7801a0a5c006802f05322c3a031c099013e018c53080a708ba20743a881fd018a1eba053ca61001a00bc1ac814f03fa029c1d78168814f00bc14c8b8680c7026401780a710a611740a78099013e0114006802f052e0a645f78a87176e07bc1d580630f5202f67c08200814f026404f8045001a004c40e870d0ea2043c3f082651f023e0c10087af018a0a5c447409f8912004c231846907c90266022806f08d205e417a82f900c2014c017824b0026002c00882cb0fea1f543d0811303de02fa037c053005e1134006824b0026002c00880610fee07740378095088210fc5af80cb15ad025604a843d15ce05bc5b9409595be05bc5b5406f805e092c22687f700a600340378b0f014e2a1a037c06f14fa032c581406f88762c040538a7a80c3014c006802f052e0a6402f8b0f150e009c0d04053805e1134006824b17521fdc14b8568808b0034017824b0912004c0088485070a01147f6846108c60d6409a80530a72018405087f50fbe0a5c056406180a6004424280451fda004c1c28463026a0034031806080a7014c0088485008a3fb4009838508c604d41ac846108720e040068f81040205241b7805d017a03ac1ce836880c300442428fed06b20e1421c81fd005e092c03081f10f521e840a783af14c10186006802f049601745c3829903de1e82029c011090a01147f68013070a118c09a835908c210e4006848900a6018403781fd06de017404c80950a7204ec031825317090266006802f19be2ec46548cc1166a0a640f2406f802212141c0800b00c201ac029822501d60e7c27640638e56094406f889480c306f4029405d805e2b4c57b8ae314da2ab414c8f5c80a700442428fed00260e14231813508c20e04244800b00de014c07486091fc63a9c1ce83111f0214e42a4806080a7014c005806f002212140228fed00260e14231813506b210e402e89710132018c3564099801a00bc08389d3136226247ae89d480bb1214008838508c6118427681fd06de02f44bf4045890a00442228384801b003404f800d03ce0114021c0110db10036022845d008a117c017824b001a011417e8043002212141c0805d06d20e741cd81e30f0a026450a8c2c8133075c0ea8a3680bb0034017824b0fe2004402187f501ba20042cf804505fa072c2448013001611fc3f6842906820eec4b18bbb190228cc3128dff00ba0cec1f087f319ca) (q (ReplayFast.packedGroup 6 0x502040c081019d019e5548cd100ce0dec3364067966200ec7bd8083088202bc14d81b500ce37a2057cb270996322a052ca9d15362a5c14d844102c1027e5828c7c81172ad45658acd02aa298a02bc1f700ad01a65b18ce280cf0eb459a405b893a338a02ccb7d1861010601384a700b600e424d80691af613f48248d5700b201045b080f10c8a3dec6c38f511b150166034849b0072355c02d8d7b09fa412404580f10c8a019c02c408ba092126c01c806904762d841288f7b00ce3aac1164069894e029404f849b2092016c06b8f7b01c601a407880e3047622d4055831b006e276c6b78d6b011609dc08e8a4507ce039469840699ac2368c18b823b116a01a204fc0850936412404f831b014a010411d8f7b01c622d45bc805d16e902968248f7b0476021481c409f8936412402d80d316d901a602e8d9e80b7126c04f80c500d23e2401a8009087a016c11d82971faa08c41f38633020a0cf202dc015004e08ec07186491faa352402d8d44813f129c03480c5093600546758bc1006a002404f803719ea02944e4409f804e02fa034c49b004e01a406b80391e8201bc0578f3080d301a406b84a70936027a034c49b0262412403480c4817b020c7bd409f803200ac05e809f1a610396042838f03aa039206cc0271bd1032603b80c880d308ec03480d881d3036c06c40e59cde3bcc0728654815f01e405780c98b62184406440e58c2616dc53940e39f5a08f403440e186b6063a06fc0d316a5037624d8f3081b7067c0cc80e4819303840ca8e66815f06740cc80c9015d03661f7823b00ca0dd43088633064d035e7bd9049004e02e47e340d5888e3c12069c23b02b502e603d803d0171031601c904e80b304ac02c8d8a8183126c2528d1e814b393c0528566817f19bc1f3833d070e37aa05cc297142d02961f3815080bf13e402f4095893634d2032c23b00c900e601c86a2811f01b42f54039807241ca036c0350129016611d83368073129c01c404b893604c201cc95f04fa257c1a380390056008c00e804b00c61ac201cc95f068e00e402c8037007a185202cc95f068e02042d886250942126c7e4892103aa293a01cc95f068e018c01c803d1f8d00e64af83470072012e24d808e807302e44af8347010216c43128f6f0caa19cc0e980391f6607bc24d8a5103aa029201cc95f068e12e418c84f500d600e402581a900b2290c575403983de01b424d8038817b00ac0118a3c811f28f405e8ac8809700ac04085b10b6a37743088655046a062c0e7808f0af2012a052c0a51d92071a05ec023181902e6250849b1ada36842258095006a3e0c2528dbc815b0fdc2b340ab89fa0c0204bc491012d02a6030841909f60d6423581c8805f009c017400b80161392053c00b0d35028600582a2813f002c35e409980160d3a04bc00b1c990256005815e8117002c7b0406f8016189a00bc00b002d01ae005848a80d306640cf8fde80cb00ac6ee81971cc5018e134836708ca0d52030c413009d017e005812c808f106c023405d801612d4340405b87ce09da029c29900fa035a027c2fd0279011e17e88ae808b13ec322402d801600b2021cf9b00d500be11d801385322352008c25304a22da2006c23b11a9002e006805d00150036005800d052e0192005c04f0016010c017824b00c61fd4022800d0912004c02387d500222004293805308c605dc1f287f7015a2e2c21f8b7080a700bc12580630fea002c02387d5008a013c00888010a4e0d64021801302722f72008c02f002211bc2ce82fb01b1013e0058063008a122400880470a7211bc2cd814b01b1011e022808b02ee013a005c0630912002c023846b0a71011e017824b00161f5402180630fea0114009846b1002149c1da846d008e014c09c80c0801711b4021802f0496018c02280b90912004c005801103ba016c235880105d202a430386c700be14742ca83b506ca1284029405f802639ac132405b805e092c03187f50026004400581dd0086011405c848905aa0c2c17b82f302ea20043d086070d8e017c22f83e50fee011401783b5076e014c02d806103e210142c98bf5088235fa02fc8010a3a165426e806e808700bc12580630fea0114006848900260044085806904a21f541328f810086013c02f808b05060e9c22f836514de097c3fb8291060e0bcc5c983b70f42034c02d81f101c6101c0ef816b149635fc3c28723012e0492027c265091211bc17a8533009e097a045c01103a20362021c02f0496003403482510faa0114008848501160e1423181d10085022e1da804480d3042c017824b00c61fd40228069090a05342448011076a0e14222846308c2010c0508e2d029501a6017824b00c61fd402284890026002c008805306ca0f94231804303ba052c08c82f30fa9018e017824b00d21e84232846908ce1fc40a588010616018c26d806f89de1fea031c02f049601a43d0846508d2052c17987d50612119c40080130022002c0ee82e908ba1fdc2428a79008a02e4006806317561b1c1288607015101a60f3804508d20612030c02f00c207c46e28441181101860f88d9480bf004c005801105961fd408881dc80bb12840534045808a11b40fe806100ba0114006802f00d2022c032806f0e76003414a802f00be01941b88011090a117c1c181150f5e1dfc2c280ab0f6a1c7422181210cfa) (ReplayFast.packedGroup 6 0xec471840118602004409b4043800612740438aba8037000c0438001093a005e24a8d8a80230f6417e40038796000c00d8011002e33b464580431d9601140604043862e010c01a81f71a42129425b806b1a51010e6958abf178a12946948f83087207bc08f401780222a0c00890170022006c00184a1002e31fc0218b2701e201144844043862e010c01a81f7191212dc24e806b191d010e0158ba3007601ec2d6849d0bea323c7c184390385005e2508c908023006c0018011002e31ec60e8043164203c402285ca80872a5c02b8b6f1735005e7e1832d0942061c18b8043006a03c40fb8b8d1622306c04080168087011453540118036000c00880431f8a03c41e588ff008e00ac028803d0196012403a40519762014459a404799322f4c5aa802716dd010e0218aad008a3eea021c043008e00ac6228bb1014e2814516404f84762fa2023cbd3193201140448d508087337c605804501123712008c01b008e00d4008817303ee128418b8aab096e12740358ab08023011c07880030086016c25080f10022013c57c4081896e01ae27d806a80b712845d28b2901de014603d829b00760032021c0f1011600ac25080e500862eda023c047008a12847e040478036014402d80a7008a004425080bb093a0ffc0c98b39008e3382008c02b0076004202dc003020e169473f862280a3000c045802b008a016c0288bb680b707cc040803d00b5022e2508c9e80db142c14e8eee809f08ec14d81330461005e01d807b02de0a6c0148ab7002e37dc21c8c7502ba19ec5104049847601ec14d88d480870a5c574401b8006000400d80f11ef640542548ad920a200ec03d80270b5a37b4445801f85363d5200dc001008a0d2200bc03b13e5004614c8ae88007000c036800308263cb2001c0030002006c00b80f100223dea00bc317002e000c046401b87aa28ec0118c3680070004047800301e23dec00f801180862b640088419018a0d6465b801a8023000456c80f10022010e58c80411659004600080f11ef6007c03d81b3007616ac70780011ef600440b7803b00f607f413281810376174445f80c7074e044c33f8c710286111c4638309061a0a2429282a102ce228c0be8d08803f03bc0208029186d006e69b81f71b1d000e02284fd01aa00040478ad90006023c7bd800100360044201821080372c6406b8b2c8023048c00d8cb904aa320a001c04509fa0c04000808f00060994021804118aa30a458c8011003e3dec0fe81f4808730540158c92803701042528c5880072b140158a8e8003013c00d8003000202a434940018006000402780430139000e1b880010036012405480028093106427e8269008a0d64062844702c611ac058840101f214442408e19058a0b0c365401b809e006c02480e68037013c00080ab003603dc024c0a50091010e055804f00320d9c02180ab01d60c4411281430cf1019e4dc84951369006e033804f004e006c6c24067800201240558265009e02b412481b31ef6019c12882550289019e577816f1196019c25080b480cf009c02cc23f183d01260278029009230940274057805230f2024c04f00023dec055802900ae01245774057804e2c52024c29700ae095402480271879015e0138c3e803f11a42318e8c8007000c0274001800210641ac804f01520e9c27d8f7b0052309406980271881000e01380b68003016400182630002013c01480271519000e02c805700ce0162000c04f00b2007c131808b1ef600040148c24800307bc0018001052e385412681b102da3b042ea408b84c603ba00fc05900ae013c7bd807f01be007c0448c3f003a276200fc02b003e02244d5407f9ce601fa02cc0590116013c07d8a5d00560294531408b81f6022c052c36708260d5a045c0591ef6022c0528a8a81170164027802b159e110404540fb80b2013c00d802712ed03de07b801b132103de24b8ece81cf039c24b801b13a1039e00d89c881bf00a400d89c080b3013c02c80271721027e2528ae080b3027c06f8058815f2864645409f81be027c057804e81bf009c02740af80063dec0b7829b088201942d78255075a31e203fceb3182501960b7829b088240ea02bc26301e2106c718846d015e04d2027d04901f6039c07b80570832013c0238c63093601fc01e806501bd03de82480e700ae03dc07dcfc700ad03de27d830118c6126c03f84a1188613146dd40e787a2015a072cab300762cea069c4411bc60a6c3308ded0d5e3e92033c41b1e7d0186795832880af019c07a80570152011455080c503ee2aaa02bd06700ce03d47bd80e70106018402b80a918fd015e27e805719120314022406180ce03d47bd80e703361894041831700c2034c02e8c5f0156039459940e78156106401d80e7008a09ec0628b3281a71254069819b0c66184420c84fd01ee08f473880fd1bba09340d185371f42326433c89b881ef02a464d40d3800a034c8324061810602ac27e8317166200ec7d68ccd00c2017464b8057199103d6342866c81cf00ec0d582691651019e0738067153e2acc27d830114be10641ac8f7b074e03ea033c0e700ce13ec180841906b20e9c07a803b0b8503d603f8371092a2eac6f440e78d0a019a072ccd3021a2aaa029c03300a502c620c80b081c70e6c0df40d3848627ea056c4910159033e1cd80e6818b00d465540af8592))) (q (ReplayFast.packedGroup 6 0x1c47a7803912e21a8c008901b1b69002600186a30082016c25080110862062414d8f7a8007002400d8063001600a4001867100e60a640078f4f002e3f24833807d1eaa08ec319801f00760332007c0030ce201cc04285f10079002e00180210ce1000e0398015001e0024001800700fe00747a7800b00d6401460d806114550056004801a8017003c00483ef0035000e007800900360fbc03983471f92002400d8317002a419c005823b0d1a054c02e817f0006242c7c781d701c1002e03e8029047e19440a98033007627b431986a10bc639841188509008e148c16b843701a100260318b2300161a340048ca3047e0fc400c8f4f005a10e45d38f951f0e19c431984b90bc237d435c8a24805b018c59180091946002c34683f1047e37e414b8ba68033018c59180091946002c34683f1047e3f545d34009805a001c8338f4f0006002c00c868d00ce00c402f86710086014c2e980091f9100b6005868d20ce003c01a802d01da019a01ac00b0032419c338804b0322242a016c00b0032419c1a3827d1f92015c2e9400b862a00b4338805d00163d3c0399067006301e4485402d80e6000c14c8075004212dc7a78085001e10ec83380a31ea90086485901b20cd007e74e81cc803b3d3c18b805d1ef6173434640158056318a007c06319790006000802c801b3114824400980de00060318a0b000200240789071000200240788cbc8013002400680ae80130034833800d002a003c004858900b2013c7bd4009801e009c006801500e600d400480071e9e3dec00180bf110629dc31a801d00be01b483a80331f7d007602c8a08801f003400a8073000200fc7a78f7b00060aa41d38fb70cc237f478083e700620182006d04900e600040068009002a003c6318589007e126c250905f1f92293c06d8020801b00540398007001a3d3c7bd9031003a2732006c00d017a3d3a006c073000e007c8288be7093601044ee8d8d006e0a6c006401f80e6001c00a807718c63dec4418635003a126c00f89e8803b00d4004801d00890006079800100a2013203cd04900f2317c7bd407986e2001c30e860b00f226bc7258c8680f341ec30e407392be01ca031c00100c601ca02cc1d70c7900860108058801b009c006407780821a8a030c07300c2242c03b803f007a3dec62f8a771e9d01de739902f1ef50186003802d007e018203ac317012d01ce0398ca90932332a039cbf3093e3292036c9bf003e2652030c061003501ae03c83f480d300dc4ef4015802a006a032c0630925003e04c800f025e2c22031c00112bd00b6016800680c300042ba405b86e2001a025c0e309de0dcc0254059847601cc0ed40438532010a009c07d002500c6018848f10bd015e019809a80a3127c24c8b768097033c30c809280930a6411d804380ee010a007c3b300c600fc007404787e2402a022c037017d010e0ea8e9e8047008c064403b87de3fd2003cf7b0076001c827403ba09a001e01e81a5209200f401d801b0002040c05080430d7e0d6c21e800701b9010e35f835b087a001c2e9401b8096006a01ec00120e2011a01dd04900ae010c0418001020600ec21e811b008a00f414d88830bf218d40ac823302da09340e280490002040c041843d0bf205640b6824d038a046c01585b5033e05fa01ec43d010601446118a9d007a3d9474c867280a3046c0158083110616d4028803d09362bc2028cb3b09560aa2022c04300ae00ec028804515de00ac14d811b087a00040818083067e1afc441835b0bf218d47b880b302b2016411940518086027c034403b8106000401d8b93182e2a446338051007a2c6c0448c6505520e9c0148de88077020c01d805b08820a6c03082a91f1e0e9c1ad8efd0cba19846ef85f51bda02440ab80ff0381018614d802b010600040308aa70d3a29a2030c02b000206d4326405b8056000457380b9198d0166126816d0056020c0618e111e6a0184201852907d60fa41c4813912820e5a02bc00100862f343808057010601646208a8d18260a6c0288b1500b630fc1548883074e18d44fc8f35020208c202dc29b0d4a37ca02cc057110618d400f810880af020c0008d4318722b1c6748c95007a12946a0805116a20aa41d380d880a3020c12880648093266458e404398c6010405780510092010c08d804109f205fc21180f9049a29fa028c0410035012600084c70082011e0008cbc8087010c022c96d160d010e02080f4807700042a98001093a0e32012c1a70d2d000600090750005001e01280068037326424a8c96803308ec02c400380060f443428cca802f12dc0a64007871e37841bc40038942127455d40018032001c0008003015236540008016800f001c00cc41307620d62008c49b140d001e000849d008d000e001808700223f940088001000e006468280451691006600d80070022000c04380450685001e0088003010e2d6c001801b0022128400480071806021c648803b003201f40f9806c8023000c0438aef0086000c004804900220144043804511a50146001804300920024008804516690046000801116c901260218003010e002400380190092300c02884a51b8a2dbc60440518086000c028808719b90146001801915ca000c00480070092300c02184971b7d01260018087008600046ca8047892e361a008c41b0021010e2508042808b) (q (ReplayFast.packedGroup 2 0x19401c8daf098e406c0248299005636a45258189001a005c0008054800b000c2508009000a025401c8c3d1aa6036c013823b0046406c0098a411a9a3bb45654005800612840078c55001e000c250800700d2002c01380050c16128401289de801f002c00180390022000c35180db005d002e001849b0942) (ReplayFast.packedGroup 0 0x412403980030d46000c002800101d200f2000c0010d1e318a000c0630942))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22347 : (runProg 6 (evenMask 217) (s22347,get4 s22347 0) p22347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h77 h82 h83 h85 h89 h110 h111 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s22347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4550,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1199 u83 83) u119 119),(R (R Z6933 u77 77) u83 83),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R Z7476 u77 77) u116 116),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3462⟩,⟨⟨(R u21 (R u1 Z211 1) 21),Z4926,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1444 96),(R (R Z7078 u77 77) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2515 113),(R (R Z7579 u83 83) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨(R u10 Z479 10),Z5558,(R u10 Z479 10),(R u10 Z479 10)⟩,⟨(R u32 Z1637 32),(R Z7299 u77 77),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2958,(R (R Z7706 u89 89) u116 116),Z2958,Z2958⟩,Z4080⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6764 u77 77),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1920,Z7390,Z1920,Z1920⟩,⟨(R Z3206 u128 128),Z7800,(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4318⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4638,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u96 Z1241 96),(R Z6957 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u111 Z2234 111),(R (R Z7499 u82 82) u83 83),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3521⟩,⟨⟨Z276,Z5059,Z276,Z276⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z7097 u83 83),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7597 u83 83),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3848⟩,⟨⟨(R Z536 u9 9),(R Z6005 u116 116),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1725,(R (R Z7316 u82 82) u119 119),Z1725,Z1725⟩,⟨Z3006,(R (R Z7723 u89 89) u119 119),Z3006,Z3006⟩,Z4142⟩,⟨⟨(R Z957 u17 17),(R Z6796 u82 82),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1969,(R (R Z7410 u77 77) u82 82),Z1969,Z1969⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7819 u116 116) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4378⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4726,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u10 Z1324 10),(R Z6997 u119 119),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2315,(R Z7530 u82 82),Z2315,Z2315⟩,Z3615⟩,⟨⟨Z317,Z5224,Z317,Z317⟩,⟨(R u96 Z1546 96),(R Z7125 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2750,(R (R Z7614 u83 83) u119 119),Z2750,Z2750⟩,Z3882⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z6287,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1770,(R Z7345 u89 89),Z1770,Z1770⟩,⟨Z3082,Z7752,Z3082,Z3082⟩,Z4206⟩,⟨⟨(R u21 Z1044 21),(R Z6829 u89 89),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2041 48),(R (R (R Z7438 u77 77) u89 89) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3351,(R Z7845 u119 119),Z3351,Z3351⟩,Z4436⟩⟩,⟨⟨⟨Z184,Z4905,Z184,Z184⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7057 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z7548 u82 82) u119 119),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3666⟩,⟨⟨Z379,Z5326,Z379,Z379⟩,⟨(R u32 Z1578 32),Z7153,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2807,(R Z7630 u83 83),Z2807,Z2807⟩,Z4018⟩,⟨⟨(R u10 Z678 10),(R (R Z6433 u83 83) u119 119),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1828,(R Z7371 u116 116),Z1828,Z1828⟩,⟨Z3147,(R Z7776 u116 116),Z3147,Z3147⟩,Z4264⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6869 u116 116),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2133,(R Z7459 u77 77),Z2133,Z2133⟩,Z3418,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1210 32),(R (R Z6940 u77 77) u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2205,(R (R Z7484 u77 77) u119 119),Z2205,Z2205⟩,Z3467⟩,⟨⟨(R u65 Z227 65),Z4971,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1451 96),(R (R Z7082 u82 82) u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2519 113),(R (R Z7583 u83 83) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z5601,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u96 Z1644 96),(R (R Z7303 u77 77) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7710 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4094⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6769,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1925,Z7395,Z1925,Z1925⟩,⟨Z3211,(R Z7805 u116 116),Z3211,Z3211⟩,Z4334⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4654,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u96 Z1247 96),(R (R Z6965 u83 83) u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2247 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3533⟩,⟨⟨Z289,Z5067,Z289,Z289⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R Z7101 u83 83) u116 116),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u51 Z2636 51),(R (R Z7601 u83 83) u119 119),(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3866⟩,⟨⟨Z545,(R Z6077 u116 116),Z545,Z545⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7322 u83 83),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u51 Z3019 51),(R (R Z7728 u89 89) u119 119),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4158⟩,⟨⟨Z993,(R Z6803 u82 82),Z993,Z993⟩,⟨Z1989,(R (R Z7415 u77 77) u83 83),Z1989,Z1989⟩,⟨Z3319,(R Z7823 u119 119),Z3319,Z3319⟩,Z4390⟩⟩,⟨⟨⟨Z141,Z4736,Z141,Z141⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z7016 u116 116),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u111 Z2335 111),(R Z7534 u82 82),(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3619⟩,⟨⟨Z326,Z5233,Z326,Z326⟩,⟨(R u96 Z1556 96),(R Z7131 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2762,(R (R Z7618 u83 83) u116 116),Z2762,Z2762⟩,Z3886⟩,⟨⟨Z621,(R Z6317 u77 77),Z621,Z621⟩,⟨(R u51 Z1775 51),(R (R Z7349 u89 89) u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R Z7756 u116 116),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩,Z4218⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z6833 u89 89) u116 116),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u48 Z2050 48),(R (R Z7442 u77 77) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3376,Z4446⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4910,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),Z7061,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R Z7552 u82 82) u116 116),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3677⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5362,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1582 32),(R Z7158 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2865,(R Z7690 u89 89),Z2865,Z2865⟩,Z4046⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),Z6569,(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z7375,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z3155,Z7781,Z3155,Z3155⟩,Z4278⟩,⟨⟨(R u21 Z1149 21),(R Z6873 u116 116),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2138,(R (R Z7464 u77 77) u119 119),Z2138,Z2138⟩,Z3432,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4598,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1218 32),(R Z6945 u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2214 u47 47),(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3495⟩,⟨⟨Z261,Z4987,Z261,Z261⟩,⟨(R u96 Z1458 96),(R Z7088 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2556 113),(R (R Z7587 u83 83) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3826⟩,⟨⟨Z519,Z5634,Z519,Z519⟩,⟨(R u96 Z1652 96),(R (R Z7307 u82 82) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2984,(R (R Z7714 u89 89) u119 119),Z2984,Z2984⟩,Z4114⟩,⟨⟨Z941,Z6777,Z941,Z941⟩,⟨Z1932,(R (R Z7402 u77 77) u82 82),Z1932,Z1932⟩,⟨(R Z3234 u47 47),Z7810,(R Z3234 u47 47),(R Z3234 u47 47)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4682,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6969 u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2254 48),(R (R Z7520 u82 82) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3559⟩,⟨⟨Z296,Z5114,Z296,Z296⟩,⟨(R u32 Z1522 32),(R Z7105 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2647,(R (R Z7606 u83 83) u116 116),Z2647,Z2647⟩,Z3872⟩,⟨⟨Z557,(R Z6119 u83 83),Z557,Z557⟩,⟨Z1750,(R (R Z7326 u83 83) u116 116),Z1750,Z1750⟩,⟨Z3044,(R Z7735 u116 116),Z3044,Z3044⟩,Z4182⟩,⟨⟨Z1008,(R Z6808 u83 83),Z1008,Z1008⟩,⟨(R u111 Z2014 111),(R (R (R Z7419 u77 77) u83 83) u119 119),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z3325,Z7831,Z3325,Z3325⟩,Z4406⟩⟩,⟨⟨⟨Z159,Z4767,Z159,Z159⟩,⟨Z1374,(R Z7024 u116 116),Z1374,Z1374⟩,⟨(R u48 Z2351 48),(R Z7539 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3637⟩,⟨⟨Z336,Z5240,Z336,Z336⟩,⟨(R u96 Z1560 96),Z7138,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2780,(R (R Z7622 u83 83) u116 116),Z2780,Z2780⟩,Z3986⟩,⟨⟨Z634,(R (R Z6359 u82 82) u89 89),Z634,Z634⟩,⟨(R Z1787 u33 33),Z7355,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z3109,(R Z7764 u119 119),Z3109,Z3109⟩,Z4234⟩,⟨⟨(R u21 Z1096 21),(R Z6837 u89 89),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7447 u77 77) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3385,Z4462⟩⟩,⟨⟨⟨Z194,Z4915,Z194,Z194⟩,⟨(R u32 Z1419 32),Z7066,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u111 Z2453 111),(R (R Z7556 u82 82) u116 116),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3704⟩,⟨⟨(R u65 Z447 65),Z5453,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1602 96),(R Z7162 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R Z2892 u104 104) u116 116) u128 128),(R Z7697 u89 89),(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R (R Z2892 u104 104) u116 116) u128 128)⟩,Z4058⟩,⟨⟨(R Z747 u47 47),(R Z6725 u116 116),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1871,Z7381,Z1871,Z1871⟩,⟨Z3180,(R Z7786 u116 116),Z3180,Z3180⟩,Z4288⟩,⟨⟨(R u21 Z1161 21),(R Z6897 u119 119),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u10 Z2146 10),(R (R Z7468 u77 77) u116 116),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3439,Z4522⟩⟩⟩,⟨⟨⟨⟨Z35,Z4622,Z35,Z35⟩,⟨(R u96 Z1232 96),(R Z6951 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2229,(R (R (R Z7495 u82 82) u83 83) u116 116),Z2229,Z2229⟩,Z3514⟩,⟨⟨Z268,Z5038,Z268,Z268⟩,⟨(R u21 Z1484 21),(R Z7092 u82 82),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z7593 u83 83) u119 119),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3831⟩,⟨⟨Z531,Z5724,Z531,Z531⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7312 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2994,(R (R Z7718 u89 89) u116 116),Z2994,Z2994⟩,Z4126⟩,⟨⟨(R u51 Z946 51),(R Z6784 u77 77),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1950,(R (R Z7406 u77 77) u82 82),Z1950,Z1950⟩,⟨(R u111 Z3253 111),Z7815,(R u111 Z3253 111),(R u111 Z3253 111)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4706,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1312,(R Z6991 u89 89),Z1312,Z1312⟩,⟨Z2295,(R Z7524 u82 82),Z2295,Z2295⟩,Z3575⟩,⟨⟨Z300,Z5197,Z300,Z300⟩,⟨(R u32 Z1532 32),(R Z7120 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2724 113),(R Z7610 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3877⟩,⟨⟨(R Z564 u67 67),(R Z6155 u119 119),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1761,(R Z7330 u83 83),Z1761,Z1761⟩,⟨(R Z3051 u115 115),Z7746,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4196⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z6814 u83 83) u119 119),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u48 Z2032 48),(R (R Z7434 u77 77) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3333,(R Z7836 u116 116),Z3333,Z3333⟩,Z4422⟩⟩,⟨⟨⟨Z165,Z4771,Z165,Z165⟩,⟨Z1383,(R Z7032 u119 119),Z1383,Z1383⟩,⟨(R u48 Z2363 48),(R Z7544 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3658⟩,⟨⟨(R Z352 u67 67),Z5258,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1574 32),(R Z7146 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2785,(R Z7626 u83 83),Z2785,Z2785⟩,Z4002⟩,⟨⟨(R Z644 u9 9),(R (R Z6405 u83 83) u89 89),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7364 u116 116),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7771,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4250⟩,⟨⟨(R u21 Z1105 21),Z6846,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2121,(R Z7453 u77 77),Z2121,Z2121⟩,Z3395,Z4478⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4920,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1426 32),(R Z7073 u77 77),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u113 Z2507 113),(R (R Z7562 u82 82) u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3722⟩,⟨⟨(R u10 Z475 10),Z5495,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1606 96),(R (R Z7294 u77 77) u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2930 113),(R Z7702 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4068⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z6735 u83 83),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7385 u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3189,(R Z7793 u119 119),Z3189,Z3189⟩,Z4302⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6926 u116 116),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7472 u77 77),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3449,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4562,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R Z6935 u77 77) u89 89),(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2189,(R (R Z7478 u77 77) u116 116),Z2189,Z2189⟩,Z3463⟩,⟨⟨(R u1 Z212 1),Z4929,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1445 96),(R Z7079 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2516 113),(R (R Z7580 u83 83) u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z5571,(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,⟨(R u32 Z1639 32),(R Z7300 u77 77),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2959,(R Z7707 u89 89),Z2959,Z2959⟩,Z4082⟩,⟨⟨Z894,(R Z6765 u82 82),Z894,Z894⟩,⟨Z1922,(R Z7392 u119 119),Z1922,Z1922⟩,⟨(R (R Z3207 u110 110) u128 128),Z7801,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1242 96),(R (R Z6960 u83 83) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2235,(R (R Z7500 u82 82) u83 83),Z2235,Z2235⟩,Z3522⟩,⟨⟨Z277,Z5060,Z277,Z277⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7098 u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7598 u83 83),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3854⟩,⟨⟨(R Z538 u9 9),Z6029,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1727,(R Z7317 u82 82),Z1727,Z1727⟩,⟨(R u51 Z3008 51),(R Z7724 u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4146⟩,⟨⟨Z989,(R Z6797 u82 82),Z989,Z989⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z7412 u77 77) u83 83) u89 89),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7820 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4730,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u10 Z1327 10),Z6998,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2319 u47 47),(R Z7531 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3616⟩,⟨⟨Z318,Z5225,Z318,Z318⟩,⟨(R u96 Z1547 96),(R Z7126 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2754,(R Z7615 u83 83),Z2754,Z2754⟩,Z3883⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z6293 u77 77) u82 82),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u51 Z1771 51),(R Z7346 u89 89),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z7753,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩,Z4210⟩,⟨⟨(R u21 Z1045 21),(R Z6830 u89 89),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u48 Z2044 48),(R (R Z7439 u77 77) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3359,(R Z7850 u119 119),Z3359,Z3359⟩,Z4438⟩⟩,⟨⟨⟨Z185,Z4906,Z185,Z185⟩,⟨(R Z1409 u89 89),Z7058,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7549 u82 82),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3668⟩,⟨⟨Z380,Z5328,Z380,Z380⟩,⟨(R u32 Z1579 32),(R Z7154 u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2841,(R Z7632 u83 83),Z2841,Z2841⟩,Z4022⟩,⟨⟨Z695,(R Z6497 u89 89),Z695,Z695⟩,⟨Z1834,Z7372,Z1834,Z1834⟩,⟨Z3152,Z7777,Z3152,Z3152⟩,Z4266⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z6870 u116 116) u119 119),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2134,(R Z7460 u77 77),Z2134,Z2134⟩,Z3420,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1212 32),(R Z6941 u77 77),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2209,(R (R Z7485 u77 77) u119 119),Z2209,Z2209⟩,Z3488⟩,⟨⟨(R u65 Z233 65),Z4979,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1452 96),(R (R Z7084 u82 82) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R (R Z7584 u83 83) u89 89) u119 119),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3764⟩,⟨⟨Z512,Z5603,Z512,Z512⟩,⟨(R u96 Z1645 96),(R Z7304 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7711 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4098⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6770,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1929,Z7397,Z1929,Z1929⟩,⟨Z3222,(R Z7806 u116 116),Z3222,Z3222⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1255,(R Z6966 u83 83),Z1255,Z1255⟩,⟨(R u48 Z2248 48),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3540⟩,⟨⟨Z293,Z5069,Z293,Z293⟩,⟨Z1519,(R Z7102 u83 83),Z1519,Z1519⟩,⟨(R u51 Z2638 51),(R Z7602 u83 83),(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3868⟩,⟨⟨Z548,Z6081,Z548,Z548⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7323 u83 83),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z3031,(R (R Z7729 u89 89) u119 119),Z3031,Z3031⟩,Z4162⟩,⟨⟨Z999,(R Z6804 u82 82),Z999,Z999⟩,⟨Z1990,(R (R Z7416 u77 77) u83 83),Z1990,Z1990⟩,⟨Z3321,Z7826,Z3321,Z3321⟩,Z4394⟩⟩,⟨⟨⟨Z149,Z4737,Z149,Z149⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z7018 u119 119),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2338,(R (R Z7535 u82 82) u119 119),Z2338,Z2338⟩,Z3620⟩,⟨⟨Z328,Z5235,Z328,Z328⟩,⟨(R u96 Z1557 96),(R Z7133 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2771,(R (R (R Z7619 u83 83) u116 116) u119 119),Z2771,Z2771⟩,Z3974⟩,⟨⟨Z622,(R (R Z6349 u82 82) u83 83),Z622,Z622⟩,⟨(R u51 Z1782 51),(R Z7350 u89 89),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R (R (R Z3104 u108 108) u116 116) u128 128),(R Z7758 u116 116),(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R (R Z3104 u108 108) u116 116) u128 128)⟩,Z4222⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z6834 u89 89),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2083,(R (R Z7443 u77 77) u89 89),Z2083,Z2083⟩,Z3378,Z4450⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4911,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1413,Z7063,Z1413,Z1413⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R (R Z7553 u82 82) u116 116) u119 119),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3697⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5372,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1599 96),(R (R Z7159 u116 116) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2866,(R (R Z7691 u89 89) u116 116),Z2866,Z2866⟩,Z4050⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z6697 u119 119),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7376,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3156,(R Z7782 u116 116),Z3156,Z3156⟩,Z4280⟩,⟨⟨(R u21 Z1151 21),(R Z6887 u82 82),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2141,(R Z7465 u77 77),Z2141,Z2141⟩,Z3433,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4606,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1219 32),(R (R Z6946 u82 82) u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u111 Z2226 111),(R (R Z7491 u82 82) u83 83),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3496⟩,⟨⟨Z262,Z4989,Z262,Z262⟩,⟨Z1466,(R (R Z7089 u82 82) u116 116),Z1466,Z1466⟩,⟨(R (R Z2574 u82 82) u116 116),(R Z7589 u83 83),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,Z3828⟩,⟨⟨Z522,Z5646,Z522,Z522⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7309 u82 82) u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2985,(R Z7715 u89 89),Z2985,Z2985⟩,Z4118⟩,⟨⟨Z942,Z6778,Z942,Z942⟩,⟨Z1934,(R (R Z7403 u77 77) u82 82),Z1934,Z1934⟩,⟨(R Z3235 u47 47),(R Z7812 u119 119),(R Z3235 u47 47),(R Z3235 u47 47)⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4686,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6983 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2255 48),(R (R Z7521 u82 82) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3560⟩,⟨⟨Z297,Z5116,Z297,Z297⟩,⟨(R u32 Z1523 32),(R Z7106 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2648,(R Z7607 u83 83),Z2648,Z2648⟩,Z3873⟩,⟨⟨(R Z559 u67 67),Z6133,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1752,(R Z7327 u83 83),Z1752,Z1752⟩,⟨(R Z3046 u115 115),Z7741,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4186⟩,⟨⟨Z1010,(R Z6809 u83 83),Z1010,Z1010⟩,⟨Z2016,(R (R Z7420 u77 77) u83 83),Z2016,Z2016⟩,⟨Z3326,Z7832,Z3326,Z3326⟩,Z4410⟩⟩,⟨⟨⟨Z160,Z4768,Z160,Z160⟩,⟨Z1375,(R Z7027 u119 119),Z1375,Z1375⟩,⟨(R u48 Z2359 48),(R (R Z7540 u82 82) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3639⟩,⟨⟨(R Z347 u67 67),Z5241,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1561 96),(R Z7141 u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2781,(R (R Z7623 u83 83) u119 119),Z2781,Z2781⟩,Z3990⟩,⟨⟨(R Z639 u9 9),(R Z6365 u82 82),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R Z1812 u115 115),(R Z7356 u116 116),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z3115,(R Z7765 u119 119),Z3115,Z3115⟩,Z4238⟩,⟨⟨(R u21 Z1099 21),Z6839,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7449 u77 77) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3386,Z4466⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4916,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1420 32),(R (R Z7068 u77 77) u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2467 48),(R (R Z7557 u82 82) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3706⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z5459,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u96 Z1603 96),(R Z7163 u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2921 113),(R Z7698 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4062⟩,⟨⟨(R Z748 u47 47),Z6732,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1873,Z7382,Z1873,Z1873⟩,⟨Z3181,(R Z7787 u119 119),Z3181,Z3181⟩,Z4290⟩,⟨⟨(R u21 Z1164 21),(R Z6917 u77 77),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u10 Z2152 10),(R Z7469 u77 77),(R u10 Z2152 10),(R u10 Z2152 10)⟩,Z3445,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4626,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u96 Z1235 96),(R (R Z6953 u82 82) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2230,(R (R Z7496 u82 82) u83 83),Z2230,Z2230⟩,Z3515⟩,⟨⟨Z270,Z5053,Z270,Z270⟩,⟨Z1485,(R Z7093 u82 82),Z1485,Z1485⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7594 u83 83),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3832⟩,⟨⟨Z532,Z5733,Z532,Z532⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7313 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2997,(R (R (R Z7719 u89 89) u116 116) u119 119),Z2997,Z2997⟩,Z4130⟩,⟨⟨Z953,(R (R Z6787 u77 77) u116 116),Z953,Z953⟩,⟨Z1956,(R (R (R Z7407 u77 77) u82 82) u119 119),Z1956,Z1956⟩,⟨(R u111 Z3256 111),Z7816,(R u111 Z3256 111),(R u111 Z3256 111)⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4710,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u10 Z1315 10),Z6993,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2312,(R (R Z7525 u82 82) u116 116),Z2312,Z2312⟩,Z3591⟩,⟨⟨Z308,Z5208,Z308,Z308⟩,⟨(R u32 Z1533 32),(R (R Z7122 u89 89) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2734,(R Z7611 u83 83),Z2734,Z2734⟩,Z3879⟩,⟨⟨Z565,(R Z6237 u82 82),Z565,Z565⟩,⟨Z1762,(R Z7331 u83 83),Z1762,Z1762⟩,⟨Z3052,Z7747,Z3052,Z3052⟩,Z4198⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R Z6815 u83 83),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2035 48),(R (R Z7435 u77 77) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3335,(R (R Z7837 u116 116) u119 119),Z3335,Z3335⟩,Z4426⟩⟩,⟨⟨⟨Z178,Z4773,Z178,Z178⟩,⟨Z1385,(R Z7053 u77 77),Z1385,Z1385⟩,⟨(R u48 Z2364 48),(R Z7545 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3660⟩,⟨⟨Z374,Z5259,Z374,Z374⟩,⟨(R u32 Z1575 32),(R Z7148 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2795,(R (R Z7627 u83 83) u119 119),Z2795,Z2795⟩,Z4006⟩,⟨⟨Z671,(R Z6413 u83 83),Z671,Z671⟩,⟨Z1818,(R Z7366 u119 119),Z1818,Z1818⟩,⟨Z3134,Z7773,Z3134,Z3134⟩,Z4254⟩,⟨⟨Z1114,(R Z6850 u116 116),Z1114,Z1114⟩,⟨Z2122,(R Z7454 u77 77),Z2122,Z2122⟩,Z3397,Z4482⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4922,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1430 32),(R Z7074 u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2508 113),(R (R Z7563 u82 82) u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩,⟨⟨(R u10 Z476 10),Z5520,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨(R u96 Z1607 96),(R (R Z7296 u77 77) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2933 113),(R Z7703 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4070⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6737 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7386 u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z3191,(R Z7797 u116 116),Z3191,Z3191⟩,Z4306⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z6927,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z7473 u77 77),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,Z3451,Z4538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4566,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1201,(R Z6936 u77 77),Z1201,Z1201⟩,⟨Z2203,(R (R Z7479 u77 77) u119 119),Z2203,Z2203⟩,Z3464⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z4933,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1446 96),(R Z7080 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2517 113),(R (R Z7581 u83 83) u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3760⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z5592,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨(R u32 Z1642 32),(R (R Z7301 u77 77) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2962,(R (R Z7708 u89 89) u119 119),Z2962,Z2962⟩,Z4086⟩,⟨⟨Z897,(R Z6766 u83 83),Z897,Z897⟩,⟨Z1923,(R Z7393 u119 119),Z1923,Z1923⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7803 u116 116),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4646,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1244 96),(R Z6962 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2239 u108 108),(R (R Z7512 u82 82) u89 89),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3524⟩,⟨⟨Z287,Z5063,Z287,Z287⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z7099 u83 83),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7599 u83 83) u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3860⟩,⟨⟨Z541,(R Z6045 u82 82),Z541,Z541⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7318 u82 82),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z3009,(R Z7726 u89 89),Z3009,Z3009⟩,Z4150⟩,⟨⟨Z990,(R (R Z6800 u82 82) u116 116),Z990,Z990⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7413 u77 77) u83 83),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7821 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7003 u116 116),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u111 Z2332 111),(R Z7532 u82 82),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3617⟩,⟨⟨Z320,Z5226,Z320,Z320⟩,⟨(R u96 Z1548 96),Z7129,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7616 u83 83),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3884⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z6299 u77 77) u83 83),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1772,(R (R Z7347 u89 89) u116 116),Z1772,Z1772⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z7754 u116 116),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩,Z4212⟩,⟨⟨(R u21 Z1050 21),(R Z6831 u89 89),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u48 Z2045 48),(R (R (R Z7440 u77 77) u89 89) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3372,(R Z7851 u119 119),Z3372,Z3372⟩,Z4442⟩⟩,⟨⟨⟨Z186,Z4907,Z186,Z186⟩,⟨(R (R Z1410 u83 83) u89 89),Z7059,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7550 u82 82),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3670⟩,⟨⟨Z385,Z5339,Z385,Z385⟩,⟨(R u32 Z1580 32),Z7155,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2853,(R Z7688 u89 89),Z2853,Z2853⟩,Z4034⟩,⟨⟨(R (R (R (R Z719 u74 74) u77 77) u80 80) u110 110),(R Z6501 u89 89),(R (R (R (R Z719 u74 74) u77 77) u80 80) u110 110),(R (R (R (R Z719 u74 74) u77 77) u80 80) u110 110)⟩,⟨Z1843,(R Z7373 u119 119),Z1843,Z1843⟩,⟨Z3153,Z7779,Z3153,Z3153⟩,Z4270⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z6871 u116 116),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2135,(R Z7461 u77 77),Z2135,Z2135⟩,Z3424,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1215 32),(R Z6943 u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2210 u47 47),(R Z7487 u77 77),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3491⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4982,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1456 96),(R Z7085 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2553 113),(R (R Z7585 u83 83) u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3816⟩,⟨⟨Z517,Z5624,Z517,Z517⟩,⟨(R u96 Z1648 96),(R Z7305 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2973,(R (R Z7712 u89 89) u116 116),Z2973,Z2973⟩,Z4102⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6771,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1930,(R (R (R Z7398 u77 77) u82 82) u83 83),Z1930,Z1930⟩,⟨(R Z3232 u47 47),(R Z7807 u116 116),(R Z3232 u47 47),(R Z3232 u47 47)⟩,Z4338⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6967 u83 83) u119 119),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2249 48),(R (R Z7517 u82 82) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3553⟩,⟨⟨Z294,Z5072,Z294,Z294⟩,⟨(R u32 Z1520 32),(R (R Z7103 u83 83) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2645,(R Z7603 u83 83),Z2645,Z2645⟩,Z3869⟩,⟨⟨Z550,(R Z6113 u82 82),Z550,Z550⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7324 u83 83),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z3032,(R Z7730 u89 89),Z3032,Z3032⟩,Z4166⟩,⟨⟨Z1004,(R Z6805 u82 82),Z1004,Z1004⟩,⟨Z1993,(R (R (R Z7417 u77 77) u83 83) u116 116),Z1993,Z1993⟩,⟨Z3323,(R Z7828 u119 119),Z3323,Z3323⟩,Z4398⟩⟩,⟨⟨⟨Z150,Z4740,Z150,Z150⟩,⟨Z1360,(R Z7022 u116 116),Z1360,Z1360⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z7536 u82 82),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z3632⟩,⟨⟨Z334,Z5236,Z334,Z334⟩,⟨(R u96 Z1558 96),Z7135,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2774,(R (R Z7620 u83 83) u116 116),Z2774,Z2774⟩,Z3978⟩,⟨⟨Z626,(R (R Z6351 u82 82) u83 83),Z626,Z626⟩,⟨Z1783,(R Z7351 u89 89),Z1783,Z1783⟩,⟨Z3105,(R Z7759 u119 119),Z3105,Z3105⟩,Z4226⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R Z6835 u89 89) u119 119),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2084,(R Z7445 u77 77),Z2084,Z2084⟩,Z3380,Z4452⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4912,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1414 32),(R Z7064 u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z7554 u82 82) u116 116),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3701⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5432,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1600 96),(R Z7160 u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R (R (R Z2887 u104 104) u116 116) u119 119) u128 128),(R (R Z7693 u89 89) u119 119),(R (R (R (R Z2887 u104 104) u116 116) u119 119) u128 128),(R (R (R (R Z2887 u104 104) u116 116) u119 119) u128 128)⟩,Z4052⟩,⟨⟨Z724,(R Z6720 u89 89),Z724,Z724⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z7377 u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z3157,(R (R Z7783 u116 116) u119 119),Z3157,Z3157⟩,Z4282⟩,⟨⟨(R u21 Z1159 21),(R Z6890 u89 89),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2144,(R Z7466 u77 77),Z2144,Z2144⟩,Z3434,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1221 32),(R (R Z6948 u82 82) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u111 Z2227 111),(R (R Z7493 u82 82) u83 83),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3500⟩,⟨⟨Z263,Z4996,Z263,Z263⟩,⟨(R u21 Z1477 21),(R Z7090 u82 82),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u51 (R u49 Z2576 49) 51),(R Z7590 u83 83),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,Z3829⟩,⟨⟨Z529,Z5662,Z529,Z529⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7310 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2991,(R Z7716 u89 89),Z2991,Z2991⟩,Z4122⟩,⟨⟨(R u51 Z943 51),(R (R Z6780 u77 77) u83 83),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1943,(R (R Z7404 u77 77) u82 82),Z1943,Z1943⟩,⟨(R Z3236 u47 47),(R Z7813 u119 119),(R Z3236 u47 47),(R Z3236 u47 47)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4690,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1307,(R Z6985 u89 89),Z1307,Z1307⟩,⟨(R u48 Z2260 48),(R Z7522 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3561⟩,⟨⟨Z298,Z5122,Z298,Z298⟩,⟨(R u32 Z1530 32),(R Z7118 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2712 113),(R (R Z7608 u83 83) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3874⟩,⟨⟨(R Z560 u67 67),Z6137,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1759,(R (R Z7328 u83 83) u119 119),Z1759,Z1759⟩,⟨(R Z3047 u115 115),(R Z7742 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4190⟩,⟨⟨Z1014,(R (R Z6812 u83 83) u116 116),Z1014,Z1014⟩,⟨(R u111 Z2018 111),(R (R Z7421 u77 77) u83 83),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3327,(R (R Z7833 u116 116) u119 119),Z3327,Z3327⟩,Z4414⟩⟩,⟨⟨⟨Z161,Z4769,Z161,Z161⟩,⟨Z1376,Z7028,Z1376,Z1376⟩,⟨(R u48 Z2360 48),(R (R Z7542 u82 82) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3641⟩,⟨⟨(R Z348 u67 67),Z5242,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1572,Z7143,Z1572,Z1572⟩,⟨Z2782,(R Z7624 u83 83),Z2782,Z2782⟩,Z3994⟩,⟨⟨(R Z640 u9 9),(R Z6381 u82 82),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7358 u119 119),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3121,Z7769,Z3121,Z3121⟩,Z4242⟩,⟨⟨(R u21 Z1101 21),Z6841,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7451 u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3388,Z4470⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4917,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1424 32),(R (R Z7069 u77 77) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2469 48),(R Z7559 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3716⟩,⟨⟨(R u10 Z471 10),Z5480,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1604 96),(R Z7168 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2924 113),(R (R Z7699 u89 89) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4064⟩,⟨⟨(R Z749 u47 47),(R Z6733 u77 77),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1880,(R Z7383 u116 116),Z1880,Z1880⟩,⟨Z3182,(R Z7791 u119 119),Z3182,Z3182⟩,Z4294⟩,⟨⟨Z1167,(R Z6921 u89 89),Z1167,Z1167⟩,⟨(R u10 Z2156 10),(R (R Z7470 u77 77) u119 119),(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3446,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4630,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1236 96),(R Z6954 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u111 Z2232 111),(R (R (R Z7497 u82 82) u83 83) u119 119),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3517⟩,⟨⟨Z272,Z5057,Z272,Z272⟩,⟨(R u21 Z1486 21),(R Z7094 u82 82),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7595 u83 83),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3842⟩,⟨⟨(R Z533 u9 9),(R Z5973 u82 82),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1712,(R (R Z7314 u82 82) u116 116),Z1712,Z1712⟩,⟨Z2999,(R (R Z7720 u89 89) u116 116),Z2999,Z2999⟩,Z4134⟩,⟨⟨(R u51 Z955 51),(R (R Z6793 u82 82) u83 83),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1957,(R (R Z7408 u77 77) u82 82),Z1957,Z1957⟩,⟨(R (R Z3259 u119 119) u128 128),Z7817,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4714,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1316,(R Z6995 u116 116),Z1316,Z1316⟩,⟨Z2313,(R (R Z7527 u82 82) u119 119),Z2313,Z2313⟩,Z3613⟩,⟨⟨Z309,Z5222,Z309,Z309⟩,⟨(R u32 Z1534 32),(R Z7123 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2748,(R (R Z7612 u83 83) u116 116),Z2748,Z2748⟩,Z3880⟩,⟨⟨(R u10 Z567 10),Z6257,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1763,(R Z7343 u89 89),Z1763,Z1763⟩,⟨Z3075,(R Z7748 u116 116),Z3075,Z3075⟩,Z4200⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R Z6816 u83 83),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2038 48),(R (R Z7436 u77 77) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3339,(R (R Z7838 u116 116) u119 119),Z3339,Z3339⟩,Z4430⟩⟩,⟨⟨⟨Z179,Z4812,Z179,Z179⟩,⟨Z1405,(R Z7054 u82 82),Z1405,Z1405⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7546 u82 82) u116 116),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3661⟩,⟨⟨Z377,Z5266,Z377,Z377⟩,⟨(R u32 Z1576 32),Z7150,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2796,(R (R Z7628 u83 83) u119 119),Z2796,Z2796⟩,Z4010⟩,⟨⟨(R u10 Z676 10),(R Z6417 u83 83),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1821,Z7368,Z1821,Z1821⟩,⟨Z3135,Z7774,Z3135,Z3135⟩,Z4258⟩,⟨⟨Z1121,(R Z6857 u116 116),Z1121,Z1121⟩,⟨Z2130,(R (R Z7455 u77 77) u116 116),Z2130,Z2130⟩,Z3412,Z4486⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4923,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1432 32),(R Z7075 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u113 Z2509 113),(R Z7566 u82 82),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3741⟩,⟨⟨(R u10 Z477 10),Z5531,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨(R u32 Z1630 32),(R Z7297 u77 77),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2936 113),(R Z7704 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4074⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6741,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1911,(R Z7388 u119 119),Z1911,Z1911⟩,⟨Z3202,Z7798,Z3202,Z3202⟩,Z4310⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z6929,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R Z7474 u77 77) u116 116),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3452,Z4542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1206 32),(R Z6937 u77 77),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2204,(R Z7482 u77 77),Z2204,Z2204⟩,Z3465⟩,⟨⟨(R u65 Z221 65),Z4962,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1450 96),(R Z7081 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2518 113),(R (R (R Z7582 u83 83) u89 89) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3761⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z5597,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u96 Z1643 96),(R Z7302 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2965,(R Z7709 u89 89),Z2965,Z2965⟩,Z4090⟩,⟨⟨Z900,(R Z6768 u89 89),Z900,Z900⟩,⟨Z1924,(R Z7394 u119 119),Z1924,Z1924⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7804 u116 116) u119 119),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,Z4332⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4650,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u96 Z1245 96),(R Z6963 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2243 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3525⟩,⟨⟨Z288,Z5065,Z288,Z288⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z7100 u83 83),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7600 u83 83),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3861⟩,⟨⟨Z544,Z6065,Z544,Z544⟩,⟨(R Z1734 u33 33),(R (R Z7321 u83 83) u89 89),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z3018,(R (R Z7727 u89 89) u119 119),Z3018,Z3018⟩,Z4154⟩,⟨⟨Z992,(R (R Z6802 u82 82) u119 119),Z992,Z992⟩,⟨Z1977,(R (R Z7414 u77 77) u83 83),Z1977,Z1977⟩,⟨Z3317,(R Z7822 u116 116),Z3317,Z3317⟩,Z4386⟩⟩,⟨⟨⟨Z113,Z4734,Z113,Z113⟩,⟨(R (R Z1355 u82 82) u89 89),Z7014,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u111 Z2333 111),(R (R Z7533 u82 82) u116 116),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3618⟩,⟨⟨Z321,Z5232,Z321,Z321⟩,⟨(R u96 Z1549 96),Z7130,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7617 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3885⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z6313 u77 77),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u51 Z1773 51),(R Z7348 u89 89),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7755 u116 116) u119 119),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4214⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z6832 u89 89),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2047 48),(R (R Z7441 u77 77) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3375,Z4444⟩⟩,⟨⟨⟨Z187,Z4908,Z187,Z187⟩,⟨(R Z1411 u83 83),Z7060,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7551 u82 82),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3675⟩,⟨⟨Z391,Z5351,Z391,Z391⟩,⟨(R u32 Z1581 32),Z7157,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2864,(R Z7689 u89 89),Z2864,Z2864⟩,Z4042⟩,⟨⟨(R (R (R (R Z720 u74 74) u77 77) u80 80) u110 110),(R Z6525 u89 89),(R (R (R (R Z720 u74 74) u77 77) u80 80) u110 110),(R (R (R (R Z720 u74 74) u77 77) u80 80) u110 110)⟩,⟨Z1848,Z7374,Z1848,Z1848⟩,⟨Z3154,Z7780,Z3154,Z3154⟩,Z4274⟩,⟨⟨Z1148,(R Z6872 u116 116),Z1148,Z1148⟩,⟨Z2136,(R (R Z7462 u77 77) u116 116),Z2136,Z2136⟩,Z3427,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4590,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1216 32),(R Z6944 u77 77),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2212 u47 47),(R Z7488 u77 77),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3493⟩,⟨⟨Z247,Z4985,Z247,Z247⟩,⟨(R u96 Z1457 96),(R Z7087 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2554 113),(R (R Z7586 u83 83) u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3823⟩,⟨⟨Z518,Z5631,Z518,Z518⟩,⟨(R u96 Z1649 96),(R Z7306 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2983,(R Z7713 u89 89),Z2983,Z2983⟩,Z4106⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6773 u116 116),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1931,(R (R (R Z7400 u77 77) u82 82) u89 89),Z1931,Z1931⟩,⟨Z3233,(R Z7808 u119 119),Z3233,Z3233⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4678,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6968 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2253 48),(R (R (R Z7518 u82 82) u89 89) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3557⟩,⟨⟨Z295,Z5101,Z295,Z295⟩,⟨(R u32 Z1521 32),(R Z7104 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2646,(R Z7605 u83 83),Z2646,Z2646⟩,Z3870⟩,⟨⟨Z551,(R Z6115 u82 82),Z551,Z551⟩,⟨Z1749,(R Z7325 u83 83),Z1749,Z1749⟩,⟨Z3035,(R Z7732 u89 89),Z3035,Z3035⟩,Z4170⟩,⟨⟨Z1005,(R (R Z6807 u83 83) u89 89),Z1005,Z1005⟩,⟨Z1996,(R (R Z7418 u77 77) u83 83),Z1996,Z1996⟩,⟨Z3324,(R Z7829 u119 119),Z3324,Z3324⟩,Z4402⟩⟩,⟨⟨⟨Z158,Z4751,Z158,Z158⟩,⟨Z1362,(R (R Z7023 u116 116) u119 119),Z1362,Z1362⟩,⟨(R u48 Z2349 48),(R Z7537 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3635⟩,⟨⟨Z335,Z5239,Z335,Z335⟩,⟨(R u96 Z1559 96),Z7136,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2775,(R (R Z7621 u83 83) u116 116),Z2775,Z2775⟩,Z3982⟩,⟨⟨Z628,(R (R Z6357 u82 82) u89 89),Z628,Z628⟩,⟨(R u51 Z1785 51),Z7353,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨Z3108,(R Z7763 u119 119),Z3108,Z3108⟩,Z4230⟩,⟨⟨Z1095,(R Z6836 u89 89),Z1095,Z1095⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7446 u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3384,Z4454⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4913,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1418 32),Z7065,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z7555 u82 82) u116 116),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3703⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5450,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1601 96),(R Z7161 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R (R (R Z2891 u104 104) u116 116) u119 119) u128 128),(R Z7696 u89 89),(R (R (R (R Z2891 u104 104) u116 116) u119 119) u128 128),(R (R (R (R Z2891 u104 104) u116 116) u119 119) u128 128)⟩,Z4054⟩,⟨⟨Z735,Z6721,Z735,Z735⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z7379 u119 119),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z3158,(R Z7784 u116 116),Z3158,Z3158⟩,Z4286⟩,⟨⟨(R u21 Z1160 21),Z6896,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u10 Z2145 10),(R Z7467 u77 77),(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3436,Z4516⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4618,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u96 Z1229 96),(R Z6949 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u111 Z2228 111),(R (R Z7494 u82 82) u83 83),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3510⟩,⟨⟨Z267,Z5025,Z267,Z267⟩,⟨(R u21 Z1483 21),(R (R Z7091 u82 82) u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z7591 u83 83) u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3830⟩,⟨⟨Z530,Z5666,Z530,Z530⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7311 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2993,(R Z7717 u89 89),Z2993,Z2993⟩,Z4124⟩,⟨⟨(R u51 Z945 51),(R (R Z6782 u77 77) u89 89),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1948,(R (R (R Z7405 u77 77) u82 82) u116 116),Z1948,Z1948⟩,⟨(R u111 Z3249 111),(R Z7814 u119 119),(R u111 Z3249 111),(R u111 Z3249 111)⟩,Z4354⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4702,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1309,(R Z6987 u89 89),Z1309,Z1309⟩,⟨(R u48 Z2261 48),(R Z7523 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3572⟩,⟨⟨Z299,Z5194,Z299,Z299⟩,⟨(R u32 Z1531 32),(R Z7119 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2713 113),(R Z7609 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3875⟩,⟨⟨(R Z562 u67 67),(R Z6153 u119 119),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1760,(R Z7329 u83 83),Z1760,Z1760⟩,⟨(R Z3049 u115 115),(R Z7744 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4194⟩,⟨⟨Z1015,(R Z6813 u83 83),Z1015,Z1015⟩,⟨(R u111 Z2021 111),(R (R Z7422 u77 77) u83 83),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3328,(R Z7834 u116 116),Z3328,Z3328⟩,Z4418⟩⟩,⟨⟨⟨Z163,Z4770,Z163,Z163⟩,⟨Z1380,Z7029,Z1380,Z1380⟩,⟨(R u48 Z2362 48),(R Z7543 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3651⟩,⟨⟨(R Z349 u67 67),Z5248,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1573 32),Z7145,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2783,(R Z7625 u83 83),Z2783,Z2783⟩,Z3998⟩,⟨⟨(R Z643 u9 9),(R Z6393 u82 82),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7360,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7770 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4246⟩,⟨⟨(R u21 Z1102 21),(R Z6842 u116 116),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2113,(R Z7452 u77 77),Z2113,Z2113⟩,Z3392,Z4474⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4919,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1425 32),(R (R Z7071 u77 77) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7561 u82 82) u119 119),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3719⟩,⟨⟨(R u10 Z472 10),Z5487,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1605 96),(R Z7169 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2927 113),(R (R Z7701 u89 89) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4066⟩,⟨⟨(R u111 Z768 111),(R Z6734 u82 82),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7384 u116 116) u119 119),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z3184,(R Z7792 u119 119),Z3184,Z3184⟩,Z4298⟩,⟨⟨Z1173,Z6922,Z1173,Z1173⟩,⟨Z2170,(R Z7471 u77 77),Z2170,Z2170⟩,Z3447,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4634,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1238 96),(R (R Z6955 u82 82) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u111 Z2233 111),(R (R Z7498 u82 82) u83 83),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3519⟩,⟨⟨Z275,Z5058,Z275,Z275⟩,⟨Z1489,(R (R Z7096 u83 83) u89 89),Z1489,Z1489⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7596 u83 83),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3847⟩,⟨⟨(R Z534 u9 9),(R Z5977 u83 83),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1723,(R Z7315 u82 82),Z1723,Z1723⟩,⟨Z3005,(R (R Z7721 u89 89) u116 116),Z3005,Z3005⟩,Z4138⟩,⟨⟨(R u51 Z956 51),(R (R Z6795 u82 82) u89 89),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1960,(R (R Z7409 u77 77) u82 82),Z1960,Z1960⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7818 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4718,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u10 Z1317 10),Z6996,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2314,(R Z7529 u82 82),Z2314,Z2314⟩,Z3614⟩,⟨⟨Z310,Z5223,Z310,Z310⟩,⟨(R u32 Z1535 32),(R (R Z7124 u89 89) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2749,(R Z7613 u83 83),Z2749,Z2749⟩,Z3881⟩,⟨⟨Z590,Z6285,Z590,Z590⟩,⟨Z1765,(R Z7344 u89 89),Z1765,Z1765⟩,⟨Z3077,(R Z7750 u119 119),Z3077,Z3077⟩,Z4202⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z6817 u83 83),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2039 48),(R (R Z7437 u77 77) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3340,(R (R Z7839 u116 116) u119 119),Z3340,Z3340⟩,Z4434⟩⟩,⟨⟨⟨Z180,Z4904,Z180,Z180⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7055 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7547 u82 82),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3665⟩,⟨⟨Z378,Z5271,Z378,Z378⟩,⟨(R u32 Z1577 32),Z7151,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2797,(R (R Z7629 u83 83) u119 119),Z2797,Z2797⟩,Z4014⟩,⟨⟨(R u10 Z677 10),(R (R Z6425 u83 83) u116 116),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1822,Z7370,Z1822,Z1822⟩,⟨Z3141,Z7775,Z3141,Z3141⟩,Z4262⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6859 u119 119),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2131,(R (R Z7457 u77 77) u119 119),Z2131,Z2131⟩,Z3417,Z4490⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4924,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1440 96),(R Z7077 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2510 113),(R (R Z7578 u83 83) u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩,⟨⟨(R u10 Z478 10),Z5537,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1632 32),(R Z7298 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2946,(R Z7705 u89 89),Z2946,Z2946⟩,Z4078⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6744 u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1919,Z7389,Z1919,Z1919⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7799 u119 119),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩,Z4314⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6930,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R (R Z7475 u77 77) u116 116) u119 119),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3460,Z4546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22347 ok22347)
