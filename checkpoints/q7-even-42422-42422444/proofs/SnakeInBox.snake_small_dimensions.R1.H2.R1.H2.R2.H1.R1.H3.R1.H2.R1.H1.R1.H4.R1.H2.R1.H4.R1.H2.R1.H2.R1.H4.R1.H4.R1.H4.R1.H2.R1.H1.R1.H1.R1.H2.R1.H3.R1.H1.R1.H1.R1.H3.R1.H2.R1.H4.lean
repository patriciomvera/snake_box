import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s13163 : Store4 := (node (node (node (node (node (lf 1122313) (lf 119310502125705) (lf 1056889) (lf 8043699246124900122670)) (node (lf 10330573028833030774792) (lf 103367511432038939215151126) (lf 3359055) (lf 10805690382)) (node (lf 1425580) (lf 2105553) (lf 98966515908636) (lf 141302814277714)) (node (lf 137451705696443) (lf 9298276040563618513108) (lf 117661435084876) (lf 137451705696443))) (node (node (lf 1207006484530069517) (lf 5167996941) (lf 3162383) (lf 9298122885732774887482)) (node (lf 86441664369572614550798350) (lf 16711885013) (lf 3178861) (lf 141303619682326)) (node (lf 11745419407) (lf 66528037642313) (lf 119857371365406) (lf 9127690248)) (node (lf 1564735) (lf 140204310192311) (lf 136353804124246) (lf 1564735))) (node (node (lf 113811198713999) (lf 122609439695047) (lf 3359007) (lf 9298239989218691383372)) (node (lf 125906229502117) (lf 8389369947) (lf 3375481) (lf 141303620075636)) (node (lf 169328817668149) (lf 62129722466349) (lf 139649520484396) (lf 1343510)) (node (lf 1564857) (lf 9445854497302006923448) (lf 9372080980121890029592) (lf 1564857))) (node (node (lf 1286297) (lf 16174948557) (lf 3547567) (lf 9372081014206750490710)) (node (lf 10920940896786848227336) (lf 14967038111) (lf 100065222246416) (lf 2105452)) (node (lf 3825655861) (lf 7584194609) (lf 116560447045686) (lf 16510124150)) (node (lf 179225630408775) (lf 68727732084845) (lf 7896134297435675148328) (lf 179225630408775)))) (node (node (node (lf 40134926082057) (lf 8560262142083443769480) (lf 2105593) (lf 9150548926545760272430)) (node (lf 50029859676187) (lf 122060287959238) (lf 3277139) (lf 1157552657113350158)) (node (lf 1351112876781576204) (lf 1990887) (lf 119857237147676) (lf 141302814310504)) (node (lf 4094009373) (lf 9298262528114529304756) (lf 117661569302606) (lf 4094009373))) (node (node (lf 112711552966797) (lf 121509793849485) (lf 3440913) (lf 8855355999663247949896)) (node (lf 999903581619609742) (lf 1794139) (lf 3162479) (lf 1318938)) (node (lf 7583703087) (lf 1621361844068098088) (lf 139648580960286) (lf 11141218316)) (node (lf 8523341855) (lf 9372063017957162926262) (lf 138553095848026) (lf 8523341855))) (node (node (lf 113261375783055) (lf 999913480378728590) (lf 3391789) (lf 8855401038958056620110)) (node (lf 125356406538405) (lf 14832853197) (lf 3187075) (lf 1360001)) (node (lf 16443154597) (lf 1639378441399271468) (lf 113261375242286) (lf 1343514)) (node (lf 2105533) (lf 68727731871803) (lf 9371927859933582409756) (lf 2105533))) (node (node (lf 1745053) (lf 16174948497) (lf 3293509) (lf 9372081032898448162936)) (node (lf 101716168335497) (lf 761937) (lf 116557896908816) (lf 1157536168196784198)) (node (lf 8120639513) (lf 140753663295664) (lf 138550679928886) (lf 1359954)) (node (lf 1035945575865450695) (lf 1153060609204125884) (lf 9372026945722454507560) (lf 1035945575865450695)))) (node (node (node (lf 110512261243017) (lf 181425459003467) (lf 3482023) (lf 9372080995515052818484)) (node (lf 1286173) (lf 8120901719) (lf 3375457) (lf 1157562552718147598)) (node (lf 11611185293) (lf 16443547813) (lf 95668115193886) (lf 141303619682412)) (node (lf 12685107357) (lf 69827109511223) (lf 138552290541646) (lf 12685107357))) (node (node (lf 112161730035853) (lf 120960038027404) (lf 3375385) (lf 9150666034429723279432)) (node (lf 270353) (lf 67626072694811) (lf 3285391) (lf 141302814277658)) (node (lf 11879702697) (lf 9150666052579048063176) (lf 139649252048936) (lf 137448349712396)) (node (lf 17114325179) (lf 113643749955258445950812216) (lf 139654083887216) (lf 17114325179))) (node (node (lf 82209907429036952849072140) (lf 7583965261) (lf 3424565) (lf 9372062995410194464846)) (node (lf 127005875314855) (lf 14832738461) (lf 3506557) (lf 17248338002)) (node (lf 135802102669479) (lf 8523472943) (lf 136351119769646) (lf 16375513114)) (node (lf 2105505) (lf 140204578660539) (lf 9298077834343338311710) (lf 2105505))) (node (node (lf 14295670941) (lf 1744981) (lf 3260743) (lf 141296371646472)) (node (lf 101716168319113) (lf 1827033) (lf 138548129792016) (lf 1157560357452955718)) (node (lf 16711622839) (lf 16846348531) (lf 131953878499386) (lf 16510140534)) (node (lf 126458200178887) (lf 8523833407) (lf 7896134299634698403884) (lf 126458200178887)))) (node (node (node (lf 1155085) (lf 14631403723) (lf 3178761) (lf 9372080996614564446262)) (node (lf 17044242358287) (lf 8120901657) (lf 3539297) (lf 141300532297750)) (node (lf 1360121175547961358) (lf 16577781959) (lf 112160789856286) (lf 9126985736)) (node (lf 16980091061) (lf 1684412239320891446) (lf 136353669906516) (lf 16980091061))) (node (node (lf 43433863553039) (lf 5302214671) (lf 3490073) (lf 9298086866831360507980)) (node (lf 1319057) (lf 122060556427466) (lf 3539313) (lf 1343649)) (node (lf 11879686289) (lf 9150666052579047833768) (lf 113261241024556) (lf 127552879132686)) (node (lf 12819226783) (lf 136905641238713) (lf 7895918111459421437968) (lf 12819226783))) (node (node (lf 6493974569610265067656) (lf 14027448521) (lf 3375425) (lf 9371927891819419615318)) (node (lf 126456052383911) (lf 14967070927) (lf 86871082516496) (lf 17248600134)) (node (lf 135252682408119) (lf 201219084238894) (lf 136351522422836) (lf 1343570)) (node (lf 21743960136) (lf 1144052860663316666) (lf 9150666011339979096094) (lf 21743960136))) (node (node (lf 47832447000599) (lf 65426781003847) (lf 3457353) (lf 10805673996)) (node (lf 8560118009301034123428) (lf 1810641) (lf 116558433779736) (lf 141300801044554)) (node (lf 16711622825) (lf 66528305913909) (lf 131954818023496) (lf 16509747308)) (node (lf 57729259986953) (lf 1153061709118619838) (lf 9372026947921477763116) (lf 57729259986953))))) (node (node (node (node (lf 22541666230281) (lf 128106595147913) (lf 1056881) (lf 9298077843139431333934)) (node (lf 14563877001) (lf 103367511432038939215052822) (lf 3162451) (lf 17248141326)) (node (lf 1523884) (lf 9445732885817342951584) (lf 100066027552796) (lf 17247862866)) (node (lf 1548349) (lf 9298276040563618513076) (lf 131955086458956) (lf 1548349))) (node (node (lf 1207006484530167821) (lf 59928551710733) (lf 3211535) (lf 9371909862027747311674)) (node (lf 104464343359630) (lf 16711885001) (lf 3195245) (lf 141303753916438)) (node (lf 12819226767) (lf 66528037642281) (lf 131951999451166) (lf 134149546344456)) (node (lf 4228309039) (lf 9372063017957968363734) (lf 138552827412566) (lf 4228309039))) (node (node (lf 113811198828687) (lf 113813078204559) (lf 3522847) (lf 9298276018015710412876)) (node (lf 98967590600869) (lf 6241820701) (lf 3424633) (lf 141303754293366)) (node (lf 12416622757) (lf 68726792233005) (lf 98967723868206) (lf 15570108438)) (node (lf 2105535) (lf 2056315) (lf 9371657643955939688476) (lf 2105535))) (node (node (lf 1482905) (lf 14027432081) (lf 3178821) (lf 9298239996915272777818)) (node (lf 101716168335525) (lf 17114587343) (lf 109960827043856) (lf 17248977012)) (node (lf 8120639543) (lf 111225898279994892218925104) (lf 117659958689846) (lf 16778559610)) (node (lf 179226167279687) (lf 114852675792889672658288700) (lf 8855401018067335692328) (lf 179226167279687)))) (node (node (node (lf 1188989886728896521) (lf 1044953874766045320) (lf 2105585) (lf 9371909855430677545006)) (node (lf 50031738724379) (lf 135254830153943) (lf 3293523) (lf 141296774512654)) (node (lf 1351139265865973805) (lf 16242229476) (lf 131951865233436) (lf 1157559260223012968)) (node (lf 8389107741) (lf 9298276040562678857908) (lf 119860592590926) (lf 8389107741))) (node (node (lf 94568470151309) (lf 120960239378634) (lf 3490065) (lf 8855401035659521736776)) (node (lf 270367) (lf 67626206978123) (lf 3211631) (lf 2105370)) (node (lf 7583703085) (lf 1621357445551554600) (lf 112161460944936) (lf 127552744914956)) (node (lf 12819325111) (lf 9372058511608756486326) (lf 139652607492186) (lf 12819325111))) (node (node (lf 113261375897743) (lf 999913480378695822) (lf 3440941) (lf 9150548944137946316878)) (node (lf 125356406571173) (lf 16980353243) (lf 3219847) (lf 2105510)) (node (lf 1098981675520925860) (lf 8523751503) (lf 117659421818926) (lf 1359898)) (node (lf 1515697) (lf 69827243499579) (lf 9372080982320913285148) (lf 1515697))) (node (node (lf 1745077) (lf 185823237144659) (lf 3162439) (lf 141302814277665)) (node (lf 128105521160359) (lf 729169) (lf 117657408552976) (lf 141300532396102)) (node (lf 12416639157) (lf 1153054011328954544) (lf 139650191573046) (lf 15570616424)) (node (lf 117661570236615) (lf 2089087) (lf 9372080988917983051816) (lf 117661570236615)))) (node (node (node (lf 92369178460297) (lf 181425459019851) (lf 3514795) (lf 7896134305132256542774)) (node (lf 10478164998020239958028) (lf 5973385289) (lf 3440993) (lf 17248321558)) (node (lf 12684992653) (lf 16577798375) (lf 98966650126366) (lf 141303753916524)) (node (lf 16980091067) (lf 66528440148023) (lf 139651802185806) (lf 16980091067))) (node (node (lf 1171471) (lf 120960239378572) (lf 3408153) (lf 9372026963314640552008)) (node (lf 1319071) (lf 67626072629275) (lf 3309935) (lf 141303619682330)) (node (lf 11879702673) (lf 9150666052579048063144) (lf 98967589650476) (lf 9529638926)) (node (lf 12819292335) (lf 113643749955258445145505848) (lf 138555109113976) (lf 12819292335))) (node (node (lf 82209907429036952849072136) (lf 7583965257) (lf 3359031) (lf 9372081009808703979598)) (node (lf 127005875364007) (lf 1826911) (lf 3359103) (lf 141302814785640)) (node (lf 135802505322663) (lf 201219084517454) (lf 138550143057966) (lf 1360036)) (node (lf 9445588753034933305504) (lf 138005018534075) (lf 7896134291938117009438) (lf 9445588753034933305504))) (node (node (lf 116560313417880) (lf 7852433491) (lf 3293511) (lf 1157552656710696968)) (node (lf 128105521160357) (lf 1827025) (lf 139647641436176) (lf 1157562556476244038)) (node (lf 12416622761) (lf 2007157) (lf 138550948364346) (lf 16778575994)) (node (lf 1646665) (lf 8523800671) (lf 8855419034664868462636) (lf 1646665)))) (node (node (node (lf 24740957921293) (lf 14631420107) (lf 3178765) (lf 8043699252721969889338)) (node (lf 34636696838159) (lf 14564384969) (lf 3178857) (lf 141300800765974)) (node (lf 11879702695) (lf 16577781927) (lf 113260301500446) (lf 11006967816)) (node (lf 12684992669) (lf 1684415537855774774) (lf 138552693194836) (lf 12684992669))) (node (node (lf 43433863667727) (lf 5302181903) (lf 3195163) (lf 9298122895628379537484)) (node (lf 99517413531813) (lf 137453853442267) (lf 3178869) (lf 1343617)) (node (lf 16174686381) (lf 9150666052578913616040) (lf 119858310889516) (lf 9530343438)) (node (lf 17114325167) (lf 9445854497302812360920) (lf 7896134284241535614992) (lf 17114325167))) (node (node (lf 7674638256168252850316) (lf 16174948559) (lf 3408193) (lf 9150666042126304673878)) (node (lf 126456052433063) (lf 17114587355) (lf 94567664025616) (lf 17248632906)) (node (lf 135252279746726) (lf 1974385) (lf 138550545711156) (lf 15570600040)) (node (lf 21743960140) (lf 1135045111048782010) (lf 9372080983420424912926) (lf 21743960140))) (node (node (lf 47832447049751) (lf 47834326425623) (lf 3162443) (lf 1157536164304470028)) (node (lf 8560118009301034123400) (lf 2105565) (lf 131951596797976) (lf 1157559258209747018)) (node (lf 1531963) (lf 1675407239156768820) (lf 138551887888456) (lf 16778215532)) (node (lf 7047028745) (lf 1153061709118423230) (lf 9372080991117006307372) (lf 7047028745))))) (node (node (node (node (lf 40133852274697) (lf 1044953874766045382) (lf 2105599) (lf 7896134300734210031662)) (node (lf 972878685320454280) (lf 135804250415303) (lf 3195219) (lf 1157536164438687758)) (node (lf 1523886) (lf 1892581) (lf 113260167282716) (lf 141303753916498)) (node (lf 4094074909) (lf 9298276040563618382004) (lf 138552156323916) (lf 4094074909))) (node (node (lf 112710479126669) (lf 7315496973) (lf 3244303) (lf 8855419042361449857082)) (node (lf 122058542678175) (lf 14564270233) (lf 3309933) (lf 141304022384662)) (node (lf 855780697969049742) (lf 62129453998121) (lf 136350046027806) (lf 137448081276936)) (node (lf 8523341879) (lf 9372063017957968363702) (lf 139652339056726) (lf 8523341879))) (node (node (lf 95668115996815) (lf 999913480378728646) (lf 3506473) (lf 9372081008709192351820)) (node (lf 1026919682631073957) (lf 8389369885) (lf 3449251) (lf 1359905)) (node (lf 134702591025317) (lf 1639378441600868428) (lf 100067235512366) (lf 884758)) (node (lf 1548473) (lf 69827377979483) (lf 9371720694350722990108) (lf 1548473))) (node (node (lf 1745049) (lf 16174948553) (lf 3195205) (lf 9372063014101892137072)) (node (lf 92919941079177) (lf 14966972575) (lf 112159850332176) (lf 17248993398)) (node (lf 8120639541) (lf 140753663492304) (lf 131953610063926) (lf 13288915014)) (node (lf 179226167328839) (lf 1153060609606975676) (lf 9150548923247225389096) (lf 179226167328839)))) (node (node (node (lf 110511187435657) (lf 1663051) (lf 3187075) (lf 9372062977818008420398)) (node (lf 50031738740763) (lf 1108007568621101254) (lf 3359063) (lf 1157559254183215118)) (node (lf 11879686309) (lf 16443580645) (lf 138548935098396) (lf 1157560359734657128)) (node (lf 12685107381) (lf 2023543) (lf 131955220676686) (lf 12685107381))) (node (node (lf 112160656195725) (lf 114362968260748) (lf 3227927) (lf 9150548940839411433544)) (node (lf 270365) (lf 67626072694859) (lf 3244399) (lf 141300800765978)) (node (lf 7583703081) (lf 1621361843598065704) (lf 113260972589096) (lf 9396125708)) (node (lf 12819325103) (lf 2039929) (lf 136355548954736) (lf 12819325103))) (node (node (lf 1187857) (lf 999912930287337614) (lf 3359023) (lf 9298122896727891165262)) (node (lf 100617059377319) (lf 14832804045) (lf 3244411) (lf 141300533084230)) (node (lf 1499191) (lf 8523751471) (lf 119858445107246) (lf 15570108442)) (node (lf 2105529) (lf 1702429936633724986) (lf 9371720695450234617886) (lf 2105529))) (node (node (lf 12147990681) (lf 185823505580115) (lf 3211591) (lf 10805641224)) (node (lf 128104447402121) (lf 106390194915959185433296928) (lf 131951059927056) (lf 1157552660871446598)) (node (lf 12416639145) (lf 16577896691) (lf 113262180548666) (lf 1359980)) (node (lf 126457663258823) (lf 8523833463) (lf 9371783753541599313964) (lf 126457663258823)))) (node (node (node (lf 109962438246537) (lf 120410416455883) (lf 3547567) (lf 9150512902146787754038)) (node (lf 990895282853224588) (lf 8120901717) (lf 3473761) (lf 1318934)) (node (lf 846773498580074636) (lf 15638257863) (lf 100066161770526) (lf 141304022384748)) (node (lf 12685058221) (lf 69826975031351) (lf 119860995244116) (lf 12685058221))) (node (node (lf 25840603766799) (lf 1695823) (lf 3424537) (lf 9372062992111659581512)) (node (lf 1319069) (lf 138003542139083) (lf 3457393) (lf 141304022384666)) (node (lf 16174686383) (lf 8855486620552901755048) (lf 100067101294636) (lf 11007016974)) (node (lf 12819292319) (lf 113643749955257345633878072) (lf 139654620758136) (lf 12819292319))) (node (node (lf 82209907429036952849055752) (lf 7583965201) (lf 3506487) (lf 9372081013107238862932)) (node (lf 100067236446375) (lf 6376054815) (lf 3383707) (lf 17248338028)) (node (lf 104465954168998) (lf 201219084517422) (lf 139649654702126) (lf 13288898630)) (node (lf 5704884297) (lf 1144052860663513306) (lf 9298140884738121613342) (lf 5704884297))) (node (node (lf 30238650343447) (lf 134155184308437) (lf 3342663) (lf 141296371859464)) (node (lf 128104447385737) (lf 2105567) (lf 109961363914776) (lf 141300800831562)) (node (lf 12416622745) (lf 68727597867093) (lf 139650460008506) (lf 15570141288)) (node (lf 7047028807) (lf 115457138711704186634616894) (lf 9298140892434703007788) (lf 7047028807)))) (node (node (node (lf 42333143965709) (lf 1679437) (lf 3293453) (lf 9298077849736501100602)) (node (lf 52228882882575) (lf 16711885015) (lf 3211625) (lf 17247649814)) (node (lf 11879702671) (lf 15503777959) (lf 116558836432926) (lf 11141185544)) (node (lf 16980091053) (lf 136905775538391) (lf 139652204838996) (lf 16980091053))) (node (node (lf 1216014783430656015) (lf 100948774286038799349235726) (lf 3391773) (lf 8855419052257054507084)) (node (lf 125905692598437) (lf 1126021967399051466) (lf 3252619) (lf 2105508)) (node (lf 16174686353) (lf 68727060930637) (lf 131952938975276) (lf 134149948997646)) (node (lf 96718788214909369626001440) (lf 9445854497302812360888) (lf 9372080975723843518480) (lf 96718788214909369626001440))) (node (node (lf 7674638256168252850312) (lf 14027448465) (lf 3440961) (lf 9372026971011221946454)) (node (lf 1384489) (lf 14967070879) (lf 95667175669776) (lf 2105426)) (node (lf 1107989974287311014) (lf 7584194665) (lf 112162400469046) (lf 1343596)) (node (lf 1630279) (lf 1144052310303523002) (lf 7896107275837910876200) (lf 1630279))) (node (node (lf 1252047979033116695) (lf 65426781003799) (lf 3195211) (lf 141296640294924)) (node (lf 8560118009301034107016) (lf 1777873) (lf 139648178307096) (lf 1157560357721391178)) (node (lf 16845873339) (lf 134706483601589) (lf 139651399532616) (lf 16845873339)) (node (lf 99135754527527676485877768) (lf 1153061708849987774) (lf 7896026214343152943150) (lf 99135754527527676485877768))))) (node (node (node (node (lf 40134926016521) (lf 972891882211819656) (lf 2105597) (lf 8855401021365870575662)) (node (lf 32437673631771) (lf 1108007568621101254) (lf 3227987) (lf 141296774299662)) (node (lf 1417261) (lf 1990885) (lf 116558702215196) (lf 141304022384722)) (node (lf 8389107765) (lf 9150688575524852891828) (lf 139651667968076) (lf 8389107765))) (node (node (lf 112711552868493) (lf 114912724082829) (lf 3293455) (lf 9371927876426256826426)) (node (lf 999903581619609742) (lf 16711884953) (lf 3342701) (lf 17248337946)) (node (lf 3288719377) (lf 66527500509225) (lf 138549069316126) (lf 11007000588)) (node (lf 4228243487) (lf 9372063017957968232630) (lf 131956025983066) (lf 4228243487))) (node (node (lf 113260302041231) (lf 936862535504150670) (lf 3522857) (lf 8043744299713359953998)) (node (lf 125355869667493) (lf 14832853205) (lf 3506553) (lf 1360033)) (node (lf 12685058213) (lf 1639371844329504812) (lf 112161863598126) (lf 16375513110)) (node (lf 1548465) (lf 69827377979451) (lf 9371783744745506291740) (lf 1548465))) (node (node (lf 1482909) (lf 14027399313) (lf 3227973) (lf 9372081028500401651824)) (node (lf 128104447402149) (lf 17114587295) (lf 113259361976336) (lf 17249026170)) (node (lf 8120639529) (lf 140753663492272) (lf 136351656640566) (lf 13557350474)) (node (lf 118211393167559) (lf 1153060609606779068) (lf 9371909852132142661672) (lf 118211393167559)))) (node (node (node (lf 110512261177481) (lf 181424653697099) (lf 3449251) (lf 9372080992216517935150)) (node (lf 1270064576834289691) (lf 5973401673) (lf 3318163) (lf 1157560353694859278)) (node (lf 12684992677) (lf 15638241445) (lf 139648446742556) (lf 1157562558757945448)) (node (lf 12685107373) (lf 69827109511255) (lf 136353267253326) (lf 12685107373))) (node (node (lf 112161729937549) (lf 990906280989769868) (lf 3326231) (lf 9371909869724328706120)) (node (lf 270361) (lf 50033349713947) (lf 3260783) (lf 17247649818)) (node (lf 7583703057) (lf 136904835670185) (lf 131952670539816) (lf 134149814779916)) (node (lf 12819325087) (lf 66528440393833) (lf 138554572243056) (lf 12819325087))) (node (node (lf 9346855575561) (lf 5436465169) (lf 3391797) (lf 9371909873022863589454)) (node (lf 127005338443943) (lf 16980353229) (lf 3416479) (lf 141300801519690)) (node (lf 1396180759832100919) (lf 7583948847) (lf 131953073193006) (lf 884762)) (node (lf 2105521) (lf 139105067032763) (lf 9371783745845017919518) (lf 2105521))) (node (node (lf 14295670937) (lf 185823505596499) (lf 3227975) (lf 1157533965012746248)) (node (lf 128104984289445) (lf 1827037) (lf 136349106503696) (lf 141300532609094)) (node (lf 12416639129) (lf 16846332147) (lf 119859250413626) (lf 16375922804)) (node (lf 126458200129735) (lf 8523833439) (lf 8043699245025388494892) (lf 126458200129735)))) (node (node (node (lf 109962438312073) (lf 13826097355) (lf 3383707) (lf 8855401025763917086774)) (node (lf 1302559) (lf 8120901705) (lf 3514795) (lf 2105366)) (node (lf 1433647) (lf 15638257831) (lf 109961766567966) (lf 1157562559697469558)) (node (lf 12685058205) (lf 1684415537923154006) (lf 131955623329876) (lf 12685058205))) (node (node (lf 43432789811215) (lf 5302214727) (lf 3473689) (lf 9372081006510169096264)) (node (lf 1319065) (lf 1126021967399051466) (lf 3482023) (lf 1343521)) (node (lf 11879686313) (lf 9150634525732254580904) (lf 112161729380396) (lf 11141234702)) (node (lf 17114325175) (lf 136905775456441) (lf 139654889193596) (lf 17114325175))) (node (node (lf 79724190736521) (lf 14027448525) (lf 3350935) (lf 9298140915524447191126)) (node (lf 126455515512999) (lf 14967070935) (lf 85771570872336) (lf 141303754309750)) (node (lf 1107989974287311014) (lf 201218144714798) (lf 131953475846196) (lf 13557334090)) (node (lf 21743894600) (lf 1144052860663513274) (lf 9371927861033094037534) (lf 21743894600))) (node (node (lf 47830836387863) (lf 1761367) (lf 3424585) (lf 1157559253780561928)) (node (lf 6789194545579406164104) (lf 1810649) (lf 112160387203096) (lf 1157552661139882058)) (node (lf 16711622837) (lf 68727597867061) (lf 112163608428616) (lf 137454523727976)) (node (lf 4899528713) (lf 1153061709118619870) (lf 9371927868729675431980) (lf 4899528713)))) (node (node (node (lf 42334217707533) (lf 7315497035) (lf 3326221) (lf 8043744288718243676218)) (node (lf 86441664369572614550798358) (lf 14564384921) (lf 3309929) (lf 141302814277654)) (node (lf 12819226791) (lf 1908841) (lf 117658348077086) (lf 108860778528776)) (node (lf 16980091037) (lf 140204444672215) (lf 131955757547606) (lf 16980091037))) (node (node (lf 1216014783430770703) (lf 114912858300615) (lf 3490077) (lf 9298140910026889052236)) (node (lf 125906229469349) (lf 6241869901) (lf 3277175) (lf 141300801503306)) (node (lf 1482805) (lf 68727060930605) (lf 138550008840236) (lf 135249460641806)) (node (lf 1564861) (lf 9445854497302812229816) (lf 9372026936926361485336) (lf 1564861))) (node (node (lf 7674638256168252833928) (lf 14027432137) (lf 3522881) (lf 9372062999808240975958)) (node (lf 10920940896786848227336) (lf 14967038159) (lf 98965710602256) (lf 17248878696)) (node (lf 135252682399910) (lf 7584194641) (lf 113261912113206) (lf 16375906420)) (node (lf 47834058006599) (lf 2072701) (lf 9371846801737359360040) (lf 47834058006599))) (node (node (lf 10330573028833030774806) (lf 65426780905495) (lf 3244363) (lf 141296773808142)) (node (lf 12550791341) (lf 2105561) (lf 94568469331996) (lf 1157562556744679498)) (node (lf 16845889723) (lf 139104933028021) (lf 113263388508236) (lf 16845889723)) (node (lf 128107668906183) (lf 2105473) (lf 9150404811357684154414) (lf 128107668906183))))))
set_option maxRecDepth 524288 in
private def p13163 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8cc322406782ce05a42f580110b8100a6014806680a31024203840505fe0bd41448453005b18641d38078805310540168373080e101420486690802074417a81c30032009c01485bd0b9604bc12a80a50bb6118c1b6809300a219541c2829500c617040b486730002026a028c463071a100412a812f080e1014204866907fe01ac03286110b8205940c2829900a20ec2049c36d061a0c4c185406786e6105400c8407080a0ffc17d82f503a207240e18067014a11742fd85c5031602b41628093087e104c26883e30786060415d83f488bb11743704463880e1014204866905fe0bd40e681c30516056433084d3072601ec351445d880e1014200833f0b6d0ed6090804a80f3101c202838100f2198207cc0af02d20a6403f80f90769110e24b843e80f301e435144158dea00b2045c08b0b92171c04685c28117022c2e780890c4d103620a844287eb101c20285fb0b9a17dc1fa85ec8117022c04385d684db09b4241840d08c6076a229c1cd0386055418d815888670b14056809287eb02241fa440f8222031a034c0af00d11006202840b0b610e0e0e681c90295026e057846880a302bc26184c7081e104c214845d087201440de809b00fd0df61878330864f135422940f9898e125c21c407185fe0bd41444069810210cc049402d805a101c204838b02921af2016c02d07061af2016c43d064e01c407c86e100d20c7418082ff05ea073c0e4836d06de0df4200811500ce16fc016828b041a015c31a440181ca17e207cc43d01f2134c2f4836d0dc20bfc17a828b08021b922f4c07101f2134c21e82ff05ea0e9414585e88c6b09240f843a58812101418c83a487071024203814906220e0a07cc1cd03860552038c327087a102c204840706020bfc07c8205061a1ed431a836d06260e0c03883330292003c32e80690da919760e781c9005a045231ac30d064e1ed421e82ff05ea07340e1828702ae134c2f4c6e508021b8207cc327087a102420382ff05ea07340e1806b01f20c442fc838301ea03941b68157050e18bc37084d308021c340fa86f08803102c20484050cb903e621e806b0812101417f82f508020c14183830d01f201a4377870903ea1e0431740f9864e10f40358401061a0c1c1828409080e101417f82f5039e07340e180650512005c1d180f90c5e056406d80ff07ae16fc10f86ef03ea1c22200c373087a1024203838306da0dbc3178401043e16fe17d82f50576086436d44018dde07d43c64327887a16fc200863305fe0c0410385e90802102420381cf039a0c9c07e814906220e0c1b6862e8c6719bc0fd87ba8c5f0bd417f8287080a17a431786ef0e0609e4389440185fe0c04103840b0812101c186833906621ee418484008bd3102c20384050c6e0cf431945bf8b7e0c342f440698816101c20280690f7a199a2f4c43d0812101c17d82f50dc2087c36d86bd02920e0c10c836f0575177e15d82188b7f10f40e781cd0392070c3d085be864f0c0417f820b0816102420285df0e12199431983270bd117e618880c88b7f0c0417f820b0812101c17a81cf039a16fc07e80fb02920c4418e838303de0db414545bf86020bfc1058409080e10142df85df067a19a431b85c10bd60c842fc45df86020bfc1058409080a1c2433a81fb0bbe18d23dfc21f0df9177e19185de8ce7101c20284090cd2102c333830105fe082c31b8321000a19ca32ec381067a19941c9865c8703102420384050cd20e4c33040718812101c1c1807107011ef61a085fa80d3102c20280688f7707dc37645bf8816102419c84050cca16fc2f48633064e17e6004867280d30cf41a185f880cf1024203806900ce0e2a3dcc40b08120c0417f81cf039a03dc103831706611ede0c081048f6b102c204831701da0cca3c6c40b0812101c384871106620c241c146c185320202267c3110f1912d6187840b08120c5c0738332887b10142c34433887a133c2194411882212d219dc40b08121c2c36080f506730cec18283388cdf19bc0fa867287170e2c18383848f4f015c09246f586020bec11944d3880a15aa234c0550852103c21a808088831e0c235441985661bd220bc48f08d110060a4838287eb0f2435a428185f607440e480948353132420c409f85220b54200838f035206f422c841708821234269809f05020ac41fa41a3852210040b181a3072606f41d987a708b91ece0e182f5014d0dae205826506d51ec610a82488f5f102c1b5445b88b606f23d6c35d06ad0e9e1d3830907511eae20a84988f5303340aa47a7881e130a224c4cf08911e9605a82d100520252227c1bd0282113c267845a85470a8c1e047a3835604123d0c0b70f2e0bfc0e94451898a11423cfc3710615028e05980a28f3b0b3c1f4479b8286038c0644799863a036a3cbc0b701091e5623f8486884b12f42124793890e133625e84cc8f230444015478f86220c2a240c4d50901128626484a08f1b05240654789860207440e7802700b511ce24784728877102c2048788811f0264047803f0876108e26584228f1709ec351469984fa1a623c4c325064e196a236c1e504de11b4265848488ff12f423f478781ba031a245c48f0915122625884888cfb088433e441b8992106a306c3950c1919461c986508f0b11ec3c1c4c908c51e0614483a28eff0d041a186628efb073c0e680cd01f1) (ReplayFast.packedGroup 6 0xc5c0e881cf039a070c07e80a50d96048408081cf0392011402b8114829705a4365831b062e052a0b4c6cb0392070c0b3c1210f6d052e34886890d1e0fb40a5840082cb021431683230bb90576344814b86ba1a2a096c12d08321aba096c2b1055a1ab208cc40b080e100433183c70c4903e60f2835701c211ba035c407080a193432783c50c8d019e203840500d6019c31183c50c41038625e84ac81530acc109406b880e1014035861e8137026c05486f08137027404d407188161014038860481bf184c1c8864a815f102c204865b0722185a054c6990dd5027613c827f0d390216205808481371e2c38240858bc610ec3154081879a1e4c137407f88121014200865f0646179a03cc6fd0dd2101417f82f50d360a3413f860a80ef0fb41ac40518812101402840718c9e0d34324405180a201c41c8838f0bf901c6202840900a2134c1c9860a80df132c255406d86421792035c657078e1962034c30105fe0812033c3cb07920022032c407087a18741e2861a80c70d441a7840080c318fc31e833f0bdd0156201812d064a0d8a029c2db07f901462ff860d0c1100b6134813d00b900a60cf83e6804f097c1648302801f099c02d400d85de0bcc1174009880a101c00485c10052102433480630c22019432a83790dc500260068009000200cc2038405081219a420083ff03a20bd40e180af02d20a640408439086a125c26284c7085202942ed8463071a0ecc19083230c6e17ac1f1800f0b7a095402940118242056406d4009801a101c20284090cd20ffc0e8830105fe0bd40e681c3010a029402a85c10bb602bc0b4829908c60e340048637040e082c18f83b3098e125c21c807f00ea01dc30c866100220552004c407080a1024334829902d202bc006803308020ffc0e681c3064200241d985eb0982131c26a8497089a10e403f80750c321ea43078129034e0462012c121020900460f383b4801b0034014868d080e101417f82fb004e1a1a006c05103a20bfc0e680250022080c042800d00520bfc17d81cd039209d40a58405080e18442e0801103a20c7c01484090cd20ffc17a81c30caa0de407c80a90bb602643594011804a00340288407080a1024334840103a20bd40e781cd0386018419185eb01fa003c00885bd0b8202a42ed8035006e183c329877d03ce00b2012c05103ba101c20284090cd2100431b825306420a5c01281fd08f212dc21b80670cd601a42e08169010101a6202840700d2184420084090cd218dc190802500ce19ac129829700a207740fe8477098a124c1ff81d105ea070c037806d01521a7c32a85cb0bb6027416182ec80d300942008407080a102433486370642019c33580290e16094c14b805103ba07f423c84b7086e05941bc80810caa01942e040678812102c028831506620c1c0f7833900a20bfc17a81cd03860a2c02a83a501da0552012c407080a18dc0e8830105fe073c0e6800100ba16f400280850b8100360128405080e0c040e781d1001a01742de80b100a2077417f82f5039a070c04280a90b82176c00280030c6e17ac03381e70ca6061401b867f00ea1ea430c4067880e10142048669053205a401481cd0386198403b82d50d4201fc21884d5091a0a0c1c683af07021a7c30c84b502b900960068407080a102433481d105fe073404285c1053205a40124055805219dc203840505fe0bec338802784ea09cc32a4025880210142038301039e0744006805d0b7a0954097809b080a101c18081cf03a2003402e80690b7900362038405081219a4200800100aa0f8c012800f001a17ac2e08323004d009602a802507c600042038405081219a420085bd00ce0c8c2f580110b8205a414c809b00d30064203840506020bec14082330b960074322406780a20154101838480c3101c20281d105ea070c054869f06e6176a02ac029080e10142048669080218dc190833b00a2015420384050c6e101c202802905fe0bec13a86550802101c20284090cd20c84139870080ab102c204831506f90146203840503a20bd40e1806100a20c040e880550052101c20282ff05f6073410383a30c6e021413a863300e612d41c14051880e101403381d105ea070c0288061814e176a028c401080e101420486690c6e0c84205806100e217041c2846300f20144183833080cf015418082ff040d01562008405080e10243348055064218dc18082ff063e081202ac407080a102433483b100ce0ec41f18025080a101c03485bd0162000406f84970856015403584b908c2111c21c84090cd203842f580110d821702035c0190802101c20283ff06020bec035836281bf101420383b107ea0f8c00084090cd2111414a80ed0bd6059c06f406987620f8c0008407080a1024334800f001a17ac2e0802782ce02bc14c80810872125c22280e0804b00042038405081219a420081d10602073c17582e904aa09442de864500b6003c0068027004a00642f585c10bf6172c0b3818900d10fd618082ff040a0ec21f1c401080e1014096812f0bd6003c2de429586020bd40e781c305290ec6203840505ea070c0e880a90bb6102c2048385067203b41d1c409080a07340e1807102aa0e9c2314385880e101417a81c303a202a42ed86890d3e0dce04c86b0852b092c0928185880e10143298401069e183a03cc409080a0c4c1d1406b844a)) (q (ReplayFast.packedGroup 6 0x260c2830105f6004408c822b00120fc41f782750816014420483310416101c1ff81cf03860aac15983c50c82190c1a6835f0696180c31c81250086079c01985d10c7602ac0508291048d061603481188013002421e40658816101c0c285ef0bea0cf42f94061881610f403080650c7a03fc1a68600830b041c20584070efe0182096c35d034d046636f812d05f60f0c17a82b70dc20d740c2811886f3087c381420b8df20e9c37b827506f20c0417f82fb04560ea410583a487531afc18082fb04561be41d386f706ba1b3c13a80e507520894207867a874f1b3c25a86be82ab102420281cd038605541d34065880e10f431f83c700c90186205840700c10ec610f867c8753102c2c1400988020cf400442758dc209d418886bc84eb102c17f82fb0dba1b8c35e830f04ea1b7c139835d0b2d0e9620584070af615e419e8576872f0e5c38a43798dc20de4205840907470d742d6439980a20c2a1c2c0db07070c0417a81210491005e072801686f30de402883830e2a0c2c1b783710e220ebc389438387060de41c28397843e1bfa1c2c21f00a20c2c1b783710df60ebc3df43838642102c18082fb0456160a1bcc38306f210041e283c305f60bd40e481c3057a060408c438386f20f0c205840705f60bd415b812d0cc5091e206824686fb09dc137437983e60c841ae801106020bd41bc837d04910e061f6839686fb0df409086d486fb10242028551069a16d21bcc05103d90dce07280c686d30c1c1eb436783ea0d960eb844103c10d8e09a81fc867711fc107432b861e03d4101830d018e07b409d82ea86530ca40838786840f05e4103415f82be1c72192c13b03f90c7e18b80e701ad0c3618780f504060cd2176c20f06820d5a0e0c21f03b506de1ed83d7036e014a0afc1f70519056e0af81c102b50bae12d81fc83c711cc0f142e986ba0caa16ac36f061a0c2a109c2af04250ae6107878503ad0a8e07280c2828f051c065428d843e075a109c2130f2a0a3214cc19d03110a5e157828d0f2a084214ac36f0f1d0a36157826e848b1044122409f8156027a144c457085d0a0e22b841e8503123c20e426789961272129c4c909750936264849a848f12641764245892a0bb2117c49105d9028605580a080ab094c02a4053880a014a103c409054500a62038028801f02e40074205880e1e7202fc0b900bd016605c805880bb02e402e405b8172016a04ac0b50129029605980a483fb102c1b441d188160d9a0dec40b06c9062620383e882cf10141fe416588120f020aec409077d045620483bc81fb10241dd40a78166029a06fc40507f5027620283f8813710141fb4085880e0f9a040c40707c900b605c802c80f3066c3d24071837a0bb43d5845e80db11640de406b849a0bcc123401180221b2c034c4b50d79004600886d880c70f841ae85ae802300440288409080a0bfc17a806306e21e02031c2ff05ea0a2417a830100c6092c035821b055201a438386a50d2209ec040406980d201b2035c06b0dce01b620384050dba1a5c13d846d0b460f142d240638392070c0b3818900230044031806984761a0a031c06300da086c15482f505fe0a1c0348705013611b2036c2f50602092c008c0110d9501a60e681c302b201a2031c6e500c60c0417a824500f20044035806d080a101c17d82b907b20bfc1438069013a102c204864b00e2192406680ff0bc2059407e406d85fe0bd4143840b08121c5c387806d00d2192c0388649064603342f0407986020bd412282ff039a070c36b86cf046e055c143806981be1024202806880d7021411b868480c7026c035806305fe0bd4143830100f2019c08282a90242092c08a84050802193c11d815c80f30bfc17a8287060205ec008824b04360aa403c811587da1c143478081847611b203cc4050c9e08ec0408686802301440e681c3002101ae36b83ed03a1018e17f82f5050e0f0c18082fb048a0adc08a809b06020bd4122806b010a018c11b86850dfa04841f68078822b0bec17a83c3056e0bfc14381150d9e08dc03541dd8242036a0e8c4010da60d7437041a787da10020cfc37107a906260288409080a0bfc17a81cd0386055414483a882d3123c213414b84fe079206fc409080a037c32884d281bf0e3c1ca8614819f044411940af83ca0e64238807f896212fa028c051063a1b2a02bc1d10f65014617f82f50d960c6c143805100660c24203840503a20bec02b83d707aa0ae43d9809b05ea0c0402880330496085c18d831701be034c06780ff0312052c03f823b069602bc378414b84761bb206fc051006604040a5878902d2174c01a85ba80af1b2c18d809b0d96061408280cf05fe0bd418d8287062e015a034c0df0c9d015e03480570dbd062620484050c9e192c309816507221c4a0c2c1c9038606020b4c039007616e2036c6f300da1c5a08ac1150dad059620584070c92193419f85f08297102c20286050c0e0d2c30541158d9a09e436840578812015c0b240fd86461c22042c23904761ba2036c2790e0d015e2048085087601b2028c6830d960c6c0e681c302b21b2c18d86e50d96048406a831d06361014184840702960f5408082f505f60ae417f8287062e102c20481d10602073c028805701ca0444104805f0092085431980fd0c5e0d34057838f0c6103f6205843d069a18a202bc6cb05ea) (q (ReplayFast.packedGroup 6 0x943cc8755014e01f402540a784fe1d0203ec753004a1e643aa8055046a0ed40e9404b8ea600943cc875503ca11c4244875904d61d8413880250ea6035406d80dd01d605e40b980e9060a0c2418e875b070e1c6c3aa875f03f207941d7812d06590096059875300fa048405380b30ea601f4090802502a60c6c0a881ce804b1d54059875300fa015409080450ec2012c05780d7012e06ac01240af81a2040407b80b702720042025c0550ea601f4090804b046a05340b6816b02e2035c3a0830506120c5c0a5827f0eb611ac05783af0f061d7c1c3827103ea076203ec07d0e81034e3b08763013a034a07bc105031e040203ec0f700fa07340f1413b823604ec08041e380aa1d5428f827b0eb1078617180de839b1cd409ec0990e9103de3a4873500fa1d5413b81e103ca11bc212813d022e03da09ec14d00fa1d5413b81e103ca11c403f81e3027a0b7c244806b0496095c10c82a904de1d6209ec73500aa1d4c28d85490b2600d427381cd069a1d842c6831b04d200b409e87af01da035a0f1c277029a0fac1d0839b0ec1078603e875503a708ec39a41cf812e035a0e6c73500aa08ec0f285490a3611c401a807f09ce0e6c1a6858d04d204f40fe408f85be092c17e828680fb1cd40a687530166023c13b81370e9207343ab80a7022e002411a8741013201f401f842508590026004821a839b08e43a4827704261d62004c21702320a6c004413780aa0b5c16f875904361d043ab8749055e0264290408f811e1d4c18e81f1048204da0e5c531064616d20dac5a70b620f2c2b841378eba1d5c3a9831d03e208d40f781f3051a031610f833b08cd023e3a9831d03e207bc12c8249018a0aa43a9831d03e208d40f782590e6a015405980a7022e047c09b8051056a0b2c3a4876301be1d0404c808f0a4e0f1c29441378ea60c740f8823503de09640f9873503fe0804152875b037a1c6c0da84b3095205a4126803d0eba0d741748003800613ea062c753063a07c411a81ef04b207cc39a80b3018a086410e80a7022e075c232842300de00f409b805103fe1d6c0dac7ad0eb904de3a9831d03e208d40f782290eba1c9c3d6804f0eb6080c38d40f7807e02643a040a7863a029a062c753063a07c40f782590491029e06b816d020a06ac04bc0f7020901563a980c5012e029c09b80550eaa0c740f84137812e03140e640a7836a0b840534055812e06d406280a7039601542b6813705520b8417385890b260f2c3b183dd06e21d6413c8760839b06d417280a6826f072c0e6813705ca162a0e6c0c5012e06d416e80a6839702cc3a980c50e6a08d411c823b0eae1d5410d821702320c7416e8009053607c204bc097026f01540628753020a047c0534055818a06bc02a8097014d034e1f68592812f1d4c062873505ca0b8416e82e704361d5c11c85930b1616242af83950ec20c6c1d583710ec60ab43ac40558ea6031439a80970d761adc0e58117019a03fc069813705a60b9417082dd043607c43ab8755047200fc29685390b161624212842302d211bc23e84b303c2083c1768357051e094415f824500a9072e06287350202072c17982e505ba0b9c10d87570472164c2a4834d064a16320e5c1af018a029a09bc1af014d03163a980250ea6031406e8121026e072c07580e902f205b43ad871b01b60c7418d87550ec207e43ad875d03a20d7417485650b5a127c1c981e2826f06bc0598753018a048407bc101026e063c00840c58ea6048406b80d5063a0c6c0a680250eaa1d8404b80c50e8209fc07b8235046e086c3ab41c981ce0c5c19b41c38a16006c29e41a78e76038c1828311061e036439e873903a205440b8835d0e7e0ebc2d6418581c61e6c18280d681730d741f685b0816f1e8c06a40b5821a0402059c6b9017202dc05a86c70d2a1aa40598681030a19b40728012816702e40598044830b02e405981598132013c26c40b5817202d43c88678808b0484022415584b604d609a87ae825b11cc24f4119863a07b207bc07d03ca0a2423a40c5835e0b7405240ab853a0592050c19d010901a618780ca80cf0c3c0624061820206b4081405789ee13d40ea84f8804f03ac0a880d880130024013405180120c0a008c1d30013015c028827506160dc4372805700a209d4185836f0dc6014413a800900ae0c2c00886cb00c2009412183d304350186365806100d21b7a030c68303860bd405386e10d56102c204835d075e176404c869680af1b2c0e481c30f6e1b8436e80570dce0bfc17d82f50392070c0c082bb0516019c03086df025a1b92030c4b50d8609f434940578dc20184373836d00ae0f8437140578dba048402b86e705f60bd415d84070d2e1a0c355809905621752032c3af0745002600480650d4a004413a805105fe0bd40e681c306160dc40ac828b03e20284365406584ea0144032879f00ca0024383800904161ad415780ab06fa004402881c9038607c40aa83830f6d02ae1058009090e11fc1cb821080cb07340e181590022014417a82ff051607c4050801100a20bd417f828b03e208d410580650d4d0286028838480cb1b4436b827d0425018613a839880131b8418082fb0022046411582750816014420483310406073c0e683330786082c17a818501ee00241d882b706f20ab4088806480130c0417d822b07860bd400482bd00c1) (ReplayFast.packedGroup 6 0x85c3b3806d84461db2033c111081e05cc06540098002043c0048146804b136c278833f09d90076027823b0e3d0026000830500da036405f830f038e0744087806703ba060c0818191003a0164004873b0e421cb402784db09be009427640098002043c036830503ba071c06c80bf0206064400e817d03260c3c0e88009046a009c01e821b059208cc17982ba80eb14fc286801b09e101b6000810f061e0c440048235038a071c3b7810300da063407d80c280db00043b6810f038e06fc07b81030322064c0be877307c214fc286806d0e52089400d858509e200f4131821b059208ca036c0010f4e1e42034c0c7032a032200fc0e7018d00660c981028013000408781c700120bac0fe81d10a720984134830f0afe0064273801f0e5a0d0c01f81990b21002600480f680cf0dcc072805b860a0362020c5390b1a0cfc2c8403d84620be411640278096160c29b833f0b0900660878791032e032a004c1170002043c0c181c7020606440c680090eda048439d8019003a1cb4151872100b2013c26f84db004b04ac085844b08a2009c0b08140803b1e4401880c304c6039402e4019800214f42858357096605a401e804d00361e44396400982fa064c0c681910002043c0e281bf004a027402580090aca14f42d8800b024200741ca80b70b3e02ac0738066801300040878193009605f40df809d031a06440e38009067e14e429b853309fe14d42a0825702c206940058121003201041e2853b05b21ec2020c7310f220d7402e80c301ea1dda00cc0ad067e100c0c181c70032016c26d812f089d002e3b983ed0ee1002602581c70a1a14fc2c8800b0012006c02084f08097012c1a0833d0a7d012e025853c80ab1dcc05c876a80570d742d8402582fa064c0c681910002043c1c6803f004a00ac1a0804b868616ba01fc069000100ae0be8193031a0644000810f004a0074090876b06ba1634285804109da1e4400d8728804b060c0df85390a7a14cc27f853503c2100c0b080ad0a8206940a7832706c201b200ec183038e06fc004800b0aca163428585570b5e07840b085b1034a053c22a84430865002e0c181bf080604ac19f81090a1a156c2c88569089202b40b081e108b606942db40098032002419f85850a1a164400d825700b613c2004c0190b1a160c0e1825700b613b2000c0b30ea60094025831b03ba1cd406d80d9022e046c08f800900021c6c07480ed00221d6c0058727003a1d743d6835d03a212cc2548169094200f41a3801b020e142c0c88102804f140c00d84e0803b002c393875300960c6c01280d900021c6c076875b01b6046c059811f01d20044004811703ba1cd43ae87ad06ba07442598169007a007c00e853d0336142a005c75d0ea60094025831b01b6046c059811f01b2000438d80e90022044c076875b0012045c0ee87350f5a12cc0b4803d020601340c8802a80031d4c012804b0636036c06c80dd0012047c08d811703ba1cd4059800100160134027872700aa08740eb846504ce01bc01f802b0206064401340558ea60094025831b03ba1cd406d81170012036406e80010016013c393804d00aa12a401f802e80ab1d4c012804b0636077439a80db022e002406c80dd0002002c0278727009a047c08d80b3049a00bc089802780221d7401382e90eb500fe3a9802500960c6c06d8009023e046c08b80b3022600443ae80270f5a1d6a005c03d001606a4210400183e600043a9802500960c6c06d811b03ba1cd405981f703f61d543ad811903de0a1416f8759007e095c124805d00a208a416680930e4e1d7c027827309d100fe02581f70eaa07cc3a9831b03de1d040fd875b004e000414287970eb2009406d82770012045c0ee873500aa01d40ea826b090a108c09e803e80eb14642ae807509ed012e025875302421cd408f811b0ec2009405980a900ee023c03f807d07da0c5c3b180d901da03ac38d801102fa040c089872700b2013c270839509d5023e171816680fb01dc3b0802500fe023c03e8391071e158a047c04b015205543ad80770ec200943a9808f0ac6029c3aa831d03de081c06c408f8ec20e54057859e80ff01dc0258009012e00942b585a500f61d0203ec5670b420e542da40778152012c3a9811f02361d8401280b305be059c047831d03ce036403b876300fa01fc3ad8155015e02de2b285b1072216b203fc0eb002205f41758103066206741b440778ea60094054808f063a03640f3804b023e0b7c0b382770012048439a81170ec20fb403b857d096612bc0b4807f007a0e0405b80ed01d61c6c00284fd053e1e5a05bc75b02aa0c842d8408f80961d4c090808e8153012c0048753023e045c3b080250abe034c0548755014e03e40f2858908de03841ac83910b1e01f418b875b015f0d743ae407d853a01f2054c04b001200942af875302421cd408f8761063a046406c81f1026e059c2c983910b1e0cbc0bc80aa80131d4c0908735016608d411c823b0eae1d5418e81f1026e002204bc055004a14543a9804b02421cd408b87610a3600fc0b484b306b201dc1c883950ec6149428f829d011e0c7403ec0d902f202ac16a815c80971d840258753004a1e643aa80a700fa079423784cd08fe015405980d5020a040404b817b036205fc3a4876307da02a429483cd0eae0aa4044821900f2143a025c7610ea6)))) (q (q (ReplayFast.packedGroup 6 0x8e18981bc800f00143b3821504ae00543b9876d001a008c166802700560c2c18980070ed500ae1b6876f0ed20f84139859a804700143b3821504ae0054011400d859e0032003c0050ece085412b8015006e0b3c3b6802b06ba001a01bc2570047000406780370205005600080b306e20f541ee82cf032605fc0678101046606241888014803b006c00287670002086c16480230206041c067876d04c6097c130801d06e20f5c1ef82990692024c14a84a50ed60c6420b876503ea075a00ec0050ece0004081876d02221ca4086810f020a086c16480b30ee60284013803d06ba1dac0498313007e0cd407a83310ede0c2c008839d07c2048c0f4859109e2007439b403f81e60edc19c403d8ae216c41e385ae804f009c0004023800a1d9c10d8023004900de3b98001019e04040d680b30eda08cc0068015004f0c44187876f00c61daa012c0010592033c08081ad055202cc1198769002a0c443b7827304d9008e002876704360b24131822704c21ca43b6803d01fe008c0be83cf012a01040138024804700143b38261007a06b407f876d044e1ca4131821b0592003401280230301009e03a81c3067e0d2c2a04023831a064401f81c306ba1daa00dc0050ece0004024801b004606b40bf81af02021d2c03c8027042a0b2401e8261019d009e00585290b56022428740238036012408281b9004e008c2ba85290b5602343a54027803600143b3810502461cdc00081030eda044439481b9020e012410a82c9019e098c1308037004e00143b3821502061d2c03c834b0ada1414043851a806f01fc29180370b19008e00287670206000410d8257019e0b3c1ec8773004615cc1e2856e80470f1c1e585a88037000400287670036040c3b6810f01660434008810500920494019802306b60d743b5804d05a20b3c164821b07b2010c005808b0e95013600080f3061e040c02480cf04be0cd419c8309062a05dc1dc876500fa0a6438e83d703ee002c2be4023800200143b381030eda04443948105022e041c3b886c50d920d1c03f84a3094a01bc140841709160d541ab802303ae076c1f98235049e0a4c161821b045e0aa42408769047a077c137401b80921dc4000801b009a0bf4130876d007a03fc0298311061e1dbc3b580fd00c900f601e80550a9e0d442c64055869a0d2c2a44053800202cc04b8157001202a4063404d800a1d9c10d82c9000202cc067810100a600143b3800104360b2406781010ee20c44187876f0eda1dac1d7804d026a0e8a026c11502ee05e4061401b80921dc400287670002095c026877300ae0bdc11482d1059a0b3c394876d00360c44187876f0ed603f41f083af0b65006e3b687730ee20004059801b020203dc086801100aa1dbc1f0800b0b6d0156000814507160ee40de805480371db405980ff012e055c004801100160d8c09985410a1e006c01240578002095c0678101009a01243b88057061e1db40aa805480af000412b80cf020202cc029c0150465013612b80490002014c088804d05de08ca029c17d04ae00143b3821500920004059810100a608cc00a8307062208141ea40538ee20bdc16682cf07aa0c1c1b780970ed21dbc0ae815704e616642b083910b3901363a58257000a1d9c10a8001022201e411982cd059e0f541b787690ede09cc28385950112029428e4049800a1d9c023808f00a6086a023c1bb0362041201ec5930b620d3c2aa40278b2614a401b84f2804306cc3d1401986ba02da006c0a100320212003c3eb0b4e16bc1e2819f0ee50016002802700da1ca2002c00504ee1d2c14b8768800b001401e8007046e1d940918021046a02cc0f883050632003404b801102ae0022006c005046e1d9411a81f1004e1ca418a80770ed60034083876d06ba01fa006c005007a001c11b8765024600840138729046a083402b804703e207ac18a83190ed60dac3b880770eda0d742c185650b3e00341ca81670b61011e01e80070246001411a804d0092011a02bc007000a08d401e804d008e08dc3b2812302b60c640f8804985c20292003c007000900e601c80370a2100f60138729000a08d410682390e6e01240268101020e1db4111807f069e00f42a34027800204440808001004e044400280b304721cdc09180150205009e00083110ede02bc0008111020200843b6821f061e1dac1828005046a08340e8835d046e165c2c1876503da0b3412f822a8043001408e800784721cda002c005000e03143b640158222103c03380a70195001e0e0876c800b0834055872904420ae405c820f08f6094c2508783083611f413381f300021db401e857f000a1d940fa815f0ed603d406381070042013400a40058eda07cc3948271000201cc041800500020c543b680c7019603bc175813f0a6e160c0138331067e0eb41bf837b0edd001638e831503e6041c0108347000e00141ad852b00ae0cc40bc82a70f2d020e18a832a80e709c4000876b03f61c7406884cf0292041c03e8023069202441ef807307120e2c041836d02c90346000876b0ede02fc1ae8329068d02fe1ba8321068902e605c80008157000405580b986221dbc057c2730ed102ae00081110166018620780670196040c0808061014f063405340a9820604040d680a78262004204bc001019605cc063407f80420d1c14184a680fb03c40644077843a) (ReplayFast.packedGroup 5 0x1c00280e50176007c18d81d1001a0054022805f04ba0ed200ac7390e76006439f400d83a200143cc80b30022068401980590046009c17782f305a60bc416f82d9010a0254104800d003a00d42a985550a8a150c2a8854f0a96153400a8187025e01ec04f401d8a22148c28b851f051e0072013c0050f3200cc011806b04960be412b85de804b0ddc29340238046146c01c84d88047008c26e803b09cd008e01a80390a91007e0598001021e043400881ab003d0086391872f0e7a1d1c0ac8750803f036c002401d824e02c412a801d069a16da00ec01f003a062c0c38500803f0b141608508803b100c0388015069a15aa00ac16102c61562006c4ed09ba138426b84e309e213bc2758129015a062c19081a280170014000810f000e002c05e80bb01b60c2418d8165022a0bdc15080850711002e06a8004800f001400080b3061e039c18b80150666003400d800700160402003c0ff000d006e0818105021e043408f8010802b02cc000800502760c3c003810f0016041408f8011001a0d8c13281c8801b039c18781770191002e07f831e800f0c3c00f4005800202cc0028767000e087410b800d00160c3c3b682250e520444030400d800200143b38007043a08643b682250e520444081804b00620b2c1e780288017096c01b4007800a1d9c00382170016003412d81bc801b002c3b580070b060d743b6400b800a1d9c003821704320b6400080b3061e0034121823f062a0c2c0418015003607fc02882b5058e0b2c3b9876d0056026c0058586802b1cdc00380010e3a00b400a401b800a1d9c0038217001a090c39b8315047e00041878335061a03bc38e805d002b13940278729022200ba006c001061e00143b38007042e08d410c82d901661d941b281f303ee1c7407a8069018e032408682eb066a0ce418981770ee2004401080470aba161c1ca8581053a0a1a003c007002a0b8c11a80470036000406f801d0ed6003418c83670ec90036000801b000e0054171804701be00743b58235001a0fac14a876f0eda0d741a984b30952105c25081d703b602fc0f981f50b5a1d941cf81ee803b0c3c189879e802b00340028767000e011c1f5801b000202cc10d801504be1db400e83d102060414083810f021a045c008803f0ed60d741a3835500de128a00ec0050ece001c10d82db008e037a00ac0050ece086c1648015000100360028767000e011c00d800104c2003410d82c9002b033c0128102801b008c17180df037a0c3c3cf4007803600143b3801d042a095c00a800704ae008c3b98001001a009c187803782aa02d43d740278eda0004059830b00560b3406780610465)) (q (ReplayFast.packedGroup 3 0x6c0078059000e07443ba8721001a000a007c00f02ea05bc02d80c8801f004c0078016802b02040c482ef0596059c1ee4011802a000c3924009800a007c08f811b000202cc07180cd00120042011c74f06ba1d3200fc00b020900763a287330e321d0c027835d09d900660038001021a0744088810f00161cac398835d002b00f40da82cb0109002e00280010166002c08d811f01fe00540088009031a033406140158002001407181430185000e27680030a5d002e0008005030a002a006c35d03961de41f6877a8017040400280010166043c0868011035603540598001021e043400881ab02fe06bc0d8800b0222) (q (ReplayFast.packedGroup 2 0x44400480b30036003c02c800703a2043c08f8305060e0c4406081a701b205440b8816f002a06dc04e80a30042000c00c801d001a008c04c8525004a144a006c005003e046c09080010016040c08880090166006c0078059000e074408780108007001400f811f013a046c09080010016040c08880090166) (ReplayFast.packedGroup 0 0xa000400580b300361e6c002801f02360484000800b0206)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13163 : (runProg 5 (evenMask 217) (s13163,get4 s13163 0) p13163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h17 h34 h50 h51 h53 h55 h57 h69 h73 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u5 := (R u17 (R u1 Z13 1) 17)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u17 Z2504 17) 49)
  have u18 := (R u49 (R u17 (R u1 Z840 1) 17) 49)
  have u19 := (R u49 (R u17 (R u1 Z846 1) 17) 49)
  have u25 := (R u49 (R u17 (R u1 Z850 1) 17) 49)
  have good : Claims4 f s13163 := ⟨⟨⟨⟨⟨Z141,Z1853,(R u48 (R u32 Z3283 32) 48),Z5554⟩,⟨(R Z591 u10 10),Z2212,Z3680,(R (R Z6126 u25 25) u89 89)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u112 Z2484 112),(R u17 Z4137 17),(R Z6632 u105 105)⟩,⟨(R (R Z1515 u77 77) u89 89),Z2993,(R u17 Z4597 17),(R (R Z1515 u77 77) u89 89)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R u34 Z1931 34),Z3382,Z5741⟩,⟨Z748,(R u112 Z2280 112),Z3810,(R Z6284 u75 75)⟩,⟨(R u85 Z1186 85),Z2645,(R u17 Z4233 17),(R (R (R Z6834 u25 25) u89 89) u118 118)⟩,⟨Z1572,Z3044,(R u17 Z4681 17),Z1572⟩⟩,⟨⟨Z336,Z2014,Z3460,Z5812⟩,⟨Z927,(R u48 Z2351 48),Z3858,(R Z6392 u18 18)⟩,⟨(R (R (R Z1328 u10 10) u18 18) u25 25),Z2750,(R u17 Z4365 17),(R (R (R (R Z7309 u18 18) u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1644 96),Z3103,Z5056,(R u96 Z1644 96)⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),(R u112 Z2070 112),Z3620,Z5862⟩,⟨(R Z1015 u18 18),(R u112 Z2434 112),(R u17 Z4001 17),(R (R (R Z6516 u25 25) u89 89) u118 118)⟩,⟨(R u32 Z1414 32),(R u55 Z2844 55),(R u17 Z4485 17),(R (R (R Z7520 u18 18) u25 25) u89 89)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3163,Z5391,(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩⟩,⟨⟨⟨Z161,Z1869,(R u112 (R u96 Z3309 96) 112),Z5574⟩,⟨Z622,(R (R Z2237 u75 75) u105 105),Z3703,Z6148⟩,⟨(R (R Z1116 u18 18) u21 21),(R u113 Z2512 113),(R u17 Z4169 17),(R Z6656 u118 118)⟩,⟨(R u32 Z1533 32),Z2997,(R u17 Z4625 17),(R u32 Z1533 32)⟩⟩,⟨⟨Z293,Z1959,Z3394,Z5757⟩,⟨(R Z775 u75 75),Z2295,Z3818,(R (R (R Z6306 u25 25) u77 77) u89 89)⟩,⟨(R u32 Z1210 32),(R (R Z2650 u50 50) u51 51),(R u17 Z4249 17),(R (R (R Z6960 u19 19) u25 25) u89 89)⟩,⟨(R u32 Z1582 32),Z3050,(R u17 Z4701 17),(R u32 Z1582 32)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z2027 u119 119),Z3528,Z5824⟩,⟨(R (R Z933 u66 66) u81 81),(R u112 Z2376 112),Z3866,(R (R (R Z6407 u19 19) u25 25) u89 89)⟩,⟨(R u74 Z1353 74),(R (R Z2759 u50 50) u53 53),(R u17 Z4389 17),(R (R (R (R Z7400 u18 18) u25 25) u77 77) u89 89)⟩,⟨(R u96 Z1651 96),Z3115,Z5186,(R u96 Z1651 96)⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),(R u112 Z2076 112),Z3639,Z5872⟩,⟨Z1023,(R u48 Z2462 48),(R u17 Z4021 17),Z6572⟩,⟨(R u32 Z1432 32),(R (R Z2890 u118 118) u119 119),(R u17 Z4505 17),(R (R (R (R Z7581 u19 19) u25 25) u89 89) u105 105)⟩,⟨(R Z1812 u97 97),(R Z3210 u118 118),Z5414,(R Z1812 u97 97)⟩⟩⟩,⟨⟨⟨Z187,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3335,Z5652⟩,⟨Z671,(R u48 Z2248 48),Z3758,Z6168⟩,⟨(R u85 Z1127 85),(R u113 Z2557 113),(R u17 Z4197 17),(R Z6680 u118 118)⟩,⟨(R u96 Z1548 96),Z3006,(R u17 Z4641 17),(R u96 Z1548 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1975 u98 98) u118 118),Z3432,Z5783⟩,⟨(R u48 (R u32 Z797 32) 48),Z2314,Z3823,(R Z6328 u77 77)⟩,⟨(R u96 Z1232 96),Z2675,(R u17 Z4309 17),(R (R Z6991 u25 25) u89 89)⟩,⟨(R u96 Z1602 96),Z3075,(R u17 Z4717 17),(R u96 Z1602 96)⟩⟩,⟨⟨Z377,(R u48 Z2044 48),Z3566,Z5836⟩,⟨Z971,(R u112 Z2389 112),Z3878,(R (R Z6424 u19 19) u105 105)⟩,⟨Z1395,(R u55 Z2807 55),(R u17 Z4409 17),(R (R (R Z7441 u25 25) u77 77) u89 89)⟩,⟨(R u96 Z1657 96),Z3147,Z5283,(R u96 Z1657 96)⟩⟩,⟨⟨(R u74 Z504 74),Z2136,Z3647,(R Z6004 u105 105)⟩,⟨Z1029,(R u112 Z2473 112),(R u17 Z4041 17),Z6596⟩,⟨(R u96 Z1446 96),(R u113 Z2930 113),(R u17 Z4537 17),(R (R (R Z7586 u19 19) u25 25) u89 89)⟩,⟨(R (R Z1817 u67 67) u97 97),(R u55 Z3226 55),Z5482,(R (R Z1817 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3351,Z5707⟩,⟨Z735,(R u48 Z2261 48),Z3764,(R Z6260 u75 75)⟩,⟨(R (R Z1169 u19 19) u21 21),(R u113 Z2615 113),(R u17 Z4217 17),(R (R (R Z6768 u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1558 96),(R (R Z3023 u51 51) u57 57),(R u17 Z4661 17),(R u96 Z1558 96)⟩⟩,⟨⟨Z310,(R u55 Z1993 55),Z3437,Z5794⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R Z2343 u77 77) u105 105),Z3832,(R (R (R Z6358 u18 18) u25 25) u89 89)⟩,⟨(R u96 Z1241 96),Z2679,(R u17 Z4337 17),(R (R Z7122 u25 25) u89 89)⟩,⟨(R u96 Z1606 96),Z3093,Z4778,(R u96 Z1606 96)⟩⟩,⟨⟨Z400,(R u112 Z2061 112),Z3614,Z5856⟩,⟨(R (R Z986 u67 67) u81 81),(R u112 Z2429 112),(R u17 Z3981 17),(R (R Z6500 u25 25) u89 89)⟩,⟨(R (R Z1409 u75 75) u89 89),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u17 Z4457 17),(R (R (R (R Z7515 u18 18) u25 25) u89 89) u105 105)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R Z3155 u117 117),Z5307,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z522,Z2203,Z3656,(R (R Z6058 u25 25) u89 89)⟩,⟨Z1037,(R u112 Z2478 112),(R u17 Z4093 17),(R Z6612 u118 118)⟩,⟨(R u96 Z1457 96),Z2962,(R u17 Z4573 17),(R (R (R Z7725 u25 25) u89 89) u118 118)⟩,⟨Z1828,(R Z3259 u119 119),Z5505,Z1828⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z1854,(R u48 (R u32 Z3284 32) 48),Z5557⟩,⟨(R u74 Z606 74),Z2214,Z3697,(R (R Z6128 u25 25) u89 89)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u112 Z2487 112),(R u17 Z4141 17),(R (R Z6636 u105 105) u118 118)⟩,⟨Z1519,Z2994,(R u17 Z4605 17),Z1519⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1934,Z3384,Z5742⟩,⟨(R (R Z771 u75 75) u77 77),(R u112 Z2285 112),Z3811,(R Z6288 u75 75)⟩,⟨(R u85 Z1188 85),Z2646,(R u17 Z4237 17),(R (R Z6836 u25 25) u89 89)⟩,⟨(R u32 Z1577 32),Z3046,(R u17 Z4685 17),(R u32 Z1577 32)⟩⟩,⟨⟨Z346,Z2016,Z3467,Z5814⟩,⟨(R (R Z930 u66 66) u81 81),(R u48 Z2361 48),Z3860,(R Z6396 u18 18)⟩,⟨(R u74 Z1347 74),Z2754,(R u17 Z4369 17),(R (R (R Z7347 u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1647 96),Z3105,Z5072,(R u96 Z1647 96)⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),(R u112 Z2071 112),Z3632,Z5864⟩,⟨Z1017,(R u112 Z2435 112),(R u17 Z4009 17),(R (R Z6524 u25 25) u89 89)⟩,⟨(R u32 Z1420 32),Z2866,(R u17 Z4489 17),(R (R (R Z7521 u18 18) u25 25) u89 89)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3181,Z5404,(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z1870 u98 98),(R u112 (R u96 Z3310 96) 112),Z5576⟩,⟨Z628,(R (R Z2238 u75 75) u105 105),Z3704,(R Z6152 u118 118)⟩,⟨(R (R Z1117 u18 18) u21 21),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R u17 Z4173 17),Z6664⟩,⟨(R u32 Z1535 32),Z2998,(R u17 Z4629 17),(R u32 Z1535 32)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z1971 u98 98) u118 118),Z3397,Z5775⟩,⟨(R u48 (R u32 Z787 32) 48),Z2303,Z3820,(R (R (R Z6308 u25 25) u77 77) u89 89)⟩,⟨(R u32 Z1216 32),(R (R Z2651 u50 50) u51 51),(R u17 Z4277 17),(R (R Z6986 u25 25) u89 89)⟩,⟨(R u96 Z1599 96),Z3051,(R u17 Z4705 17),(R u96 Z1599 96)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z2028 u119 119),Z3530,Z5825⟩,⟨(R (R Z934 u66 66) u81 81),(R u112 Z2377 112),Z3868,(R (R (R Z6408 u19 19) u25 25) u89 89)⟩,⟨(R Z1355 u89 89),(R u55 Z2795 55),(R u17 Z4397 17),(R (R (R (R Z7412 u19 19) u25 25) u77 77) u89 89)⟩,⟨(R u96 Z1652 96),Z3121,Z5192,(R u96 Z1652 96)⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3642,Z5930⟩,⟨Z1024,(R u48 Z2465 48),(R u17 Z4025 17),(R Z6576 u105 105)⟩,⟨(R u96 Z1440 96),(R Z2892 u118 118),(R u17 Z4509 17),(R (R (R Z7582 u19 19) u25 25) u89 89)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3211,Z5417,(R (R Z1813 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z1897 u5 5) u33 33) u53 53),Z3337,Z5681⟩,⟨(R Z697 u10 10),(R u48 Z2253 48),Z3760,(R (R Z6240 u18 18) u75 75)⟩,⟨(R u85 Z1129 85),(R u113 Z2603 113),(R u17 Z4201 17),(R Z6684 u118 118)⟩,⟨(R u96 Z1549 96),Z3009,(R u17 Z4645 17),(R u96 Z1549 96)⟩⟩,⟨⟨Z300,(R (R Z1976 u98 98) u118 118),Z3433,Z5785⟩,⟨(R u112 (R u96 Z813 96) 112),Z2315,Z3824,(R Z6340 u77 77)⟩,⟨(R u96 Z1235 96),Z2676,(R u17 Z4317 17),(R (R (R Z7057 u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1603 96),Z3077,(R u17 Z4721 17),(R u96 Z1603 96)⟩⟩,⟨⟨Z378,(R u48 Z2047 48),Z3572,Z5837⟩,⟨Z980,Z2401,Z3880,(R Z6428 u19 19)⟩,⟨Z1404,(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u17 Z4413 17),(R (R (R (R Z7490 u18 18) u19 19) u25 25) u89 89)⟩,⟨(R u96 Z1658 96),Z3150,Z5286,(R u96 Z1658 96)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R u34 Z2144 34),Z3649,Z6008⟩,⟨Z1030,(R u112 Z2474 112),(R u17 Z4045 17),Z6600⟩,⟨(R u96 Z1450 96),Z2946,(R u17 Z4545 17),(R (R (R Z7587 u19 19) u25 25) u89 89)⟩,⟨Z1818,(R u55 Z3228 55),Z5499,Z1818⟩⟩⟩,⟨⟨⟨Z261,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3372,Z5720⟩,⟨Z741,(R u112 Z2273 112),Z3793,(R Z6264 u75 75)⟩,⟨(R u85 Z1175 85),(R u113 Z2616 113),(R u17 Z4221 17),(R (R (R Z6795 u18 18) u25 25) u89 89)⟩,⟨(R u96 Z1559 96),(R (R Z3025 u51 51) u57 57),(R u17 Z4665 17),(R u96 Z1559 96)⟩⟩,⟨⟨Z320,(R u55 Z1996 55),Z3443,Z5805⟩,⟨Z920,(R (R Z2344 u77 77) u105 105),Z3842,(R (R (R Z6359 u18 18) u25 25) u89 89)⟩,⟨(R u96 Z1242 96),Z2680,(R u17 Z4349 17),(R (R (R Z7123 u25 25) u89 89) u118 118)⟩,⟨(R u96 Z1607 96),Z3099,Z4877,(R u96 Z1607 96)⟩⟩,⟨⟨Z403,(R u112 Z2064 112),Z3615,Z5857⟩,⟨(R (R Z988 u67 67) u81 81),(R u112 Z2430 112),(R u17 Z3989 17),(R (R Z6504 u25 25) u89 89)⟩,⟨(R (R Z1410 u75 75) u89 89),Z2840,(R u17 Z4461 17),(R (R (R Z7516 u18 18) u25 25) u89 89)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R Z3156 u117 117),Z5312,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z531,Z2204,Z3661,Z6072⟩,⟨Z1040,(R u112 Z2479 112),(R u17 Z4105 17),Z6620⟩,⟨Z1466,(R (R Z2968 u50 50) u57 57),(R u17 Z4581 17),(R (R (R Z7726 u25 25) u89 89) u118 118)⟩,⟨(R u34 Z1834 34),(R Z3261 u119 119),Z5508,(R u34 Z1834 34)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z1865 u98 98),(R u112 (R u96 Z3300 96) 112),Z5560⟩,⟨(R Z616 u75 75),Z2223,Z3699,Z6140⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u113 Z2506 113),(R u17 Z4157 17),(R Z6648 u105 105)⟩,⟨(R u32 Z1531 32),Z2995,(R u17 Z4613 17),(R u32 Z1531 32)⟩⟩,⟨⟨Z288,(R u34 Z1943 34),Z3385,Z5743⟩,⟨(R (R Z773 u75 75) u77 77),(R u112 Z2286 112),Z3816,(R Z6292 u75 75)⟩,⟨(R Z1199 u119 119),Z2647,(R u17 Z4241 17),(R (R Z6838 u25 25) u89 89)⟩,⟨(R u32 Z1579 32),Z3047,(R u17 Z4689 17),(R u32 Z1579 32)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z2024 u119 119),Z3514,Z5816⟩,⟨(R Z931 u81 81),(R u48 Z2364 48),Z3861,(R (R (R Z6405 u19 19) u25 25) u89 89)⟩,⟨Z1348,(R (R Z2755 u50 50) u53 53),(R u17 Z4373 17),(R (R (R (R Z7348 u25 25) u75 75) u89 89) u118 118)⟩,⟨(R u96 Z1648 96),Z3108,Z5101,(R u96 Z1648 96)⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),(R u112 Z2073 112),Z3633,Z5870⟩,⟨Z1018,(R u112 Z2436 112),(R u17 Z4013 17),(R (R Z6528 u25 25) u89 89)⟩,⟨(R u32 Z1426 32),(R (R Z2887 u118 118) u119 119),(R u17 Z4497 17),(R (R (R Z7579 u19 19) u25 25) u89 89)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z3206 u118 118),Z5405,(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩⟩,⟨⟨⟨Z185,Z1871,Z3318,Z5585⟩,⟨Z634,(R Z2240 u75 75),Z3716,Z6160⟩,⟨(R u85 Z1122 85),(R u113 Z2550 113),(R u17 Z4181 17),Z6668⟩,⟨(R u96 Z1546 96),Z2999,(R u17 Z4633 17),(R u96 Z1546 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z1973 u98 98) u118 118),Z3425,Z5776⟩,⟨(R u48 (R u32 Z793 32) 48),Z2312,Z3821,(R Z6320 u77 77)⟩,⟨(R u32 Z1219 32),(R (R Z2652 u50 50) u51 51),(R u17 Z4281 17),(R (R (R Z6987 u25 25) u89 89) u118 118)⟩,⟨(R u96 Z1600 96),Z3052,(R u17 Z4709 17),(R u96 Z1600 96)⟩⟩,⟨⟨Z353,(R Z2029 u119 119),Z3536,Z5826⟩,⟨Z967,(R u112 Z2385 112),Z3869,(R Z6416 u19 19)⟩,⟨Z1360,(R u55 Z2796 55),(R u17 Z4401 17),(R (R (R Z7438 u25 25) u77 77) u89 89)⟩,⟨(R u96 Z1654 96),(R (R Z3131 u53 53) u57 57),Z5221,(R u96 Z1654 96)⟩⟩,⟨⟨(R u74 Z497 74),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3644,(R (R Z5986 u25 25) u89 89)⟩,⟨Z1025,(R u48 Z2471 48),(R u17 Z4033 17),Z6580⟩,⟨(R u96 Z1444 96),(R u113 Z2921 113),(R u17 Z4521 17),(R (R (R (R Z7583 u19 19) u25 25) u89 89) u118 118)⟩,⟨(R (R Z1814 u67 67) u97 97),(R u55 Z3222 55),Z5463,(R (R Z1814 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1899,Z3339,Z5684⟩,⟨(R Z721 u77 77),(R u48 Z2254 48),Z3761,(R (R (R Z6250 u25 25) u75 75) u89 89)⟩,⟨(R Z1147 u118 118),(R u113 Z2604 113),(R u17 Z4205 17),(R Z6688 u118 118)⟩,⟨(R u96 Z1556 96),Z3018,(R u17 Z4653 17),(R u96 Z1556 96)⟩⟩,⟨⟨Z308,Z1977,Z3434,Z5787⟩,⟨(R u112 (R u96 Z819 96) 112),Z2329,Z3829,(R Z6348 u77 77)⟩,⟨(R u96 Z1236 96),Z2677,(R u17 Z4321 17),(R (R (R Z7084 u18 18) u25 25) u89 89)⟩,⟨(R u96 Z1604 96),Z3078,(R u17 Z4725 17),(R u96 Z1604 96)⟩⟩,⟨⟨Z379,(R u48 Z2050 48),Z3578,Z5852⟩,⟨(R (R Z983 u67 67) u81 81),(R u48 Z2408 48),Z3881,(R (R Z6432 u19 19) u118 118)⟩,⟨(R (R Z1407 u75 75) u89 89),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u17 Z4417 17),(R (R (R Z7513 u18 18) u25 25) u89 89)⟩,⟨(R u34 Z1723 34),(R Z3152 u117 117),Z5305,(R u34 Z1723 34)⟩⟩,⟨⟨Z518,(R (R Z2183 u98 98) u105 105),Z3651,(R Z6012 u118 118)⟩,⟨Z1031,(R u112 Z2475 112),(R u17 Z4081 17),(R Z6604 u105 105)⟩,⟨(R u96 Z1451 96),Z2958,(R u17 Z4549 17),(R (R (R Z7718 u25 25) u89 89) u118 118)⟩,⟨(R u34 Z1821 34),Z3234,Z5501,(R u34 Z1821 34)⟩⟩⟩,⟨⟨⟨Z262,Z1924,Z3378,Z5723⟩,⟨Z742,(R u112 Z2274 112),Z3794,(R (R Z6268 u75 75) u105 105)⟩,⟨(R u85 Z1177 85),(R u113 Z2617 113),(R u17 Z4225 17),(R (R (R Z6807 u19 19) u25 25) u89 89)⟩,⟨(R u96 Z1560 96),Z3028,(R u17 Z4669 17),(R u96 Z1560 96)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z1999,Z3452,Z5807⟩,⟨Z922,(R Z2345 u77 77),Z3854,(R (R (R Z6360 u18 18) u25 25) u89 89)⟩,⟨(R u96 Z1247 96),Z2748,(R u17 Z4353 17),(R (R Z7125 u25 25) u89 89)⟩,⟨(R u32 Z1642 32),Z3100,Z4903,(R u32 Z1642 32)⟩⟩,⟨⟨Z404,(R u112 Z2065 112),Z3616,Z5859⟩,⟨Z989,(R u112 Z2431 112),(R u17 Z3993 17),(R (R (R Z6508 u25 25) u89 89) u105 105)⟩,⟨(R Z1411 u75 75),(R u55 Z2841 55),(R u17 Z4477 17),(R (R (R (R Z7517 u18 18) u25 25) u89 89) u118 118)⟩,⟨Z1765,(R Z3157 u117 117),Z5376,Z1765⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z2205,Z3663,(R Z6084 u118 118)⟩,⟨Z1041,(R u112 Z2481 112),(R u17 Z4117 17),Z6624⟩,⟨(R u85 Z1501 85),Z2982,(R u17 Z4585 17),(R u85 Z1501 85)⟩,⟨Z1843,(R Z3262 u119 119),Z5526,Z1843⟩⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z1866 u98 98),(R u112 (R u96 Z3306 96) 112),Z5573⟩,⟨Z621,(R Z2236 u105 105),Z3701,(R Z6144 u105 105)⟩,⟨Z1095,(R u113 Z2508 113),(R u17 Z4161 17),(R Z6652 u105 105)⟩,⟨(R u32 Z1532 32),Z2996,(R u17 Z4617 17),(R u32 Z1532 32)⟩⟩,⟨⟨Z289,Z1954,Z3388,Z5746⟩,⟨(R Z774 u77 77),(R u112 Z2287 112),Z3817,(R (R Z6300 u19 19) u77 77)⟩,⟨(R u32 Z1209 32),Z2648,(R u17 Z4245 17),(R (R (R Z6948 u18 18) u25 25) u89 89)⟩,⟨(R u32 Z1580 32),Z3048,(R u17 Z4693 17),(R u32 Z1580 32)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z2026 u119 119),Z3515,Z5823⟩,⟨(R (R Z932 u66 66) u81 81),(R u112 Z2375 112),Z3863,(R (R (R Z6406 u19 19) u25 25) u89 89)⟩,⟨(R u74 Z1350 74),(R (R Z2757 u50 50) u53 53),(R u17 Z4385 17),(R (R (R Z7350 u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1649 96),Z3109,Z5147,(R u96 Z1649 96)⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),(R u112 Z2074 112),Z3635,Z5871⟩,⟨Z1019,(R u112 Z2437 112),(R u17 Z4017 17),(R (R Z6532 u25 25) u89 89)⟩,⟨(R u32 Z1431 32),(R (R Z2888 u118 118) u119 119),(R u17 Z4501 17),(R (R (R Z7580 u19 19) u25 25) u89 89)⟩,⟨Z1796,(R Z3208 u118 118),Z5407,Z1796⟩⟩⟩,⟨⟨⟨Z186,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3333,Z5586⟩,⟨(R (R Z644 u5 5) u9 9),(R u48 Z2247 48),Z3756,Z6164⟩,⟨(R u85 Z1126 85),(R u113 Z2552 113),(R u17 Z4185 17),Z6672⟩,⟨(R u96 Z1547 96),Z3005,(R u17 Z4637 17),(R u96 Z1547 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1974 u118 118),Z3430,Z5778⟩,⟨(R u48 (R u32 Z796 32) 48),Z2313,Z3822,(R (R Z6324 u77 77) u105 105)⟩,⟨(R u32 Z1221 32),Z2674,(R u17 Z4297 17),(R (R Z6989 u25 25) u89 89)⟩,⟨(R u96 Z1601 96),Z3054,(R u17 Z4713 17),(R u96 Z1601 96)⟩⟩,⟨⟨Z354,(R u48 Z2039 48),Z3564,Z5827⟩,⟨Z969,(R u112 Z2388 112),Z3875,(R Z6420 u19 19)⟩,⟨(R (R Z1382 u19 19) u25 25),(R u55 Z2797 55),(R u17 Z4405 17),(R (R (R (R Z7439 u25 25) u77 77) u89 89) u118 118)⟩,⟨(R u96 Z1656 96),Z3141,Z5267,(R u96 Z1656 96)⟩⟩,⟨⟨(R u74 Z501 74),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3645,Z5996⟩,⟨Z1028,(R u112 Z2472 112),(R u17 Z4037 17),(R Z6584 u118 118)⟩,⟨(R u96 Z1445 96),(R u113 Z2924 113),(R u17 Z4533 17),(R (R (R Z7585 u19 19) u25 25) u89 89)⟩,⟨(R (R Z1815 u67 67) u97 97),(R u55 Z3225 55),Z5476,(R (R Z1815 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R Z1920 u69 69) u97 97) u117 117),Z3341,Z5694⟩,⟨Z724,(R u48 Z2259 48),Z3763,(R (R (R Z6252 u25 25) u75 75) u89 89)⟩,⟨Z1148,(R u113 Z2605 113),(R u17 Z4213 17),Z6712⟩,⟨(R u96 Z1557 96),(R (R Z3020 u51 51) u57 57),(R u17 Z4657 17),(R u96 Z1557 96)⟩⟩,⟨⟨Z309,(R u55 Z1989 55),Z3436,Z5788⟩,⟨(R u112 (R u96 Z822 96) 112),(R Z2342 u105 105),Z3830,(R (R (R Z6357 u18 18) u25 25) u89 89)⟩,⟨(R u96 Z1238 96),Z2678,(R u17 Z4333 17),(R (R (R Z7096 u19 19) u25 25) u89 89)⟩,⟨(R u96 Z1605 96),Z3087,(R u17 Z4729 17),(R u96 Z1605 96)⟩⟩,⟨⟨Z380,(R u112 Z2058 112),Z3613,Z5855⟩,⟨(R (R Z985 u67 67) u81 81),(R u112 Z2428 112),(R u17 Z3977 17),(R Z6444 u19 19)⟩,⟨(R Z1408 u89 89),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u17 Z4453 17),(R (R (R Z7514 u18 18) u25 25) u89 89)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R Z3153 u117 117),Z5306,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z519,Z2189,Z3654,Z6020⟩,⟨Z1036,(R u112 Z2477 112),(R u17 Z4085 17),Z6608⟩,⟨(R u96 Z1452 96),Z2959,(R u17 Z4553 17),(R (R Z7722 u25 25) u89 89)⟩,⟨(R u34 Z1822 34),(R Z3258 u119 119),Z5502,(R u34 Z1822 34)⟩⟩⟩,⟨⟨⟨Z263,(R u34 Z1930 34),Z3380,Z5738⟩,⟨Z747,(R u112 Z2275 112),Z3799,(R Z6272 u75 75)⟩,⟨(R u85 Z1185 85),Z2628,(R u17 Z4229 17),(R (R Z6830 u25 25) u89 89)⟩,⟨(R u96 Z1561 96),Z3031,(R u17 Z4677 17),(R u96 Z1561 96)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z2004,Z3456,Z5809⟩,⟨Z924,(R u48 Z2350 48),Z3855,(R Z6372 u18 18)⟩,⟨Z1307,Z2749,(R u17 Z4361 17),(R (R Z7126 u25 25) u89 89)⟩,⟨(R u96 Z1643 96),Z3101,Z5053,(R u96 Z1643 96)⟩⟩,⟨⟨Z405,(R u112 Z2067 112),Z3619,Z5861⟩,⟨(R Z1014 u19 19),(R u112 Z2432 112),(R u17 Z3997 17),(R (R Z6512 u25 25) u89 89)⟩,⟨(R (R Z1412 u75 75) u89 89),(R u55 Z2843 55),(R u17 Z4481 17),(R (R (R Z7519 u18 18) u25 25) u89 89)⟩,⟨Z1770,Z3158,Z5381,Z1770⟩⟩,⟨⟨(R Z588 u10 10),Z2209,Z3665,(R Z6108 u75 75)⟩,⟨(R u85 Z1070 85),(R u112 Z2482 112),(R u17 Z4129 17),Z6628⟩,⟨(R u85 Z1507 85),Z2985,(R u17 Z4589 17),(R u85 Z1507 85)⟩,⟨Z1852,Z3264,Z5529,Z1852⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13163 ok13163)
